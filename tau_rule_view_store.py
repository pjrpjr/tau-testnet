"""Fault-isolated sidecar SQLite store for the Active Rules View (Bounty 02 v3).

Architectural invariants:
1. Lives in a SEPARATE SQLite file (`<node_db_path>.rule_view.db`), NEVER inside
   `db.commit_prepared_block`'s consensus transaction and NEVER acquiring
   `db._db_lock`. A write fault here can NEVER fail a block or alter a verdict.
2. Stores:
   - `rule_view_outcomes_v1`: per-(tx_hash, block_hash) canonical apply outcomes
     including `apply_outcome = "rejected_at_apply"` for blocks built by ANY
     proposer (local or foreign).
   - `clause_history_v1` + `clause_checkpoints_v1` + `clause_snapshot_v1`:
     append-only per-block Plane 1 clause deltas, per-block `ClauseRegistry.root()`
     checkpoints, descending per-account index `(acceptor_pubkey, block_number DESC, id DESC)`
     for O(log N) single-account seeks, and periodic `K = 256` full-registry
     snapshots (`clause_snapshot_v1`) so historical full-registry folds are
     bounded `O(active_accounts + K)` regardless of chain height!
   - `rule_view_classifications_v1`: LRU-capped cache (<= 64 entries) of
     computed shared-rule classifications keyed by `(block_hash, journal_head)`.
   - `view_sync_meta_v1`: contiguous watermark (`synced_height`, `synced_block_hash`,
     `dirty_from_height`, `recovering`, `min_clause_height`, `last_error`,
     `fault_count`) so any missed block after a write fault is strictly
     observable (reads fail closed with `sidecar_catching_up`) and deterministically
     recovered by shadow block-replay.
"""
from __future__ import annotations

import json
import logging
import os
import sqlite3
import threading
import time
from typing import Any, Callable, Dict, Iterable, List, Optional, Sequence, Tuple

from consensus.clause_registry import ClauseRegistry

logger = logging.getLogger(__name__)

MAX_CACHE_ROWS = 64
MAX_RECEIPT_LOGS = 32
MAX_RECEIPT_LOG_BYTES = 4096
SNAPSHOT_STRIDE = 256


def sidecar_db_path(node_db_path: Optional[str] = None) -> str:
    if not node_db_path:
        try:
            import config as _cfg
            node_db_path = getattr(_cfg, "STRING_DB_PATH", None)
        except Exception:
            node_db_path = None
    if not node_db_path:
        node_db_path = os.environ.get("TAU_DB_PATH") or "tau_blockchain.db"
    if node_db_path == ":memory:":
        return ":memory:"
    return f"{node_db_path}.rule_view.db"


def _bounded_logs(logs: Iterable[str] | None) -> List[str]:
    out: List[str] = []
    total = 0
    for line in (logs or ()):
        s = str(line)
        encoded = len(s.encode("utf-8", errors="ignore"))
        if len(out) >= MAX_RECEIPT_LOGS or total + encoded > MAX_RECEIPT_LOG_BYTES:
            break
        out.append(s)
        total += encoded
    return out


class RuleViewStore:
    """Thread-safe sidecar SQLite store completely decoupled from consensus DB."""

    def __init__(self, path: Optional[str] = None, *, snapshot_stride: int = SNAPSHOT_STRIDE):
        self._path = path or sidecar_db_path()
        self._snapshot_stride = max(1, int(snapshot_stride))
        self._lock = threading.RLock()
        self._conn: Optional[sqlite3.Connection] = None
        self._fault_hook: Optional[Callable[[str], None]] = None
        self._fault_count = 0
        self._last_error: Optional[str] = None
        self._in_memory_dirty_from: Optional[int] = None
        self._recovering: bool = False
        self._init_schema()

    @property
    def path(self) -> str:
        return self._path

    @property
    def snapshot_stride(self) -> int:
        return self._snapshot_stride

    @property
    def fault_count(self) -> int:
        with self._lock:
            return self._fault_count

    @property
    def last_error(self) -> Optional[str]:
        with self._lock:
            return self._last_error

    def set_fault_hook(self, hook: Optional[Callable[[str], None]]) -> None:
        """Test-only hook invoked before sidecar writes (raises to simulate I/O failure)."""
        with self._lock:
            self._fault_hook = hook

    def _maybe_fault(self, op: str) -> None:
        hook = self._fault_hook
        if hook is not None:
            hook(op)
        env_fault = os.environ.get("TAU_RULE_VIEW_INJECT_FAULT", "").strip()
        if env_fault and op in ("record_block", "record_cache"):
            raise sqlite3.OperationalError(f"injected view store fault ({env_fault})")

    def _connect(self) -> sqlite3.Connection:
        if self._conn is not None:
            return self._conn
        if self._path != ":memory:":
            parent = os.path.dirname(os.path.abspath(self._path))
            if parent:
                os.makedirs(parent, exist_ok=True)
        conn = sqlite3.connect(self._path, timeout=5.0, check_same_thread=False)
        conn.execute("PRAGMA journal_mode=WAL;")
        conn.execute("PRAGMA synchronous=NORMAL;")
        self._conn = conn
        return conn

    def _init_schema(self) -> None:
        with self._lock:
            conn = self._connect()
            with conn:
                conn.execute(
                    """
                    CREATE TABLE IF NOT EXISTS rule_view_outcomes_v1 (
                        tx_hash TEXT NOT NULL,
                        block_hash TEXT NOT NULL,
                        block_number INTEGER NOT NULL,
                        tx_index INTEGER NOT NULL,
                        sender_pubkey TEXT,
                        tx_type TEXT,
                        rule_text TEXT,
                        apply_outcome TEXT NOT NULL,
                        rule_outcome TEXT,
                        reject_reason TEXT,
                        journal_seq INTEGER,
                        receipt_logs_json TEXT NOT NULL,
                        PRIMARY KEY (tx_hash, block_hash)
                    )
                    """
                )
                conn.execute(
                    "CREATE INDEX IF NOT EXISTS idx_rvo_block ON rule_view_outcomes_v1 (block_number, block_hash)"
                )
                conn.execute(
                    "CREATE INDEX IF NOT EXISTS idx_rvo_tx ON rule_view_outcomes_v1 (tx_hash)"
                )
                conn.execute(
                    """
                    CREATE TABLE IF NOT EXISTS clause_history_v1 (
                        id INTEGER PRIMARY KEY AUTOINCREMENT,
                        block_hash TEXT NOT NULL,
                        block_number INTEGER NOT NULL,
                        tx_hash TEXT,
                        acceptor_pubkey TEXT NOT NULL,
                        target_stream INTEGER NOT NULL,
                        action TEXT NOT NULL,
                        prev_body TEXT,
                        new_body TEXT
                    )
                    """
                )
                conn.execute(
                    "CREATE INDEX IF NOT EXISTS idx_ch_block ON clause_history_v1 (block_number, block_hash)"
                )
                conn.execute(
                    "CREATE INDEX IF NOT EXISTS idx_ch_height ON clause_history_v1 (block_number, id)"
                )
                conn.execute(
                    "CREATE INDEX IF NOT EXISTS idx_ch_acc ON clause_history_v1 (acceptor_pubkey, block_number)"
                )
                conn.execute(
                    "CREATE INDEX IF NOT EXISTS idx_ch_acc_desc ON clause_history_v1 (acceptor_pubkey, block_number DESC, id DESC)"
                )
                conn.execute(
                    """
                    CREATE TABLE IF NOT EXISTS clause_checkpoints_v1 (
                        block_hash TEXT PRIMARY KEY,
                        block_number INTEGER NOT NULL,
                        parent_hash TEXT,
                        prev_clause_root TEXT NOT NULL,
                        post_clause_root TEXT NOT NULL
                    )
                    """
                )
                conn.execute(
                    "CREATE INDEX IF NOT EXISTS idx_cc_height ON clause_checkpoints_v1 (block_number)"
                )
                conn.execute(
                    """
                    CREATE TABLE IF NOT EXISTS clause_snapshot_v1 (
                        snapshot_height INTEGER PRIMARY KEY,
                        block_hash TEXT NOT NULL,
                        registry_root TEXT NOT NULL,
                        mutation_seq INTEGER NOT NULL,
                        snapshot_json TEXT NOT NULL
                    )
                    """
                )
                conn.execute(
                    """
                    CREATE TABLE IF NOT EXISTS rule_view_classifications_v1 (
                        cache_key TEXT PRIMARY KEY,
                        block_hash TEXT NOT NULL,
                        block_number INTEGER NOT NULL,
                        journal_head TEXT,
                        reset_epoch INTEGER NOT NULL,
                        spec_sha256 TEXT,
                        running_spec TEXT,
                        payload_json TEXT NOT NULL,
                        created_at REAL NOT NULL
                    )
                    """
                )
                conn.execute(
                    """
                    CREATE TABLE IF NOT EXISTS view_sync_meta_v1 (
                        key TEXT PRIMARY KEY,
                        value TEXT
                    )
                    """
                )

    def close(self) -> None:
        with self._lock:
            conn, self._conn = self._conn, None
            if conn is not None:
                try:
                    conn.close()
                except Exception:
                    pass

    def _set_meta(self, conn: sqlite3.Connection, key: str, value: Any) -> None:
        conn.execute(
            "INSERT OR REPLACE INTO view_sync_meta_v1 (key, value) VALUES (?, ?)",
            (key, "" if value is None else str(value)),
        )

    def _get_meta_locked(self, conn: sqlite3.Connection, key: str, default: Optional[str] = None) -> Optional[str]:
        row = conn.execute(
            "SELECT value FROM view_sync_meta_v1 WHERE key = ?", (key,)
        ).fetchone()
        return row[0] if row is not None else default

    def get_meta(self, key: str, default: Optional[str] = None) -> Optional[str]:
        with self._lock:
            conn = self._connect()
            return self._get_meta_locked(conn, key, default)

    def _meta_int_locked(self, conn: sqlite3.Connection, key: str) -> Optional[int]:
        raw = self._get_meta_locked(conn, key)
        if raw in (None, ""):
            return None
        try:
            return int(raw)
        except ValueError:
            return None

    def set_recovering(self, recovering: bool) -> None:
        with self._lock:
            self._recovering = bool(recovering)
            try:
                conn = self._connect()
                with conn:
                    self._set_meta(conn, "recovering", "1" if recovering else "0")
            except Exception:
                pass

    def get_sync_status(self, *, canonical_head_height: Optional[int] = None) -> Dict[str, Any]:
        with self._lock:
            conn = self._connect()
            synced_h = self._meta_int_locked(conn, "synced_height")
            min_ch = self._meta_int_locked(conn, "min_clause_height")
            persisted_dirty = self._meta_int_locked(conn, "dirty_from_height")
            dirty_from = persisted_dirty
            if self._in_memory_dirty_from is not None:
                dirty_from = (
                    self._in_memory_dirty_from
                    if dirty_from is None
                    else min(dirty_from, self._in_memory_dirty_from)
                )
            mut_blocks = self._meta_int_locked(conn, "clause_mutating_blocks") or 0
            rec_meta = self._get_meta_locked(conn, "recovering") == "1"
            recovering = bool(self._recovering or rec_meta)

            lagging = False
            missing_range: Optional[List[int]] = None
            if canonical_head_height is not None and canonical_head_height >= 1:
                if synced_h is None:
                    lagging = True
                    start_h = 1 if dirty_from is None else max(1, min(1, dirty_from))
                    missing_range = [start_h, int(canonical_head_height)]
                elif dirty_from is not None and dirty_from <= canonical_head_height:
                    lagging = True
                    start_h = min(dirty_from, synced_h + 1)
                    missing_range = [max(1, int(start_h)), int(canonical_head_height)]
                elif synced_h < canonical_head_height:
                    lagging = True
                    missing_range = [int(synced_h) + 1, int(canonical_head_height)]
            elif dirty_from is not None:
                lagging = True

            out: Dict[str, Any] = {
                "sidecar_db_path": self._path,
                "synced_height": synced_h,
                "synced_block_hash": self._get_meta_locked(conn, "synced_block_hash") or None,
                "dirty_from_height": dirty_from,
                "recovering": recovering,
                "min_clause_height": min_ch,
                "clause_mutating_blocks": mut_blocks,
                "snapshot_stride": self._snapshot_stride,
                "fault_count": self._fault_count,
                "last_error": self._last_error,
                "lagging": lagging,
                "missing_height_range": missing_range,
            }
            if canonical_head_height is not None:
                out["canonical_head_height"] = int(canonical_head_height)
            return out

    def set_min_clause_height(self, height: int) -> None:
        """Explicitly record the earliest height covered by `clause_history_v1`."""
        with self._lock:
            conn = self._connect()
            with conn:
                self._set_meta(conn, "min_clause_height", int(height))

    def _write_block_rows_locked(
        self,
        conn: sqlite3.Connection,
        *,
        block_hash: str,
        block_number: int,
        parent_hash: str,
        observation: Dict[str, Any],
        allow_snapshot_write: bool = True,
        force_advance_watermark: bool = False,
        explicit_post_clauses: Optional[Dict[Tuple[str, int], str]] = None,
    ) -> None:
        tx_outcomes = observation.get("tx_outcomes") or []
        clause_deltas = observation.get("clause_deltas") or []
        prev_root = str(observation.get("prev_clause_root") or "")
        post_root = str(observation.get("post_clause_root") or "")

        # Idempotent per block_hash: clear any prior partial rows for this hash.
        conn.execute(
            "DELETE FROM rule_view_outcomes_v1 WHERE block_hash = ?",
            (block_hash,),
        )
        conn.execute(
            "DELETE FROM clause_history_v1 WHERE block_hash = ?",
            (block_hash,),
        )

        for row in tx_outcomes:
            conn.execute(
                """
                INSERT OR REPLACE INTO rule_view_outcomes_v1 (
                    tx_hash, block_hash, block_number, tx_index,
                    sender_pubkey, tx_type, rule_text, apply_outcome,
                    rule_outcome, reject_reason, journal_seq, receipt_logs_json
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    str(row.get("tx_hash") or "").lower(),
                    block_hash,
                    int(block_number),
                    int(row.get("tx_index", 0)),
                    row.get("sender_pubkey"),
                    row.get("tx_type"),
                    row.get("rule_text"),
                    str(row.get("apply_outcome") or "applied"),
                    row.get("rule_outcome"),
                    row.get("reject_reason"),
                    row.get("journal_seq"),
                    json.dumps(_bounded_logs(row.get("receipt_logs"))),
                ),
            )

        for delta in clause_deltas:
            conn.execute(
                """
                INSERT INTO clause_history_v1 (
                    block_hash, block_number, tx_hash,
                    acceptor_pubkey, target_stream, action,
                    prev_body, new_body
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    block_hash,
                    int(block_number),
                    delta.get("tx_hash"),
                    str(delta.get("acceptor_pubkey") or "").lower(),
                    int(delta.get("target_stream", 0)),
                    str(delta.get("action") or "set"),
                    delta.get("prev_body"),
                    delta.get("new_body"),
                ),
            )

        if post_root:
            conn.execute(
                """
                INSERT OR REPLACE INTO clause_checkpoints_v1 (
                    block_hash, block_number, parent_hash,
                    prev_clause_root, post_clause_root
                ) VALUES (?, ?, ?, ?, ?)
                """,
                (
                    block_hash,
                    int(block_number),
                    parent_hash,
                    prev_root,
                    post_root,
                ),
            )

        cur_min = self._meta_int_locked(conn, "min_clause_height")
        if cur_min is None:
            min_h = 0 if int(block_number) <= 1 else int(block_number)
            self._set_meta(conn, "min_clause_height", min_h)
        elif int(block_number) < cur_min:
            self._set_meta(conn, "min_clause_height", int(block_number))

        # Contiguous watermark invariant: NEVER advance `synced_height` across a
        # missed height gap unless `force_advance_watermark=True` (post-recovery).
        cur_synced = self._meta_int_locked(conn, "synced_height")
        cur_dirty = self._meta_int_locked(conn, "dirty_from_height")
        if self._in_memory_dirty_from is not None:
            cur_dirty = (
                self._in_memory_dirty_from
                if cur_dirty is None
                else min(cur_dirty, self._in_memory_dirty_from)
            )

        is_next_block = (
            (cur_synced is None and int(block_number) <= 1)
            or (cur_synced is not None and int(block_number) == cur_synced + 1)
            or (int(block_number) == 0)
            or (cur_synced is not None and int(block_number) == cur_synced)
        )
        is_contiguous = force_advance_watermark or (
            is_next_block and (cur_dirty is None or int(block_number) == cur_dirty)
        )

        if is_contiguous:
            self._set_meta(conn, "synced_height", int(block_number))
            self._set_meta(conn, "synced_block_hash", block_hash)
            if force_advance_watermark or (cur_dirty is not None and int(block_number) == cur_dirty):
                higher = conn.execute(
                    "SELECT MIN(block_number) FROM clause_checkpoints_v1 WHERE block_number > ?",
                    (int(block_number),),
                ).fetchone()
                if force_advance_watermark or higher is None or higher[0] is None:
                    self._set_meta(conn, "dirty_from_height", "")
                    self._in_memory_dirty_from = None
                else:
                    self._set_meta(conn, "dirty_from_height", int(block_number) + 1)
                    self._in_memory_dirty_from = int(block_number) + 1
        else:
            gap_start = (cur_synced + 1) if cur_synced is not None else 1
            if cur_dirty is not None:
                gap_start = min(gap_start, cur_dirty)
            self._set_meta(conn, "dirty_from_height", int(gap_start))
            self._in_memory_dirty_from = int(gap_start)

        # Periodic K = 256 `clause_snapshot_v1` emission on every K-th clause-mutating block.
        if clause_deltas and allow_snapshot_write and is_contiguous:
            mut_seq = (self._meta_int_locked(conn, "clause_mutating_blocks") or 0) + 1
            self._set_meta(conn, "clause_mutating_blocks", mut_seq)
            if mut_seq % self._snapshot_stride == 0:
                if explicit_post_clauses is not None:
                    reg = ClauseRegistry(explicit_post_clauses)
                    if not post_root or reg.root().hex() == post_root:
                        self._save_snapshot_locked(
                            conn,
                            snapshot_height=int(block_number),
                            block_hash=block_hash,
                            registry_root=reg.root().hex(),
                            mutation_seq=mut_seq,
                            clauses_map=explicit_post_clauses,
                        )
                else:
                    self._materialize_incremental_snapshot_locked(
                        conn,
                        target_height=int(block_number),
                        target_block_hash=block_hash,
                        expected_post_root=post_root,
                        mutation_seq=mut_seq,
                    )

    def _save_snapshot_locked(
        self,
        conn: sqlite3.Connection,
        *,
        snapshot_height: int,
        block_hash: str,
        registry_root: str,
        mutation_seq: int,
        clauses_map: Dict[Tuple[str, int], str],
    ) -> None:
        encoded = [
            [acc, int(stream), body]
            for (acc, stream), body in sorted(clauses_map.items())
        ]
        conn.execute(
            """
            INSERT OR REPLACE INTO clause_snapshot_v1 (
                snapshot_height, block_hash, registry_root, mutation_seq, snapshot_json
            ) VALUES (?, ?, ?, ?, ?)
            """,
            (
                int(snapshot_height),
                block_hash,
                registry_root,
                int(mutation_seq),
                json.dumps(encoded),
            ),
        )

    def _materialize_incremental_snapshot_locked(
        self,
        conn: sqlite3.Connection,
        *,
        target_height: int,
        target_block_hash: str,
        expected_post_root: str,
        mutation_seq: int,
    ) -> bool:
        """Build snapshot at `target_height` by loading the previous snapshot
        (at most K - 1 mutating blocks earlier) and applying delta rows."""
        prev = conn.execute(
            """
            SELECT snapshot_height, snapshot_json
            FROM clause_snapshot_v1
            WHERE snapshot_height < ?
            ORDER BY snapshot_height DESC
            LIMIT 1
            """,
            (int(target_height),),
        ).fetchone()
        if prev is not None:
            start_h = int(prev[0])
            clauses_map: Dict[Tuple[str, int], str] = {
                (str(acc).lower(), int(stream)): str(body)
                for acc, stream, body in json.loads(prev[1] or "[]")
            }
        else:
            start_h = -1
            clauses_map = {}

        rows = conn.execute(
            """
            SELECT acceptor_pubkey, target_stream, action, new_body
            FROM clause_history_v1
            WHERE block_number > ? AND block_number <= ?
            ORDER BY block_number ASC, id ASC
            """,
            (start_h, int(target_height)),
        ).fetchall()
        for acc, stream, action, new_body in rows:
            key = (str(acc).lower(), int(stream))
            if action == "revoked" or new_body is None:
                clauses_map.pop(key, None)
            else:
                clauses_map[key] = str(new_body)

        reg = ClauseRegistry(clauses_map)
        root_hex = reg.root().hex()
        if expected_post_root and root_hex != expected_post_root:
            logger.warning(
                "Skipping clause_snapshot_v1 at height %s: computed root %s != expected %s",
                target_height,
                root_hex[:16],
                expected_post_root[:16],
            )
            return False
        self._save_snapshot_locked(
            conn,
            snapshot_height=int(target_height),
            block_hash=target_block_hash,
            registry_root=root_hex,
            mutation_seq=mutation_seq,
            clauses_map=clauses_map,
        )
        return True

    def write_clause_snapshot(
        self,
        *,
        snapshot_height: int,
        block_hash: str,
        clauses_map: Dict[Tuple[str, int], str],
        mutation_seq: int = 0,
    ) -> str:
        """Explicitly persist a verified `clause_snapshot_v1` row (returns root hex)."""
        root_hex = ClauseRegistry(clauses_map).root().hex()
        with self._lock:
            conn = self._connect()
            with conn:
                self._save_snapshot_locked(
                    conn,
                    snapshot_height=int(snapshot_height),
                    block_hash=block_hash,
                    registry_root=root_hex,
                    mutation_seq=int(mutation_seq),
                    clauses_map=clauses_map,
                )
        return root_hex

    def record_block_observation(
        self,
        *,
        block_hash: str,
        block_number: int,
        parent_hash: str,
        observation: Dict[str, Any],
    ) -> bool:
        """Best-effort post-commit write of tx outcomes & clause deltas into `view.db`.

        NEVER raises into consensus callers: catches all errors, increments
        `fault_count`, retains `synced_height` below the missed block, and marks
        `dirty_from_height` so reads fail closed and shadow recovery fills the gap.
        """
        try:
            with self._lock:
                self._maybe_fault("record_block")
                conn = self._connect()
                with conn:
                    self._write_block_rows_locked(
                        conn,
                        block_hash=block_hash,
                        block_number=int(block_number),
                        parent_hash=parent_hash,
                        observation=observation,
                        allow_snapshot_write=True,
                        force_advance_watermark=False,
                    )
                    self._last_error = None
                return True
        except Exception as exc:
            with self._lock:
                self._fault_count += 1
                self._last_error = f"{type(exc).__name__}: {exc}"
                if self._in_memory_dirty_from is None or int(block_number) < self._in_memory_dirty_from:
                    self._in_memory_dirty_from = max(1, int(block_number))
            logger.warning(
                "RuleViewStore sidecar write fault at block #%s (%s) — consensus unaffected: %s",
                block_number,
                block_hash[:12],
                exc,
            )
            return False

    def commit_recovered_blocks(
        self,
        recovered_blocks: Sequence[Dict[str, Any]],
        *,
        head_height: int,
        head_hash: str,
    ) -> bool:
        """Atomically persist shadow-recovered block observations & snapshots and
        advance `synced_height = head_height`, clearing `dirty_from_height`."""
        with self._lock:
            self._maybe_fault("record_block")
            conn = self._connect()
            with conn:
                for item in recovered_blocks:
                    self._write_block_rows_locked(
                        conn,
                        block_hash=str(item["block_hash"]),
                        block_number=int(item["block_number"]),
                        parent_hash=str(item.get("parent_hash") or ""),
                        observation=item["observation"],
                        allow_snapshot_write=True,
                        force_advance_watermark=True,
                        explicit_post_clauses=item.get("post_clauses_map"),
                    )
                self._set_meta(conn, "synced_height", int(head_height))
                self._set_meta(conn, "synced_block_hash", head_hash)
                self._set_meta(conn, "dirty_from_height", "")
                self._set_meta(conn, "recovering", "0")
                cur_min = self._meta_int_locked(conn, "min_clause_height")
                if cur_min is None or cur_min > 0:
                    self._set_meta(conn, "min_clause_height", 0)
                self._in_memory_dirty_from = None
                self._recovering = False
                self._last_error = None
            return True

    def get_tx_outcome(self, tx_hash: str, block_hash: str) -> Optional[Dict[str, Any]]:
        with self._lock:
            conn = self._connect()
            row = conn.execute(
                """
                SELECT tx_hash, block_hash, block_number, tx_index, sender_pubkey,
                       tx_type, rule_text, apply_outcome, rule_outcome, reject_reason,
                       journal_seq, receipt_logs_json
                FROM rule_view_outcomes_v1
                WHERE tx_hash = ? AND block_hash = ?
                LIMIT 1
                """,
                (tx_hash.lower(), block_hash),
            ).fetchone()
            if row is None:
                return None
            return {
                "tx_hash": row[0],
                "block_hash": row[1],
                "block_number": int(row[2]),
                "tx_index": int(row[3]),
                "sender_pubkey": row[4],
                "tx_type": row[5],
                "rule_text": row[6],
                "apply_outcome": row[7],
                "rule_outcome": row[8],
                "reject_reason": row[9],
                "journal_seq": row[10],
                "receipt_logs": json.loads(row[11] or "[]"),
            }

    def list_canonical_outcomes(
        self,
        canonical_hashes: Iterable[str],
        *,
        max_height: Optional[int] = None,
    ) -> List[Dict[str, Any]]:
        hashes = set(canonical_hashes)
        if not hashes:
            return []
        with self._lock:
            conn = self._connect()
            if max_height is not None:
                rows = conn.execute(
                    """
                    SELECT tx_hash, block_hash, block_number, tx_index, sender_pubkey,
                           tx_type, rule_text, apply_outcome, rule_outcome, reject_reason,
                           journal_seq, receipt_logs_json
                    FROM rule_view_outcomes_v1
                    WHERE block_number <= ?
                    ORDER BY block_number ASC, tx_index ASC
                    """,
                    (int(max_height),),
                ).fetchall()
            else:
                rows = conn.execute(
                    """
                    SELECT tx_hash, block_hash, block_number, tx_index, sender_pubkey,
                           tx_type, rule_text, apply_outcome, rule_outcome, reject_reason,
                           journal_seq, receipt_logs_json
                    FROM rule_view_outcomes_v1
                    ORDER BY block_number ASC, tx_index ASC
                    """
                ).fetchall()
            out = []
            for row in rows:
                if row[1] not in hashes:
                    continue
                out.append(
                    {
                        "tx_hash": row[0],
                        "block_hash": row[1],
                        "block_number": int(row[2]),
                        "tx_index": int(row[3]),
                        "sender_pubkey": row[4],
                        "tx_type": row[5],
                        "rule_text": row[6],
                        "apply_outcome": row[7],
                        "rule_outcome": row[8],
                        "reject_reason": row[9],
                        "journal_seq": row[10],
                        "receipt_logs": json.loads(row[11] or "[]"),
                    }
                )
            return out

    def get_cached_classification(self, cache_key: str) -> Optional[Dict[str, Any]]:
        with self._lock:
            conn = self._connect()
            row = conn.execute(
                """
                SELECT payload_json, running_spec, spec_sha256, reset_epoch, created_at
                FROM rule_view_classifications_v1
                WHERE cache_key = ?
                LIMIT 1
                """,
                (cache_key,),
            ).fetchone()
            if row is None:
                return None
            try:
                payload = json.loads(row[0])
            except Exception:
                return None
            payload["_cached_at"] = row[4]
            return payload

    def put_cached_classification(
        self,
        *,
        cache_key: str,
        block_hash: str,
        block_number: int,
        journal_head: Optional[str],
        reset_epoch: int,
        spec_sha256: Optional[str],
        running_spec: Optional[str],
        payload: Dict[str, Any],
    ) -> bool:
        try:
            with self._lock:
                self._maybe_fault("record_cache")
                conn = self._connect()
                with conn:
                    conn.execute(
                        """
                        INSERT OR REPLACE INTO rule_view_classifications_v1 (
                            cache_key, block_hash, block_number, journal_head,
                            reset_epoch, spec_sha256, running_spec, payload_json, created_at
                        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                        """,
                        (
                            cache_key,
                            block_hash,
                            int(block_number),
                            journal_head,
                            int(reset_epoch),
                            spec_sha256,
                            running_spec,
                            json.dumps(payload),
                            time.time(),
                        ),
                    )
                    conn.execute(
                        """
                        DELETE FROM rule_view_classifications_v1
                        WHERE cache_key NOT IN (
                            SELECT cache_key FROM rule_view_classifications_v1
                            ORDER BY created_at DESC LIMIT ?
                        )
                        """,
                        (MAX_CACHE_ROWS,),
                    )
                return True
        except Exception as exc:
            with self._lock:
                self._fault_count += 1
                self._last_error = f"{type(exc).__name__}: {exc}"
            logger.warning("RuleViewStore cache write fault (non-fatal): %s", exc)
            return False

    def invalidate_non_canonical_cache(self, canonical_hashes: Iterable[str]) -> None:
        hashes = set(canonical_hashes)
        try:
            with self._lock:
                conn = self._connect()
                with conn:
                    rows = conn.execute(
                        "SELECT cache_key, block_hash FROM rule_view_classifications_v1"
                    ).fetchall()
                    stale = [k for k, bh in rows if bh not in hashes]
                    for k in stale:
                        conn.execute(
                            "DELETE FROM rule_view_classifications_v1 WHERE cache_key = ?",
                            (k,),
                        )
                    # Also drop any clause_snapshot_v1 rows belonging to orphaned forks!
                    snap_rows = conn.execute(
                        "SELECT snapshot_height, block_hash FROM clause_snapshot_v1"
                    ).fetchall()
                    for sh, bh in snap_rows:
                        if bh not in hashes:
                            conn.execute(
                                "DELETE FROM clause_snapshot_v1 WHERE snapshot_height = ?",
                                (sh,),
                            )
        except Exception as exc:
            logger.warning("RuleViewStore cache invalidation fault (non-fatal): %s", exc)

    def clear_clause_history_below(self, min_height: int) -> None:
        """Delete clause history/checkpoints/snapshots below `min_height` and record
        `min_clause_height` (used to simulate/handle snapshot-synced or pruned history)."""
        with self._lock:
            conn = self._connect()
            with conn:
                conn.execute(
                    "DELETE FROM clause_history_v1 WHERE block_number < ?",
                    (int(min_height),),
                )
                conn.execute(
                    "DELETE FROM clause_checkpoints_v1 WHERE block_number < ?",
                    (int(min_height),),
                )
                conn.execute(
                    "DELETE FROM clause_snapshot_v1 WHERE snapshot_height < ?",
                    (int(min_height),),
                )
                self._set_meta(conn, "min_clause_height", int(min_height))

    def lookup_account_clauses_indexed(
        self,
        *,
        account: str,
        target_height: int,
        canonical_hashes_by_height: Dict[int, str],
    ) -> Dict[Tuple[str, int], str]:
        """O(log N) per-account historical clause lookup using descending B-tree
        index `idx_ch_acc_desc (acceptor_pubkey, block_number DESC, id DESC)`.

        Never folds unrelated accounts or unrelated blocks!
        """
        acc_low = account.lower()
        with self._lock:
            conn = self._connect()
            rows = conn.execute(
                """
                SELECT block_number, block_hash, target_stream, action, new_body
                FROM clause_history_v1
                WHERE acceptor_pubkey = ? AND block_number <= ?
                ORDER BY block_number DESC, id DESC
                """,
                (acc_low, int(target_height)),
            ).fetchall()

        latest_per_stream: Dict[int, Tuple[str, Optional[str]]] = {}
        for bn, bh, stream, action, new_body in rows:
            if canonical_hashes_by_height.get(int(bn)) != bh:
                continue
            s_idx = int(stream)
            if s_idx in latest_per_stream:
                continue
            latest_per_stream[s_idx] = (str(action), new_body)

        out: Dict[Tuple[str, int], str] = {}
        for s_idx, (action, new_body) in latest_per_stream.items():
            if action != "revoked" and new_body is not None:
                out[(acc_low, s_idx)] = str(new_body)
        return out

    def _load_nearest_canonical_snapshot_locked(
        self,
        conn: sqlite3.Connection,
        *,
        max_height: int,
        canonical_hashes_by_height: Dict[int, str],
    ) -> Tuple[int, Optional[Dict[Tuple[str, int], str]], Optional[str], Optional[str]]:
        """Return `(snap_height, clauses_map, stored_root, error)` for the highest
        canonical `clause_snapshot_v1` at height `<= max_height`.

        If no snapshot exists, returns `(0, {}, None, None)`.
        If a snapshot exists but its stored root disagrees with its contents or
        with `clause_checkpoints_v1`, returns error `"snapshot_integrity_mismatch"`.
        """
        rows = conn.execute(
            """
            SELECT snapshot_height, block_hash, registry_root, snapshot_json
            FROM clause_snapshot_v1
            WHERE snapshot_height <= ?
            ORDER BY snapshot_height DESC
            LIMIT 8
            """,
            (int(max_height),),
        ).fetchall()
        for sh, bh, reg_root, snap_json in rows:
            sh_i = int(sh)
            if canonical_hashes_by_height.get(sh_i) != bh:
                continue
            try:
                clauses_map: Dict[Tuple[str, int], str] = {
                    (str(acc).lower(), int(stream)): str(body)
                    for acc, stream, body in json.loads(snap_json or "[]")
                }
            except Exception:
                return sh_i, None, reg_root, "snapshot_integrity_mismatch"
            computed = ClauseRegistry(clauses_map).root().hex()
            if computed != reg_root:
                return sh_i, None, reg_root, "snapshot_integrity_mismatch"
            cp = conn.execute(
                "SELECT post_clause_root FROM clause_checkpoints_v1 WHERE block_hash = ?",
                (bh,),
            ).fetchone()
            if cp is not None and cp[0] != reg_root:
                return sh_i, None, reg_root, "snapshot_integrity_mismatch"
            return sh_i, clauses_map, reg_root, None
        return 0, {}, None, None

    def _fold_range_locked(
        self,
        conn: sqlite3.Connection,
        *,
        base_map: Dict[Tuple[str, int], str],
        from_height_exclusive: int,
        to_height_inclusive: int,
        canonical_hashes_by_height: Dict[int, str],
        collect_history: bool = False,
        account: Optional[str] = None,
    ) -> Tuple[ClauseRegistry, List[Dict[str, Any]], int]:
        reg = ClauseRegistry(base_map)
        rows = conn.execute(
            """
            SELECT block_number, block_hash, tx_hash, acceptor_pubkey,
                   target_stream, action, prev_body, new_body
            FROM clause_history_v1
            WHERE block_number > ? AND block_number <= ?
            ORDER BY block_number ASC, id ASC
            """,
            (int(from_height_exclusive), int(to_height_inclusive)),
        ).fetchall()
        history: List[Dict[str, Any]] = []
        acc_low = account.lower() if account else None
        folded = 0
        for bn, bh, txh, acc, stream, action, _prev_body, new_body in rows:
            h = int(bn)
            if canonical_hashes_by_height.get(h) != bh:
                continue
            key = (str(acc).lower(), int(stream))
            if action == "revoked" or new_body is None:
                if key in reg:
                    del reg[key]
            else:
                reg[key] = str(new_body)
            folded += 1
            if collect_history and (acc_low is None or key[0] == acc_low):
                history.append(
                    {
                        "block_number": h,
                        "block_hash": bh,
                        "tx_hash": txh,
                        "acceptor_pubkey": key[0],
                        "target_stream": key[1],
                        "action": action,
                    }
                )
        return reg, history, folded

    def fold_linear_genesis_to_tip(
        self,
        *,
        target_height: int,
        tip_height: int,
        canonical_hashes_by_height: Dict[int, str],
        live_tip_clause_rows: List[Dict[str, Any]],
        account: Optional[str] = None,
    ) -> Dict[str, Any]:
        """Legacy v2 genesis-to-tip linear fold (kept strictly as a benchmark baseline
        to compare directly against v3's `K = 256` checkpointed fold & indexed seek)."""
        live_map: Dict[Tuple[str, int], str] = {
            (str(r["acceptor_pubkey"]).lower(), int(r["target_stream"])): str(r["clause_body"])
            for r in (live_tip_clause_rows or [])
        }
        live_root_hex = ClauseRegistry(live_map).root().hex()
        with self._lock:
            conn = self._connect()
            rows = conn.execute(
                """
                SELECT block_number, block_hash, tx_hash, acceptor_pubkey,
                       target_stream, action, prev_body, new_body
                FROM clause_history_v1
                WHERE block_number <= ?
                ORDER BY block_number ASC, id ASC
                """,
                (int(tip_height),),
            ).fetchall()

        reg = ClauseRegistry()
        snap_target: Optional[Dict[Tuple[str, int], str]] = None
        root_target: Optional[str] = None
        folded = 0
        for bn, bh, _txh, acc, stream, action, _prev, new_body in rows:
            h = int(bn)
            if canonical_hashes_by_height.get(h) != bh:
                continue
            if h > target_height and snap_target is None:
                snap_target = dict(reg.items())
                root_target = reg.root().hex()
            key = (str(acc).lower(), int(stream))
            if action == "revoked" or new_body is None:
                if key in reg:
                    del reg[key]
            else:
                reg[key] = str(new_body)
            folded += 1
        if snap_target is None:
            snap_target = dict(reg.items())
            root_target = reg.root().hex()
        folded_tip_root = reg.root().hex()
        filtered = {
            k: v for k, v in snap_target.items()
            if account is None or k[0] == account.lower()
        }
        return {
            "clauses_status": "verified_against_tip_root" if folded_tip_root == live_root_hex else "integrity_mismatch",
            "verified_against_consensus_root": folded_tip_root == live_root_hex,
            "clause_root_at_height": root_target,
            "live_tip_clause_root": live_root_hex,
            "clauses": filtered if folded_tip_root == live_root_hex else None,
            "deltas_folded": folded,
            "fold_mode": "linear_genesis_to_tip",
        }

    def fold_verified_clauses_at_height(
        self,
        *,
        target_height: int,
        tip_height: int,
        canonical_hashes_by_height: Dict[int, str],
        live_tip_clause_rows: List[Dict[str, Any]],
        account: Optional[str] = None,
    ) -> Dict[str, Any]:
        """Reconstruct Plane 1 clauses at `target_height` in bounded `O(active_accounts + K)`
        work using periodic `K = 256` `clause_snapshot_v1` checkpoints, failing closed
        with `sidecar_catching_up` whenever the sidecar lags behind canonical tip."""
        live_map: Dict[Tuple[str, int], str] = {
            (str(r["acceptor_pubkey"]).lower(), int(r["target_stream"])): str(r["clause_body"])
            for r in (live_tip_clause_rows or [])
        }
        live_root_hex = ClauseRegistry(live_map).root().hex()
        sync = self.get_sync_status(canonical_head_height=tip_height)
        min_h = sync["min_clause_height"]

        # At tip, live `rule_clauses_v1` IS the consensus-committed truth directly!
        if target_height == tip_height:
            filtered = {
                k: v for k, v in live_map.items()
                if account is None or k[0] == account.lower()
            }
            history_events = (
                []
                if sync["lagging"]
                else self._history_events(
                    canonical_hashes_by_height, target_height, account=account
                )
            )
            return {
                "clauses_status": "authoritative_live_registry",
                "verified_against_consensus_root": True,
                "clause_root_at_height": live_root_hex,
                "live_tip_clause_root": live_root_hex,
                "min_available_height": min_h,
                "sidecar_lagging": sync["lagging"],
                "missing_height_range": sync["missing_height_range"],
                "fold_mode": "live_registry",
                "deltas_folded": 0,
                "clauses": filtered,
                "history": history_events,
            }

        # Historical height H < tip_height: fail closed if sidecar has an unrecovered fault gap!
        if sync["lagging"] and sync["missing_height_range"] is not None:
            miss_start = sync["missing_height_range"][0]
            if target_height >= miss_start or (sync["synced_height"] is None):
                return {
                    "clauses_status": "sidecar_catching_up",
                    "verified_against_consensus_root": False,
                    "clause_root_at_height": None,
                    "live_tip_clause_root": live_root_hex,
                    "min_available_height": min_h,
                    "sidecar_synced_height": sync["synced_height"],
                    "canonical_head_height": tip_height,
                    "missing_height_range": sync["missing_height_range"],
                    "fold_mode": "deferred_catching_up",
                    "deltas_folded": 0,
                    "clauses": None,
                    "history": [],
                }

        if min_h is not None and target_height < min_h:
            return {
                "clauses_status": "unavailable_before_min_height",
                "verified_against_consensus_root": False,
                "clause_root_at_height": None,
                "live_tip_clause_root": live_root_hex,
                "min_available_height": min_h,
                "fold_mode": "unavailable",
                "deltas_folded": 0,
                "clauses": None,
                "history": [],
            }

        target_hash = canonical_hashes_by_height.get(target_height)
        if not target_hash:
            return {
                "clauses_status": "unavailable_no_canonical_chain",
                "verified_against_consensus_root": False,
                "clause_root_at_height": None,
                "live_tip_clause_root": live_root_hex,
                "min_available_height": min_h,
                "fold_mode": "unavailable",
                "deltas_folded": 0,
                "clauses": None,
                "history": [],
            }

        with self._lock:
            conn = self._connect()
            cp_row = conn.execute(
                "SELECT post_clause_root FROM clause_checkpoints_v1 WHERE block_hash = ?",
                (target_hash,),
            ).fetchone()

            # Step A: Reconstruct height `target_height` from nearest snapshot <= target_height.
            snap_h, snap_map, _snap_root, snap_err = self._load_nearest_canonical_snapshot_locked(
                conn,
                max_height=target_height,
                canonical_hashes_by_height=canonical_hashes_by_height,
            )
            if snap_err is not None or snap_map is None:
                return {
                    "clauses_status": "integrity_mismatch",
                    "verified_against_consensus_root": False,
                    "clause_root_at_height": None,
                    "expected_checkpoint_root": cp_row[0] if cp_row else None,
                    "live_tip_clause_root": live_root_hex,
                    "min_available_height": min_h,
                    "fold_mode": "checkpointed_k256",
                    "deltas_folded": 0,
                    "clauses": None,
                    "history": [],
                }

            reg_target, _h_slice, folded_target = self._fold_range_locked(
                conn,
                base_map=snap_map,
                from_height_exclusive=snap_h if snap_h > 0 else -1,
                to_height_inclusive=target_height,
                canonical_hashes_by_height=canonical_hashes_by_height,
                collect_history=False,
                account=account,
            )
            snapshot_at_target = dict(reg_target.items())
            root_at_target = reg_target.root().hex()

            # Step B: Verify tip root continuity in bounded O(active_accounts + K) work!
            # If sidecar is lagging beyond `target_height`, fail closed with `sidecar_catching_up`
            # rather than returning unverified historical state!
            if sync["lagging"]:
                return {
                    "clauses_status": "sidecar_catching_up",
                    "verified_against_consensus_root": False,
                    "clause_root_at_height": root_at_target,
                    "live_tip_clause_root": live_root_hex,
                    "min_available_height": min_h,
                    "sidecar_synced_height": sync["synced_height"],
                    "canonical_head_height": tip_height,
                    "missing_height_range": sync["missing_height_range"],
                    "fold_mode": "deferred_catching_up",
                    "deltas_folded": folded_target,
                    "clauses": None,
                    "history": [],
                }

            snap_tip_h, snap_tip_map, _snap_tip_root, snap_tip_err = self._load_nearest_canonical_snapshot_locked(
                conn,
                max_height=tip_height,
                canonical_hashes_by_height=canonical_hashes_by_height,
            )
            if snap_tip_err is not None or snap_tip_map is None:
                return {
                    "clauses_status": "integrity_mismatch",
                    "verified_against_consensus_root": False,
                    "clause_root_at_height": root_at_target,
                    "expected_checkpoint_root": cp_row[0] if cp_row else None,
                    "live_tip_clause_root": live_root_hex,
                    "min_available_height": min_h,
                    "fold_mode": "checkpointed_k256",
                    "deltas_folded": folded_target,
                    "clauses": None,
                    "history": [],
                }

            if snap_tip_h <= target_height:
                # Continue folding directly from target_height to tip_height (<= K - 1 blocks).
                reg_tip, _, folded_tip = self._fold_range_locked(
                    conn,
                    base_map=snapshot_at_target,
                    from_height_exclusive=target_height,
                    to_height_inclusive=tip_height,
                    canonical_hashes_by_height=canonical_hashes_by_height,
                )
            else:
                # Load nearest snapshot <= tip_height and fold only (snap_tip_h, tip_height].
                reg_tip, _, folded_tip = self._fold_range_locked(
                    conn,
                    base_map=snap_tip_map,
                    from_height_exclusive=snap_tip_h,
                    to_height_inclusive=tip_height,
                    canonical_hashes_by_height=canonical_hashes_by_height,
                )

        folded_tip_root = reg_tip.root().hex()
        tip_matches = folded_tip_root == live_root_hex
        checkpoint_matches = (cp_row is None) or (root_at_target == cp_row[0])

        if not tip_matches or not checkpoint_matches:
            return {
                "clauses_status": "integrity_mismatch",
                "verified_against_consensus_root": False,
                "clause_root_at_height": root_at_target,
                "expected_checkpoint_root": cp_row[0] if cp_row else None,
                "folded_tip_clause_root": folded_tip_root,
                "live_tip_clause_root": live_root_hex,
                "min_available_height": min_h,
                "fold_mode": "checkpointed_k256",
                "deltas_folded": folded_target + folded_tip,
                "clauses": None,
                "history": [],
            }

        filtered = {
            k: v for k, v in snapshot_at_target.items()
            if account is None or k[0] == account.lower()
        }
        target_history = self._history_events(
            canonical_hashes_by_height, target_height, account=account, limit=64
        )
        return {
            "clauses_status": "verified_against_tip_root",
            "verified_against_consensus_root": True,
            "clause_root_at_height": root_at_target,
            "live_tip_clause_root": live_root_hex,
            "min_available_height": min_h,
            "snapshot_height_used": snap_h,
            "fold_mode": "checkpointed_k256",
            "deltas_folded": folded_target + folded_tip,
            "clauses": filtered,
            "history": target_history,
        }

    def _min_clause_height_int(self) -> Optional[int]:
        return self._meta_int_locked(self._connect(), "min_clause_height")

    def _history_events(
        self,
        canonical_hashes_by_height: Dict[int, str],
        max_height: int,
        *,
        account: Optional[str] = None,
        limit: int = 128,
    ) -> List[Dict[str, Any]]:
        with self._lock:
            conn = self._connect()
            if account is not None:
                rows = conn.execute(
                    """
                    SELECT block_number, block_hash, tx_hash, acceptor_pubkey,
                           target_stream, action
                    FROM clause_history_v1
                    WHERE acceptor_pubkey = ? AND block_number <= ?
                    ORDER BY block_number DESC, id DESC
                    LIMIT ?
                    """,
                    (account.lower(), int(max_height), int(limit)),
                ).fetchall()
            else:
                rows = conn.execute(
                    """
                    SELECT block_number, block_hash, tx_hash, acceptor_pubkey,
                           target_stream, action
                    FROM clause_history_v1
                    WHERE block_number <= ?
                    ORDER BY block_number DESC, id DESC
                    LIMIT ?
                    """,
                    (int(max_height), int(limit)),
                ).fetchall()
            out = []
            for bn, bh, txh, acc, stream, action in reversed(rows):
                if canonical_hashes_by_height.get(int(bn)) != bh:
                    continue
                out.append(
                    {
                        "block_number": int(bn),
                        "block_hash": bh,
                        "tx_hash": txh,
                        "acceptor_pubkey": acc,
                        "target_stream": int(stream),
                        "action": action,
                    }
                )
            return out
