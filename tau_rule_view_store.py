"""Fault-isolated sidecar SQLite store for the Active Rules View (Bounty 02 v2).

Architectural invariants:
1. Lives in a SEPARATE SQLite file (`<node_db_path>.rule_view.db`), NEVER inside
   `db.commit_prepared_block`'s consensus transaction and NEVER acquiring
   `db._db_lock`. A write fault here can NEVER fail a block or alter a verdict.
2. Stores:
   - `rule_view_outcomes_v1`: per-(tx_hash, block_hash) canonical apply outcomes
     including `apply_outcome = "rejected_at_apply"` for blocks built by ANY
     proposer (local or foreign).
   - `clause_history_v1` + `clause_checkpoints_v1`: append-only per-block
     Plane 1 clause deltas plus `ClauseRegistry.root()` checkpoints so any
     historical height H is verified against the consensus-committed tip root.
   - `rule_view_classifications_v1`: LRU-capped cache (<= 64 entries) of
     computed shared-rule classifications keyed by `(block_hash, journal_head)`.
   - `view_sync_meta_v1`: watermark (`synced_height`, `synced_block_hash`,
     `min_clause_height`, `last_error`, `fault_count`) so lag after a fault is
     observable and deterministically recoverable.
"""
from __future__ import annotations

import json
import logging
import os
import sqlite3
import threading
import time
from typing import Any, Callable, Dict, Iterable, List, Optional, Tuple

from consensus.clause_registry import ClauseRegistry

logger = logging.getLogger(__name__)

MAX_CACHE_ROWS = 64
MAX_RECEIPT_LOGS = 32
MAX_RECEIPT_LOG_BYTES = 4096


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

    def __init__(self, path: Optional[str] = None):
        self._path = path or sidecar_db_path()
        self._lock = threading.RLock()
        self._conn: Optional[sqlite3.Connection] = None
        self._fault_hook: Optional[Callable[[str], None]] = None
        self._fault_count = 0
        self._last_error: Optional[str] = None
        self._init_schema()

    @property
    def path(self) -> str:
        return self._path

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
                    "CREATE INDEX IF NOT EXISTS idx_ch_acc ON clause_history_v1 (acceptor_pubkey, block_number)"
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

    def get_meta(self, key: str, default: Optional[str] = None) -> Optional[str]:
        with self._lock:
            conn = self._connect()
            row = conn.execute(
                "SELECT value FROM view_sync_meta_v1 WHERE key = ?", (key,)
            ).fetchone()
            return row[0] if row is not None else default

    def get_sync_status(self) -> Dict[str, Any]:
        with self._lock:
            synced_h = self.get_meta("synced_height")
            min_ch = self.get_meta("min_clause_height")
            return {
                "sidecar_db_path": self._path,
                "synced_height": int(synced_h) if synced_h not in (None, "") else None,
                "synced_block_hash": self.get_meta("synced_block_hash") or None,
                "min_clause_height": int(min_ch) if min_ch not in (None, "") else None,
                "fault_count": self._fault_count,
                "last_error": self._last_error,
            }

    def set_min_clause_height(self, height: int) -> None:
        """Explicitly record the earliest height covered by `clause_history_v1`
        (e.g., for snapshot/pruned sync tests)."""
        with self._lock:
            conn = self._connect()
            with conn:
                self._set_meta(conn, "min_clause_height", int(height))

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
        `fault_count`, and records `last_error` so catch-up can replay later.
        """
        try:
            with self._lock:
                self._maybe_fault("record_block")
                conn = self._connect()
                tx_outcomes = observation.get("tx_outcomes") or []
                clause_deltas = observation.get("clause_deltas") or []
                prev_root = str(observation.get("prev_clause_root") or "")
                post_root = str(observation.get("post_clause_root") or "")

                with conn:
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
                                str(row.get("tx_hash") or ""),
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

                    cur_min = self.get_meta("min_clause_height")
                    if cur_min in (None, ""):
                        # If we start recording at height 1 (after genesis 0), height 0 is
                        # the empty genesis baseline, so min covered height is 0.
                        min_h = 0 if int(block_number) <= 1 else int(block_number)
                        self._set_meta(conn, "min_clause_height", min_h)
                    else:
                        if int(block_number) < int(cur_min):
                            self._set_meta(conn, "min_clause_height", int(block_number))

                    self._set_meta(conn, "synced_height", int(block_number))
                    self._set_meta(conn, "synced_block_hash", block_hash)
                    self._last_error = None
                return True
        except Exception as exc:
            with self._lock:
                self._fault_count += 1
                self._last_error = f"{type(exc).__name__}: {exc}"
            logger.warning(
                "RuleViewStore sidecar write fault at block #%s (%s) — consensus unaffected: %s",
                block_number,
                block_hash[:12],
                exc,
            )
            return False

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
        hashes = list(canonical_hashes)
        if not hashes:
            return []
        with self._lock:
            conn = self._connect()
            placeholders = ",".join("?" for _ in hashes)
            params: List[Any] = list(hashes)
            height_clause = ""
            if max_height is not None:
                height_clause = " AND block_number <= ?"
                params.append(int(max_height))
            rows = conn.execute(
                f"""
                SELECT tx_hash, block_hash, block_number, tx_index, sender_pubkey,
                       tx_type, rule_text, apply_outcome, rule_outcome, reject_reason,
                       journal_seq, receipt_logs_json
                FROM rule_view_outcomes_v1
                WHERE block_hash IN ({placeholders}) {height_clause}
                ORDER BY block_number ASC, tx_index ASC
                """,
                params,
            ).fetchall()
            out = []
            for row in rows:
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
                    # LRU eviction to keep bounded storage.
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
        except Exception as exc:
            logger.warning("RuleViewStore cache invalidation fault (non-fatal): %s", exc)

    def clear_clause_history_below(self, min_height: int) -> None:
        """Delete clause history rows below `min_height` and record `min_clause_height`
        (used to simulate/handle snapshot-synced or pruned history)."""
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
                self._set_meta(conn, "min_clause_height", int(min_height))

    def fold_verified_clauses_at_height(
        self,
        *,
        target_height: int,
        tip_height: int,
        canonical_hashes_by_height: Dict[int, str],
        live_tip_clause_rows: List[Dict[str, Any]],
        account: Optional[str] = None,
    ) -> Dict[str, Any]:
        """Reconstruct Plane 1 clauses at `target_height` and verify integrity
        against consensus-committed `ClauseRegistry.root()` at tip + checkpoint."""
        live_map: Dict[Tuple[str, int], str] = {
            (str(r["acceptor_pubkey"]).lower(), int(r["target_stream"])): str(r["clause_body"])
            for r in (live_tip_clause_rows or [])
        }
        live_root_hex = ClauseRegistry(live_map).root().hex()

        # At tip, live `rule_clauses_v1` IS the consensus-committed truth directly.
        if target_height == tip_height:
            filtered = {
                k: v for k, v in live_map.items()
                if account is None or k[0] == account.lower()
            }
            history_events = self._history_events(
                canonical_hashes_by_height, target_height, account=account
            )
            return {
                "clauses_status": "authoritative_live_registry",
                "verified_against_consensus_root": True,
                "clause_root_at_height": live_root_hex,
                "live_tip_clause_root": live_root_hex,
                "min_available_height": self._min_clause_height_int(),
                "clauses": filtered,
                "history": history_events,
            }

        # Historical height H < tip_height.
        min_h = self._min_clause_height_int()
        if min_h is not None and target_height < min_h:
            return {
                "clauses_status": "unavailable_before_min_height",
                "verified_against_consensus_root": False,
                "clause_root_at_height": None,
                "live_tip_clause_root": live_root_hex,
                "min_available_height": min_h,
                "clauses": None,
                "history": [],
            }

        # Check whether we actually recorded checkpoints covering H..tip (or if history
        # has never been recorded yet when tip_height > 0 and live clauses are non-empty).
        canonical_hashes = [
            canonical_hashes_by_height[h]
            for h in sorted(canonical_hashes_by_height)
            if 0 <= h <= tip_height
        ]
        if not canonical_hashes:
            return {
                "clauses_status": "unavailable_no_canonical_chain",
                "verified_against_consensus_root": False,
                "clause_root_at_height": None,
                "live_tip_clause_root": live_root_hex,
                "min_available_height": min_h,
                "clauses": None,
                "history": [],
            }

        with self._lock:
            conn = self._connect()
            placeholders = ",".join("?" for _ in canonical_hashes)
            deltas = conn.execute(
                f"""
                SELECT block_number, block_hash, tx_hash, acceptor_pubkey,
                       target_stream, action, prev_body, new_body
                FROM clause_history_v1
                WHERE block_hash IN ({placeholders})
                ORDER BY block_number ASC, id ASC
                """,
                canonical_hashes,
            ).fetchall()

            target_hash = canonical_hashes_by_height.get(target_height)
            cp_row = None
            if target_hash:
                cp_row = conn.execute(
                    "SELECT post_clause_root FROM clause_checkpoints_v1 WHERE block_hash = ?",
                    (target_hash,),
                ).fetchone()

        # Fold from genesis (empty registry) through target_height, then continue to tip.
        reg = ClauseRegistry()
        snapshot_at_target: Optional[Dict[Tuple[str, int], str]] = None
        root_at_target: Optional[str] = None
        target_history: List[Dict[str, Any]] = []

        # Group deltas by block_number
        by_height: Dict[int, list] = {}
        for row in deltas:
            by_height.setdefault(int(row[0]), []).append(row)

        for h in range(0, tip_height + 1):
            for row in by_height.get(h, ()):
                _, bh, txh, acc, stream, action, prev_body, new_body = row
                key = (str(acc).lower(), int(stream))
                if action == "revoked" or new_body is None:
                    if key in reg:
                        del reg[key]
                else:
                    reg[key] = str(new_body)
                if h <= target_height and (account is None or key[0] == account.lower()):
                    target_history.append(
                        {
                            "block_number": h,
                            "block_hash": bh,
                            "tx_hash": txh,
                            "acceptor_pubkey": key[0],
                            "target_stream": key[1],
                            "action": action,
                        }
                    )
            if h == target_height:
                snapshot_at_target = dict(reg.items())
                root_at_target = reg.root().hex()

        folded_tip_root = reg.root().hex()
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
                "clauses": None,
                "history": [],
            }

        assert snapshot_at_target is not None
        filtered = {
            k: v for k, v in snapshot_at_target.items()
            if account is None or k[0] == account.lower()
        }
        return {
            "clauses_status": "verified_against_tip_root",
            "verified_against_consensus_root": True,
            "clause_root_at_height": root_at_target,
            "live_tip_clause_root": live_root_hex,
            "min_available_height": min_h,
            "clauses": filtered,
            "history": target_history,
        }

    def _min_clause_height_int(self) -> Optional[int]:
        raw = self.get_meta("min_clause_height")
        if raw in (None, ""):
            return None
        try:
            return int(raw)
        except ValueError:
            return None

    def _history_events(
        self,
        canonical_hashes_by_height: Dict[int, str],
        max_height: int,
        *,
        account: Optional[str] = None,
    ) -> List[Dict[str, Any]]:
        hashes = [
            canonical_hashes_by_height[h]
            for h in sorted(canonical_hashes_by_height)
            if 0 <= h <= max_height
        ]
        if not hashes:
            return []
        with self._lock:
            conn = self._connect()
            placeholders = ",".join("?" for _ in hashes)
            params: List[Any] = list(hashes)
            acc_clause = ""
            if account is not None:
                acc_clause = " AND acceptor_pubkey = ?"
                params.append(account.lower())
            rows = conn.execute(
                f"""
                SELECT block_number, block_hash, tx_hash, acceptor_pubkey,
                       target_stream, action
                FROM clause_history_v1
                WHERE block_hash IN ({placeholders}) {acc_clause}
                ORDER BY block_number ASC, id ASC
                """,
                params,
            ).fetchall()
            return [
                {
                    "block_number": int(r[0]),
                    "block_hash": r[1],
                    "tx_hash": r[2],
                    "acceptor_pubkey": r[3],
                    "target_stream": int(r[4]),
                    "action": r[5],
                }
                for r in rows
            ]
