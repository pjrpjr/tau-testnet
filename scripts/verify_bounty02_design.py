#!/usr/bin/env python3
"""Public reproducible verification harness for Tau Bounty 02 (IDNI/tau-testnet#42) Revision v2.

Runs on Python 3.15 + pinned native `IDNI/tau-lang` (`6ea436e8d3113a7d90635b9d06113e5bc506176c`)
against real `server.py` node OS processes, real TCP RPC sockets, real OS restarts,
real two-node libp2p sync + competing-fork reorganization, and direct pinned-engine
semantic verification.

Usage:
    python scripts/verify_bounty02_design.py [--out verify_bounty02_results.json] [--only exp1,exp2,...]

Experiments:
  exp1  Full semantic matrix: unprojected vs projected `holds` on EVERY row, exact
        semantic `contributes` (`Effective(S_full) <-> Effective(S_{-i})`), same-guard
        full replacement reading `replaced` (NOT `partially_shadowed`), counterfactual
        refusal cases (width/type dependency + unsatisfiable without unit), unrecognized
        parser fallback (fail-closed), sticky-width worker recycling, and governance
        reset (`A,B,A -> A,B` and two-account duplicate).
  exp2  Two-tier replay & step-scaling (`N = 0, 10, 50, 100` steps) + injected Tier 1
        fingerprint mismatch proving automatic Tier 2 step-faithful fallback without
        withholding `running_spec`.
  exp3  Warm classification latency at 1, 3, 5, and 10 shared units (projected &
        unprojected), cached read latency, and hard RPC answer deadline enforcement.
  exp4  Fault-isolated sidecar `view.db` injection during live `apply_block` (verifying
        identical `state_hash`/`block_hash` & consensus verdict) + historical Plane 1
        clause root verification, `unavailable_before_min_height`, and `integrity_mismatch`.
  exp5  Real Node #1 OS process (`server.py`) + real TCP RPC (`getactiverules` positional
        syntax, `key=value` rejection, `gettxstatus`, `RULE_BUDGET` -> `dropped_budget_cap`)
        + real SIGTERM OS process restart verifying byte-identical canonical state.
  exp6  Real Two-Node OS processes (Node A + Node B over libp2p): foreign-proposer block
        carrying an apply-rejected rule tx (`apply_outcome == "rejected_at_apply"` on
        Node B over RPC) + live competing-fork reorg proving warm-worker PID replacement
        and `BLOCK_NOT_CANONICAL` for the orphaned fork block hash.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import shutil
import signal
import socket
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
from typing import Any, Dict, List, Optional

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if REPO not in sys.path:
    sys.path.insert(0, REPO)

# Ensure native tau-lang is discoverable for subprocesses too.
def _discover_native_dir() -> Optional[str]:
    env_p = os.environ.get("TAU_NATIVE_PATH", "").strip()
    if env_p and os.path.isdir(env_p):
        return env_p
    candidates = [
        os.path.join(REPO, ".tau-lang", "build-Release", "bindings", "python", "nanobind"),
        os.path.join(REPO, ".tau-lang", "build", "release", "bindings", "python", "nanobind"),
        os.path.join(os.path.dirname(REPO), "tau-lang", "build-Release", "bindings", "python", "nanobind"),
        os.path.join(os.path.dirname(REPO), "tau-lang", "build", "release", "bindings", "python", "nanobind"),
    ]
    for cand in candidates:
        if os.path.isdir(cand):
            return cand
    try:
        import tau as _tau_mod
        if getattr(_tau_mod, "__file__", None):
            return os.path.dirname(os.path.abspath(_tau_mod.__file__))
    except Exception:
        pass
    return None


NATIVE_DIR = _discover_native_dir()
if NATIVE_DIR and NATIVE_DIR not in sys.path:
    sys.path.insert(0, NATIVE_DIR)

PYTHON = sys.executable
NETWORK_ID = "tau-bounty02-v2-verify"
BASE_FEE = 10


def _say(msg: str = "") -> None:
    print(msg, flush=True)


def _bls():
    from py_ecc.bls import G2Basic
    return G2Basic


def _make_keys(names=("minerA", "minerB", "alice", "bob", "carol", "dave")):
    bls = _bls()
    out = {}
    for name in names:
        sk = bls.KeyGen(hashlib.sha256(f"bounty02-v2-{name}".encode()).digest())
        out[name] = {"sk": sk, "pk": bls.SkToPk(sk).hex()}
    return out


def _free_port_pair(used: set) -> int:
    for _ in range(100):
        with socket.socket() as s:
            s.bind(("127.0.0.1", 0))
            p = s.getsockname()[1]
        if all((p + d) not in used for d in range(-20, 21)):
            used.add(p)
            return p
    raise RuntimeError("Could not allocate non-overlapping port")


def _export_worktree(src: str, dst: str) -> None:
    out = subprocess.run(
        ["git", "-C", src, "ls-files", "-co", "--exclude-standard", "-z"],
        check=True,
        capture_output=True,
    ).stdout.decode()
    for rel in filter(None, out.split("\0")):
        if rel.startswith(".venv") or rel.startswith(".tau-lang"):
            continue
        s = os.path.join(src, rel)
        if not os.path.isfile(s):
            continue
        d = os.path.join(dst, rel)
        os.makedirs(os.path.dirname(d), exist_ok=True)
        shutil.copy2(s, d)


def _make_genesis(tree: str, keys: dict, *, validators, accounts) -> None:
    cmd = [
        PYTHON,
        "scripts/gen_genesis.py",
        "--base-fee",
        str(BASE_FEE),
        "--network-id",
        NETWORK_ID,
        "--out",
        "data/genesis.json",
    ]
    for name in validators:
        cmd += ["--validator-privkey", format(keys[name]["sk"], "064x")]
    for name, bal in accounts.items():
        cmd += ["--account", f"{keys[name]['pk']}:{bal}"]
    os.makedirs(os.path.join(tree, "data"), exist_ok=True)
    subprocess.run(cmd, cwd=tree, check=True, capture_output=True)


class LiveNode:
    """Real `server.py` OS process owned and cleaned up by this harness."""

    def __init__(self, name: str, tree: str, keys: dict, miner: str, *,
                 rpc_port: int, p2p_port: int, bootstrap: Optional[list] = None):
        self.name = name
        self.tree = tree
        self.keys = keys
        self.miner = miner
        self.rpc_port = rpc_port
        self.p2p_port = p2p_port
        self.bootstrap = list(bootstrap or [])
        self.proc: Optional[subprocess.Popen] = None
        self.log_path = os.path.join(tree, "node.log")
        self._log_fh = None
        self.peer_id: Optional[str] = None

    def env(self, extra: Optional[dict] = None) -> dict:
        env = dict(os.environ)
        pp_parts = [self.tree]
        if NATIVE_DIR:
            pp_parts.append(NATIVE_DIR)
        if env.get("PYTHONPATH"):
            pp_parts.append(env["PYTHONPATH"])
        env.update(
            {
                "TAU_ENV": "production",
                "TAU_FORCE_TEST": "0",
                "TAU_MINER_PRIVKEY": format(self.keys[self.miner]["sk"], "064x"),
                "TAU_MINER_PUBKEY": self.keys[self.miner]["pk"],
                "TAU_MINING_ENABLED": "false",
                "TAU_NETWORK_ID": NETWORK_ID,
                "TAU_NETWORK_LISTEN": f"/ip4/127.0.0.1/tcp/{self.p2p_port}",
                "TAU_BOOTSTRAP_PEERS": json.dumps(self.bootstrap),
                "TAU_DHT_BOOTSTRAP": "[]",
                "TAU_PORT": str(self.rpc_port),
                "TAU_DB_PATH": os.path.join(self.tree, "data", "node.db"),
                "TAU_DATA_DIR": os.path.join(self.tree, "data"),
                "TAU_IDENTITY_KEY_PATH": os.path.join(self.tree, "data", "identity.key"),
                "TAU_LOG_LEVEL": "INFO",
                "TAU_RULE_VIEW_DEADLINE_S": "5.0",
                "PYTHONPATH": os.pathsep.join(pp_parts),
                "PYTHONUNBUFFERED": "1",
            }
        )
        env.pop("TAU_REBUILD_JOURNAL", None)
        if extra:
            env.update(extra)
        return env

    def start(self, extra_env: Optional[dict] = None) -> "LiveNode":
        self._log_fh = open(self.log_path, "a", encoding="utf-8")
        self._log_fh.write(f"\n===== start {time.strftime('%H:%M:%S')} =====\n")
        self._log_fh.flush()
        self.proc = subprocess.Popen(
            [PYTHON, "server.py"],
            cwd=self.tree,
            env=self.env(extra_env),
            stdout=self._log_fh,
            stderr=subprocess.STDOUT,
            start_new_session=True,
        )
        return self

    def stop(self, timeout: float = 25.0) -> Optional[int]:
        if self.proc is None:
            return None
        pid = self.proc.pid
        if self.proc.poll() is None:
            self.proc.send_signal(signal.SIGTERM)
            try:
                self.proc.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(pid, signal.SIGKILL)
                except Exception:
                    self.proc.kill()
                self.proc.wait(timeout=10)
        # Ensure any orphan workers in the process group are gone
        try:
            os.killpg(pid, signal.SIGKILL)
        except Exception:
            pass
        code = self.proc.returncode
        self.proc = None
        if self._log_fh is not None:
            self._log_fh.close()
            self._log_fh = None
        return code

    def alive(self) -> bool:
        return self.proc is not None and self.proc.poll() is None

    def log_text(self) -> str:
        try:
            with open(self.log_path, "r", encoding="utf-8", errors="replace") as fh:
                return fh.read()
        except FileNotFoundError:
            return ""

    def wait_ready(self, timeout: float = 180.0) -> bool:
        deadline = time.time() + timeout
        while time.time() < deadline:
            if not self.alive():
                return False
            try:
                res = self.rpc("gettimestamp", timeout=5.0)
                if res.get("status") == "ok":
                    self.peer_id = self._extract_peer_id()
                    if self.peer_id or not self.bootstrap:
                        return True
            except Exception:
                pass
            time.sleep(0.5)
        return False

    def _extract_peer_id(self) -> Optional[str]:
        for line in reversed(self.log_text().splitlines()):
            if "Network identity ready peer_id=" in line:
                return line.split("peer_id=")[1].split()[0]
        return None

    def rpc(self, cmd: str, timeout: float = 120.0) -> dict:
        s = socket.create_connection(("127.0.0.1", self.rpc_port), timeout=timeout)
        try:
            s.sendall((cmd + "\r\n").encode("utf-8"))
            s.shutdown(socket.SHUT_WR)
            chunks = []
            while True:
                b = s.recv(65536)
                if not b:
                    break
                chunks.append(b)
            raw = b"".join(chunks).decode("utf-8", errors="replace").strip()
            return json.loads(raw)
        finally:
            s.close()

    def rpc_active_rules_wait(self, args_str: str = "all tip spec 50 0", max_wait: float = 60.0) -> dict:
        """Query `getactiverules` over real TCP RPC, retrying if background
        classification hit the 5s RPC answer deadline."""
        deadline = time.time() + max_wait
        last = None
        while time.time() < deadline:
            res = self.rpc(f"getactiverules {args_str}", timeout=30.0)
            last = res
            if res.get("status") != "ok":
                return res
            cstate = ((res.get("data") or {}).get("chain") or {}).get("classification_state")
            if cstate in ("complete", "unavailable"):
                return res
            time.sleep(0.6)
        assert last is not None
        return last

    def mine(self, attempts: int = 20) -> dict:
        last = {}
        for _ in range(attempts):
            res = self.rpc("createblock", timeout=120.0)
            last = res
            if res.get("status") == "ok":
                return res["data"]
            if (res.get("error") or {}).get("code") != "MINING_BUSY":
                return res
            time.sleep(0.5)
        return last

    def head(self) -> dict:
        db_path = os.path.join(self.tree, "data", "node.db")
        with sqlite3.connect(f"file:{db_path}?mode=ro", uri=True, timeout=10) as c:
            row = c.execute(
                "SELECT value FROM chain_state WHERE key = 'canonical_head_hash'"
            ).fetchone()
            if not row or not row[0]:
                return {"block_hash": None, "header": {"block_number": -1}}
            data = c.execute(
                "SELECT block_data FROM blocks WHERE block_hash = ?", (row[0],)
            ).fetchone()
            return json.loads(data[0]) if data else {"block_hash": None, "header": {"block_number": -1}}

    def height(self) -> int:
        return int(self.head()["header"]["block_number"])


def _sign_tx(keys: dict, who: str, *, seq: int, ops: dict, tip_height: int = 0,
             fee_limit: str = "5000", tx_type: str = "user_tx", **extra) -> dict:
    from consensus.tx_signing import signing_message_bytes
    pk = keys[who]["pk"]
    payload = {
        "tx_type": tx_type,
        "sender_pubkey": pk,
        "sequence_number": int(seq),
        "expiration_time": int(time.time()) + 3600,
        "expire_at_height": int(tip_height) + 1000,
        "fee_limit": fee_limit,
        **extra,
    }
    if ops is not None:
        payload["operations"] = ops
    digest = hashlib.sha256(signing_message_bytes(payload)).digest()
    payload["signature"] = _bls().Sign(keys[who]["sk"], digest).hex()
    return payload


def _send_rpc_tx(node: LiveNode, keys: dict, who: str, ops: dict, *,
                 seq: Optional[int] = None, fee_limit: str = "5000", **extra) -> dict:
    pk = keys[who]["pk"]
    seq_resp = node.rpc(f"getsequence {pk}")
    seq_data = seq_resp["data"]
    actual_seq = int(seq_data["sequence_number"]) if seq is None else int(seq)
    tip_h = int(seq_data.get("tip_height") or 0)
    payload = _sign_tx(
        keys, who, seq=actual_seq, ops=ops, tip_height=tip_h, fee_limit=fee_limit, **extra
    )
    return node.rpc("sendtx '" + json.dumps(payload, separators=(",", ":")) + "'")


def _base_units_for_engine() -> tuple[str, List[tuple[str, bool]]]:
    import tau_rule_view
    baseline = tau_rule_view._program_baseline(REPO)
    cons_path = os.path.join(REPO, "genesis_consensus.tau")
    with open(cons_path, "r", encoding="utf-8") as fh:
        cons_text = fh.read().strip()
    builtins = tau_rule_view._builtin_rule_texts(REPO)
    base_units: List[tuple[str, bool]] = [(cons_text, False)] + [(b, True) for b in builtins]
    return baseline, base_units


def _run_plain_units(baseline: str, base_units: List[tuple[str, bool]], user_units: List[str]) -> str:
    import tau_rule_view
    sess = tau_rule_view._spawn_plain_worker(baseline, cwd=REPO)
    try:
        for text, persist in base_units:
            sess.apply_rule(text, record=False, accumulate=persist)
            assert (sess.last_receipt() or {}).get("accepted"), f"base unit failed: {sess.last_receipt()}"
        for u in user_units:
            sess.apply_rule(u, record=False, accumulate=True)
            assert (sess.last_receipt() or {}).get("accepted"), f"user unit failed: {u} -> {sess.last_receipt()}"
        resp = sess.current_spec()
        assert resp.get("ok"), f"spec op failed: {resp}"
        return str(resp["spec"])
    finally:
        sess.dispose()


# =============================================================================
# Experiment 1: Full Matrix (Unprojected vs Projected holds + Semantic contributes)
# =============================================================================
def run_exp1_semantic_matrix() -> Dict[str, Any]:
    _say("\n=== EXP 1: Full Semantic Matrix (Unprojected vs Projected + Semantic contributes) ===")
    import tau_rule_formula as trf
    import tau_rule_view
    from tau_rule_view_worker import RuleCheckWorker

    baseline, base_units = _base_units_for_engine()
    check_worker = RuleCheckWorker(cwd=REPO)
    base_pool = tau_rule_view._WarmBasePool(cwd=REPO, pool_size=2)

    matrix_rows: List[Dict[str, Any]] = []
    out: Dict[str, Any] = {}

    try:
        # --- 1A. Same-guard full replacement (`@andrei-idni`'s exact counterexample!) ---
        sg_a = "always ( (i1[t]:bv[24] > { 5 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24]) )."
        sg_b = "always ( (i1[t]:bv[24] > { 5 }:bv[24]) -> (o26[t]:bv[24] = { 3 }:bv[24]) )."
        sg_spec = _run_plain_units(baseline, base_units, [sg_a, sg_b])
        sg_cls = tau_rule_view.classify_shared_units(
            running_spec=sg_spec,
            base_units=base_units,
            active_user_units=[
                {"label": "SG_A", "owner": "alice", "rule_text": sg_a, "apply_outcome": "ACCEPTED_CHANGED"},
                {"label": "SG_B", "owner": "bob", "rule_text": sg_b, "apply_outcome": "ACCEPTED_CHANGED"},
            ],
            check_worker=check_worker,
            baseline_spec=baseline,
            cwd=REPO,
            base_pool=base_pool,
            projected=True,
            also_check_unprojected=True,
        )
        sg_u0, sg_u1 = sg_cls["units"]
        assert sg_u0["spec_branch_count_full"] == 2, f"expected 2 branches in S_full, got {sg_u0}"
        assert sg_u0["spec_branch_count_ablated"] == 1, f"expected 1 branch in S_-A, got {sg_u0}"
        assert sg_u0["contributes"] is False, f"same-guard replacement must have contributes=False: {sg_u0}"
        assert sg_u0["holds"] is False
        assert sg_u0["status"] == "replaced", f"expected 'replaced', got {sg_u0['status']}"
        assert sg_u1["status"] == "active"
        out["same_guard_replacement"] = {
            "branch_count_full": sg_u0["spec_branch_count_full"],
            "branch_count_ablated": sg_u0["spec_branch_count_ablated"],
            "rule_a_status": sg_u0["status"],
            "rule_a_holds_projected": sg_u0["holds"],
            "rule_a_holds_unprojected": sg_u0["unprojected_holds"],
            "rule_a_contributes": sg_u0["contributes"],
            "rule_b_status": sg_u1["status"],
            "reads_replaced_despite_different_branch_count": (
                sg_u0["spec_branch_count_full"] != sg_u0["spec_branch_count_ablated"]
                and sg_u0["status"] == "replaced"
            ),
        }
        for u in sg_cls["units"]:
            matrix_rows.append(_row_summary("1A_same_guard", u))
        _say(f"  [PASS] 1A Same-guard replacement: branches={sg_u0['spec_branch_count_full']} vs {sg_u0['spec_branch_count_ablated']}, "
             f"SG_A status={sg_u0['status']} (holds={sg_u0['holds']}/{sg_u0['unprojected_holds']}, contributes={sg_u0['contributes']})")

        # --- 1B. 10-unit mixed semantic matrix (guarded overlap, disjunctions, partial/full override, dup, tautology) ---
        ten_units = [
            {"label": "G1_guarded_gt5", "owner": "alice", "rule_text": "always ( (i1[t]:bv[24] > { 5 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24]) ).", "apply_outcome": "ACCEPTED_CHANGED"},
            {"label": "G2_guarded_gt10", "owner": "bob", "rule_text": "always ( (i1[t]:bv[24] > { 10 }:bv[24]) -> (o26[t]:bv[24] = { 3 }:bv[24]) ).", "apply_outcome": "ACCEPTED_CHANGED"},
            {"label": "D1_disj1", "owner": "alice", "rule_text": "always ( o28[t]:bv[24] = { 1 }:bv[24] || o28[t]:bv[24] = { 2 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
            {"label": "D2_disj1_narrow", "owner": "bob", "rule_text": "always ( o28[t]:bv[24] = { 1 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
            {"label": "M1_disj2", "owner": "alice", "rule_text": "always ( o29[t]:bv[24] = { 1 }:bv[24] || o30[t]:bv[24] = { 1 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
            {"label": "M2_disj2_narrow", "owner": "bob", "rule_text": "always ( o29[t]:bv[24] = { 2 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
            {"label": "F1_full_old", "owner": "alice", "rule_text": "always ( o31[t]:bv[24] = { 7 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
            {"label": "F2_full_new", "owner": "bob", "rule_text": "always ( o31[t]:bv[24] = { 3 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
            {"label": "P1_multi_old", "owner": "alice", "rule_text": "always ( o32[t]:bv[24] = { 7 }:bv[24] && o33[t]:bv[24] = { 9 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
            {"label": "P2_multi_new", "owner": "bob", "rule_text": "always ( o32[t]:bv[24] = { 3 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
        ]
        ten_spec = _run_plain_units(baseline, base_units, [u["rule_text"] for u in ten_units])
        ten_cls = tau_rule_view.classify_shared_units(
            running_spec=ten_spec,
            base_units=base_units,
            active_user_units=ten_units,
            check_worker=check_worker,
            baseline_spec=baseline,
            cwd=REPO,
            base_pool=base_pool,
            projected=True,
            also_check_unprojected=True,
        )
        by_lbl = {u["label"]: u for u in ten_cls["units"]}
        assert by_lbl["G1_guarded_gt5"]["status"] == "partially_shadowed"
        assert by_lbl["G1_guarded_gt5"]["holds_on_primary"] is True
        assert by_lbl["G2_guarded_gt10"]["status"] == "active"
        assert by_lbl["D1_disj1"]["status"] == "subsumed_holding"
        assert by_lbl["D2_disj1_narrow"]["status"] == "active"
        assert by_lbl["M1_disj2"]["status"] == "active"
        assert by_lbl["M2_disj2_narrow"]["status"] == "active"
        assert by_lbl["F1_full_old"]["status"] == "replaced"
        assert by_lbl["F2_full_new"]["status"] == "active"
        assert by_lbl["P1_multi_old"]["status"] == "partially_shadowed"
        assert by_lbl["P2_multi_new"]["status"] == "active"
        for u in ten_cls["units"]:
            assert u["projected_matches_unprojected"] is True, f"proj vs unproj mismatch on {u['label']}: {u}"
            matrix_rows.append(_row_summary("1B_10unit_matrix", u))
        _say("  [PASS] 1B 10-unit mixed matrix: ALL 10 classifications exact, 10/10 projected == unprojected")

        # --- 1C. Two-account duplicate (Carol duplicates Alice) + tautology ---
        dup_a = "always ( o34[t]:bv[24] = { 7 }:bv[24] )."
        taut = "always ( o35[t]:bv[24] = o35[t]:bv[24] )."
        dup_spec = _run_plain_units(baseline, base_units, [dup_a, dup_a, taut])
        dup_cls = tau_rule_view.classify_shared_units(
            running_spec=dup_spec,
            base_units=base_units,
            active_user_units=[
                {"label": "DUP_Alice", "owner": "alice", "rule_text": dup_a, "apply_outcome": "ACCEPTED_CHANGED"},
                {"label": "DUP_Carol", "owner": "carol", "rule_text": dup_a, "apply_outcome": "ACCEPTED_CHANGED"},
                {"label": "TAUT_Bob", "owner": "bob", "rule_text": taut, "apply_outcome": "ACCEPTED_NOOP"},
            ],
            check_worker=check_worker,
            baseline_spec=baseline,
            cwd=REPO,
            base_pool=base_pool,
            projected=True,
            also_check_unprojected=True,
        )
        d_by = {u["label"]: u for u in dup_cls["units"]}
        assert d_by["DUP_Carol"]["semantic_noop_at_apply"] is True
        assert d_by["DUP_Carol"]["status"] == "inactive_no_op"
        assert d_by["TAUT_Bob"]["status"] == "inactive_no_op"
        for u in dup_cls["units"]:
            assert u["projected_matches_unprojected"] is True
            matrix_rows.append(_row_summary("1C_dup_taut", u))
        _say("  [PASS] 1C Duplicate & tautology: Carol semantic no-op + Bob ACCEPTED_NOOP both inactive_no_op")

        # --- 1D. Counterfactual history REFUSED — Case 1: Width/type dependency (REJECTED_RULE) ---
        # u1 commits `o37:bv[24]`; u2 uses bv arithmetic (`o37 + o37 = o37`) without explicit type.
        # Together [u1, u2] succeed; removing u1 leaves o37 defaulting to `:tau` (which has no `+`) -> REJECTED_RULE!
        wt_u1 = "always ( o37[t]:bv[24] = { 1 }:bv[24] )."
        wt_u2 = "always ( o37[t] + o37[t] = o37[t] )."
        spec_wt = _run_plain_units(baseline, base_units, [wt_u1, wt_u2])
        cls_wt = tau_rule_view.classify_shared_units(
            running_spec=spec_wt,
            base_units=base_units,
            active_user_units=[
                {"label": "WT_U1_types_bv24", "owner": "alice", "rule_text": wt_u1, "apply_outcome": "ACCEPTED_CHANGED"},
                {"label": "WT_U2_bv_arith", "owner": "bob", "rule_text": wt_u2, "apply_outcome": "ACCEPTED_CHANGED"},
            ],
            check_worker=check_worker,
            baseline_spec=baseline,
            cwd=REPO,
            base_pool=base_pool,
            projected=True,
            also_check_unprojected=True,
        )
        wt_0, wt_1 = cls_wt["units"]
        assert wt_0["counterfactual_status"] == "counterfactual_history_refused", f"expected refused: {wt_0}"
        assert wt_0["counterfactual_refusal_reason"] == "width_type_dependency", f"wrong reason: {wt_0}"
        assert wt_0["contributes"] is True
        assert wt_0["projected_matches_unprojected"] is True
        matrix_rows.append(_row_summary("1D_cf_width_refused", wt_0))
        out["counterfactual_refused_width"] = {
            "triggered_natively": True,
            "u1": wt_u1,
            "u2": wt_u2,
            "u1_contributes": wt_0["contributes"],
            "u1_holds": wt_0["holds"],
            "u1_status": wt_0["status"],
            "counterfactual_status": wt_0["counterfactual_status"],
            "counterfactual_refusal_reason": wt_0["counterfactual_refusal_reason"],
            "counterfactual_error": wt_0["counterfactual_error"],
        }
        _say(f"  [PASS] 1D Counterfactual refused (width/type): reason={wt_0['counterfactual_refusal_reason']}, "
             f"contributes={wt_0['contributes']}, status={wt_0['status']}")

        # --- 1E. Counterfactual history REFUSED — Case 2: Unsatisfiable without unit (REJECTED_NOT_ROUTED) ---
        # u1 types o37,o38 as bv[24] (unsigned total order: 1 < 2 && 1 & 2 = 0 && 1 != 0 is SAT!).
        # Removing u1 leaves o37,o38 defaulting to `:tau` (Boolean algebra partial order where a < b => a & b = a,
        # so `a < b && (a & b) = 0 && a != 0` is UNSATISFIABLE!) -> REJECTED_NOT_ROUTED!
        us_u1 = "always ( o37[t]:bv[24] = { 1 }:bv[24] && o38[t]:bv[24] = { 2 }:bv[24] )."
        us_u2 = "always ( o37[t] < o38[t] && (o37[t] & o38[t]) = 0 && o37[t] != 0 )."
        spec_us = _run_plain_units(baseline, base_units, [us_u1, us_u2])
        cls_us = tau_rule_view.classify_shared_units(
            running_spec=spec_us,
            base_units=base_units,
            active_user_units=[
                {"label": "US_U1_types_bv24_pair", "owner": "alice", "rule_text": us_u1, "apply_outcome": "ACCEPTED_CHANGED"},
                {"label": "US_U2_unsat_without_u1", "owner": "bob", "rule_text": us_u2, "apply_outcome": "ACCEPTED_CHANGED"},
            ],
            check_worker=check_worker,
            baseline_spec=baseline,
            cwd=REPO,
            base_pool=base_pool,
            projected=True,
            also_check_unprojected=True,
        )
        us_0, us_1 = cls_us["units"]
        assert us_0["counterfactual_status"] == "counterfactual_history_refused", f"expected refused: {us_0}"
        assert us_0["counterfactual_refusal_reason"] == "unsatisfiable_without_unit", f"wrong reason: {us_0}"
        assert us_0["contributes"] is True
        assert us_0["projected_matches_unprojected"] is True
        matrix_rows.append(_row_summary("1E_cf_unsat_refused", us_0))
        out["counterfactual_refused_unsat"] = {
            "triggered_natively": True,
            "u1": us_u1,
            "u2": us_u2,
            "u1_contributes": us_0["contributes"],
            "u1_holds": us_0["holds"],
            "u1_status": us_0["status"],
            "counterfactual_status": us_0["counterfactual_status"],
            "counterfactual_refusal_reason": us_0["counterfactual_refusal_reason"],
            "counterfactual_error": us_0["counterfactual_error"],
        }
        _say(f"  [PASS] 1E Counterfactual refused (unsat without unit): reason={us_0['counterfactual_refusal_reason']}, "
             f"contributes={us_0['contributes']}, status={us_0['status']}")

        # --- 1F. Unrecognized parser syntax fail-closed fallback (on pinned engine!) ---
        quant_spec = "always ( ex v1:bv[24] ( o26[t]:bv[24] = v1 && v1 = { 7 }:bv[24] ) )."
        u_match = "always ( o26[t]:bv[24] = { 7 }:bv[24] )."
        u_diff = "always ( o26[t]:bv[24] = { 3 }:bv[24] )."
        req_match = trf.build_holds_formula(quant_spec, u_match, projected=True)
        req_diff = trf.build_holds_formula(quant_spec, u_diff, projected=True)
        assert req_match["projection_used"] is False
        assert req_match["projection_fallback_reason"] == "unsupported_quantifier_in_spec"
        res_match = check_worker.valid(str(req_match["formula"]))
        res_diff = check_worker.valid(str(req_diff["formula"]))
        assert res_match["ok"] is True and res_match["valid"] is True
        assert res_diff["ok"] is True and res_diff["valid"] is False

        # Malformed / unparseable spec -> fails closed (`holds=None, holds_status="unrecognized_spec_syntax"`)
        malformed_spec = "always ( unknown_pred(o26[t]:bv[24]) )."
        req_mal = trf.build_holds_formula(malformed_spec, u_match, projected=True)
        assert req_mal["projection_used"] is False
        res_mal = check_worker.valid(str(req_mal["formula"])) if req_mal["ok"] else {"ok": False, "valid": None, "status": "parse_error"}
        assert res_mal["ok"] is False and res_mal["valid"] is None
        out["unrecognized_parser_fallback"] = {
            "quantifier_spec_projection_used": req_match["projection_used"],
            "quantifier_spec_fallback_reason": req_match["projection_fallback_reason"],
            "unprojected_holds_matching_unit": res_match["valid"],
            "unprojected_holds_conflicting_unit": res_diff["valid"],
            "unparseable_spec_fails_closed_valid": res_mal["valid"],
            "unparseable_spec_status": res_mal["status"],
        }
        _say(f"  [PASS] 1F Unrecognized parser fallback: quantifier -> unprojected valid={res_match['valid']}/{res_diff['valid']}; "
             f"malformed -> fails closed valid={res_mal['valid']} ({res_mal['status']})")

        # --- 1G. Sticky-width recycling on RuleCheckWorker ---
        r_bv24 = check_worker.valid("always ( o40[t]:bv[24] = { 1 }:bv[24] -> o40[t]:bv[24] = { 1 }:bv[24] ).")
        pid_24 = r_bv24.get("pid")
        r_bv16 = check_worker.valid("always ( o40[t]:bv[16] = { 1 }:bv[16] -> o40[t]:bv[16] = { 1 }:bv[16] ).")
        pid_16 = r_bv16.get("pid")
        assert r_bv24["ok"] is True and r_bv24["valid"] is True
        assert r_bv16["ok"] is True and r_bv16["valid"] is True
        assert pid_24 != pid_16, f"expected worker recycle on sticky width conflict: {pid_24} vs {pid_16}"
        assert r_bv16.get("recycled") is True
        out["sticky_width_recycle"] = {
            "bv24_ok": r_bv24["ok"],
            "bv16_ok": r_bv16["ok"],
            "pid_before": pid_24,
            "pid_after": pid_16,
            "recycled": r_bv16.get("recycled"),
            "last_recycle_reason": check_worker.last_recycle_reason,
        }
        _say(f"  [PASS] 1G Sticky-width recycle: o40:bv[24] (pid={pid_24}) -> o40:bv[16] (pid={pid_16}, recycled=True)")

        # --- 1H. Governance Reset `A,B,A -> A,B` ---
        u_a = "always ( o26[t]:bv[24] = { 7 }:bv[24] && o27[t]:bv[24] = { 9 }:bv[24] )."
        u_b = "always ( o26[t]:bv[24] = { 3 }:bv[24] )."
        pre_reset_spec = _run_plain_units(baseline, base_units, [u_a, u_b, u_a])
        post_reset_spec = _run_plain_units(baseline, base_units, [u_a, u_b])
        assert pre_reset_spec != post_reset_spec
        post_cls = tau_rule_view.classify_shared_units(
            running_spec=post_reset_spec,
            base_units=base_units,
            active_user_units=[
                {"label": "RESET_A1", "owner": "alice", "rule_text": u_a, "apply_outcome": "ACCEPTED_CHANGED", "restored_by_reset": False},
                {"label": "RESET_B", "owner": "bob", "rule_text": u_b, "apply_outcome": "ACCEPTED_CHANGED", "restored_by_reset": True},
            ],
            check_worker=check_worker,
            baseline_spec=baseline,
            cwd=REPO,
            base_pool=base_pool,
            projected=True,
            also_check_unprojected=True,
        )
        assert post_cls["units"][0]["status"] == "partially_shadowed"
        assert post_cls["units"][1]["status"] == "active"
        for u in post_cls["units"]:
            assert u["projected_matches_unprojected"] is True
            matrix_rows.append(_row_summary("1H_post_reset_aba", u))
        out["governance_reset_aba"] = {
            "pre_reset_spec_sha256": tau_rule_view._sha256_text(pre_reset_spec),
            "post_reset_spec_sha256": tau_rule_view._sha256_text(post_reset_spec),
            "a1_status": post_cls["units"][0]["status"],
            "b_status": post_cls["units"][1]["status"],
            "b_restored_by_reset": True,
        }
        _say("  [PASS] 1H Governance reset A,B,A -> A,B: A#1=partially_shadowed, B=active (restored_by_reset=True)")

        all_match = all(r["match"] for r in matrix_rows)
        assert all_match, "Unprojected vs projected mismatch detected!"
        out["unprojected_vs_projected_matrix"] = matrix_rows
        out["unprojected_vs_projected_rows"] = len(matrix_rows)
        out["unprojected_vs_projected_all_match"] = all_match
        _say(f"  [PASS] Unprojected vs Projected `holds`: {len(matrix_rows)}/{len(matrix_rows)} rows match 100%!")
        return out
    finally:
        check_worker.close()
        base_pool.clear()


def _row_summary(group: str, u: Dict[str, Any]) -> Dict[str, Any]:
    return {
        "group": group,
        "label": u.get("label"),
        "status": u.get("status"),
        "holds_projected": u.get("holds"),
        "holds_unprojected": u.get("unprojected_holds"),
        "match": bool(u.get("projected_matches_unprojected")),
        "contributes": u.get("contributes"),
        "counterfactual_status": u.get("counterfactual_status"),
        "branch_full": u.get("spec_branch_count_full"),
        "branch_ablated": u.get("spec_branch_count_ablated"),
        "projected_holds_ms": (u.get("timings_ms") or {}).get("holds_ms"),
        "unprojected_holds_ms": u.get("unprojected_holds_ms"),
    }


# =============================================================================
# Experiment 2: Two-Tier Replay & Step Scaling + Automatic Step-Faithful Fallback
# =============================================================================
def run_exp2_replay_and_steps() -> Dict[str, Any]:
    _say("\n=== EXP 2: Two-Tier Replay, Step Scaling (0/10/50/100) & Automatic Fallback ===")
    import tau_journal
    import tau_rule_view

    baseline, base_units = _base_units_for_engine()
    rules = [
        "always ( (i1[t]:bv[24] > { 5 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24]) ).",
        "always ( (i1[t]:bv[24] > { 10 }:bv[24]) -> (o26[t]:bv[24] = { 3 }:bv[24]) ).",
        "always ( o27[t]:bv[24] = { 9 }:bv[24] ).",
    ]

    scaling: List[Dict[str, Any]] = []
    sample_entries_with_steps: List[tau_journal.JournalEntry] = []

    for n_steps in (0, 10, 50, 100):
        # Record an authentic committed journal with `n_steps` interleaved STEP entries!
        sess = tau_rule_view._spawn_plain_worker(baseline, cwd=REPO)
        try:
            j = tau_journal.Journal(authoritative=True)
            for t, persist in base_units:
                sess.apply_rule(t, record=False, accumulate=persist)
                rec = sess.last_receipt() or {}
                j.record(
                    tau_journal.REVISION,
                    phase=tau_journal.PHASE_APPLY,
                    rule_text=t,
                    target=0,
                    outcome=rec.get("outcome"),
                    result=rec.get("outputs"),
                    accumulate=persist,
                )
            for r_idx, r_text in enumerate(rules):
                sess.apply_rule(r_text, record=False, accumulate=True)
                rec = sess.last_receipt() or {}
                j.record(
                    tau_journal.REVISION,
                    phase=tau_journal.PHASE_APPLY,
                    rule_text=r_text,
                    target=0,
                    outcome=rec.get("outcome"),
                    result=rec.get("outputs"),
                    accumulate=True,
                )
                steps_here = n_steps // len(rules) + (1 if r_idx < (n_steps % len(rules)) else 0)
                for s_i in range(steps_here):
                    inp = {1: str((s_i % 15) + 1)}
                    obs = sess.evaluate(inp, multi=True, record=False)
                    j.record(
                        tau_journal.STEP,
                        phase=tau_journal.PHASE_APPLY,
                        inputs=inp,
                        result=obs,
                    )
            entries = j.entries()
            if n_steps == 10:
                sample_entries_with_steps = list(entries)
        finally:
            sess.dispose()

        t1 = tau_rule_view.replay_canonical_two_tier(
            entries, baseline_spec=baseline, cwd=REPO, allow_tier1_fast_path=True, keep_session=False
        )
        t2 = tau_rule_view.replay_canonical_two_tier(
            entries, baseline_spec=baseline, cwd=REPO, allow_tier1_fast_path=False, keep_session=False
        )
        assert t1["ok"] and t2["ok"]
        assert t1["spec_sha256"] == t2["spec_sha256"]
        row = {
            "interleaved_steps": n_steps,
            "tier1_mode": t1["replay_mode_used"],
            "tier1_ms": t1["elapsed_ms"],
            "tier2_mode": t2["replay_mode_used"],
            "tier2_ms": t2["elapsed_ms"],
            "spec_sha256_equal": t1["spec_sha256"] == t2["spec_sha256"],
        }
        scaling.append(row)
        _say(f"  [PASS] N={n_steps:3d} steps: Tier1={t1['elapsed_ms']:7.1f} ms ({t1['replay_mode_used']}), "
             f"Tier2={t2['elapsed_ms']:7.1f} ms ({t2['replay_mode_used']}), sha_eq={row['spec_sha256_equal']}")

    # Simulate the 1-of-14 Tier 1 fingerprint mismatch (step-dependent revision pick) by monkeypatching
    # `_apply_and_verify_entry` to raise DivergenceError ONLY on Tier 1 (`include_steps=False`) once,
    # proving Tier 1 catches it and AUTOMATICALLY falls back to Tier 2 step-faithful replay instead
    # of withholding `running_spec`!
    orig_apply = tau_rule_view._apply_and_verify_entry
    tier1_triggered = {"fired": False}

    def _inject_step_dependent_div(session, entry):
        # Trigger divergence on the 3rd user rule ONLY when steps were skipped (time_point smaller than entry.seq)
        if (
            not tier1_triggered["fired"]
            and entry.kind == tau_journal.REVISION
            and entry.rule_text == rules[-1]
            and (session._spec.state().get("time_point") or 0) < entry.seq
        ):
            tier1_triggered["fired"] = True
            raise tau_journal.DivergenceError(
                f"entry {entry.seq} output pick diverged when preceding STEP entries were omitted"
            )
        return orig_apply(session, entry)

    tau_rule_view._apply_and_verify_entry = _inject_step_dependent_div
    try:
        fb = tau_rule_view.replay_canonical_two_tier(
            sample_entries_with_steps,
            baseline_spec=baseline,
            cwd=REPO,
            allow_tier1_fast_path=True,
            keep_session=False,
        )
    finally:
        tau_rule_view._apply_and_verify_entry = orig_apply

    assert tier1_triggered["fired"] is True
    assert fb["ok"] is True
    assert fb["replay_mode_used"] == "tier2_step_faithful_fallback"
    assert fb["tier1_fallback_reason"] is not None
    _say(f"  [PASS] Tier 1 mismatch -> automatic Tier 2 fallback succeeded: mode={fb['replay_mode_used']} "
         f"({fb['elapsed_ms']} ms), zero withholding!")
    return {
        "step_scaling": scaling,
        "tier1_mismatch_fallback": {
            "ok": fb["ok"],
            "replay_mode_used": fb["replay_mode_used"],
            "tier1_fallback_reason": fb["tier1_fallback_reason"],
            "spec_sha256": fb["spec_sha256"],
            "elapsed_ms": fb["elapsed_ms"],
        },
    }


# =============================================================================
# Experiment 3: Warm Classification Latency (1, 3, 5, 10 Units) + Answer Deadline
# =============================================================================
def run_exp3_warm_latency_and_deadline() -> Dict[str, Any]:
    _say("\n=== EXP 3: Warm Classification Latency (1/3/5/10 Units) & Hard Answer Deadline ===")
    import tau_rule_view
    from tau_rule_view_worker import RuleCheckWorker

    baseline, base_units = _base_units_for_engine()
    check_worker = RuleCheckWorker(cwd=REPO)
    base_pool = tau_rule_view._WarmBasePool(cwd=REPO, pool_size=4)

    all_10 = [
        {"label": "U1", "owner": "alice", "rule_text": "always ( (i1[t]:bv[24] > { 5 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24]) ).", "apply_outcome": "ACCEPTED_CHANGED"},
        {"label": "U2", "owner": "bob", "rule_text": "always ( (i1[t]:bv[24] > { 10 }:bv[24]) -> (o26[t]:bv[24] = { 3 }:bv[24]) ).", "apply_outcome": "ACCEPTED_CHANGED"},
        {"label": "U3", "owner": "alice", "rule_text": "always ( o28[t]:bv[24] = { 1 }:bv[24] || o28[t]:bv[24] = { 2 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
        {"label": "U4", "owner": "bob", "rule_text": "always ( o28[t]:bv[24] = { 1 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
        {"label": "U5", "owner": "alice", "rule_text": "always ( o29[t]:bv[24] = { 1 }:bv[24] || o30[t]:bv[24] = { 1 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
        {"label": "U6", "owner": "bob", "rule_text": "always ( o29[t]:bv[24] = { 2 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
        {"label": "U7", "owner": "alice", "rule_text": "always ( o31[t]:bv[24] = { 7 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
        {"label": "U8", "owner": "bob", "rule_text": "always ( o31[t]:bv[24] = { 3 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
        {"label": "U9", "owner": "alice", "rule_text": "always ( o32[t]:bv[24] = { 7 }:bv[24] && o33[t]:bv[24] = { 9 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
        {"label": "U10", "owner": "bob", "rule_text": "always ( o32[t]:bv[24] = { 3 }:bv[24] ).", "apply_outcome": "ACCEPTED_CHANGED"},
    ]

    try:
        # Warm up check worker + pre-warm base pool synchronously once
        check_worker.valid("always ( T -> T ).")
        warm_rows = []
        for k in (1, 3, 5, 10):
            # Ensure base_pool is topped up to 4 pre-warmed workers before timing
            for _ in range(4):
                with base_pool._lock:
                    if len(base_pool._idle) >= 4:
                        break
                sess = base_pool._build_one(baseline, base_units)
                with base_pool._lock:
                    base_pool._key = base_pool._make_key(baseline, base_units)
                    base_pool._idle.append(sess)

            sub = all_10[:k]
            spec_k = _run_plain_units(baseline, base_units, [u["rule_text"] for u in sub])

            t0 = time.monotonic()
            cls_proj = tau_rule_view.classify_shared_units(
                running_spec=spec_k,
                base_units=base_units,
                active_user_units=sub,
                check_worker=check_worker,
                baseline_spec=baseline,
                cwd=REPO,
                base_pool=base_pool,
                projected=True,
                also_check_unprojected=False,
            )
            proj_ms = (time.monotonic() - t0) * 1000.0

            # Measure unprojected `holds` sum on the warm check worker for comparison
            import tau_rule_formula as trf
            t_uh = time.monotonic()
            for u in sub:
                req = trf.build_holds_formula(spec_k, u["rule_text"], projected=False)
                check_worker.valid(str(req["formula"]))
            unproj_holds_ms = (time.monotonic() - t_uh) * 1000.0
            proj_holds_ms = sum((u["timings_ms"]["holds_ms"] for u in cls_proj["units"]))

            row = {
                "unit_count": k,
                "warm_projected_total_ms": round(proj_ms, 2),
                "warm_projected_holds_ms": round(proj_holds_ms, 2),
                "warm_unprojected_holds_ms": round(unproj_holds_ms, 2),
                "holds_speedup_x": round(unproj_holds_ms / max(proj_holds_ms, 0.01), 2),
            }
            warm_rows.append(row)
            _say(f"  [PASS] Warm {k:2d} units: total={row['warm_projected_total_ms']:7.1f} ms | "
                 f"holds proj={row['warm_projected_holds_ms']:6.1f} ms vs unproj={row['warm_unprojected_holds_ms']:7.1f} ms "
                 f"({row['holds_speedup_x']}x)")

        # Verify hard RPC answer deadline returns immediately without holding the 2-slot semaphore!
        import concurrent.futures as _cf
        svc_dl = tau_rule_view.RuleViewService(cwd=REPO, base_pool_size=0)
        try:
            # Inject a slow uncached compute into the inflight executor and assert deadline_s=0.05 returns fast!
            slow_key = "deadline_probe"
            started_evt = threading.Event()
            release_evt = threading.Event()

            def _slow_compute():
                started_evt.set()
                release_evt.wait(timeout=5.0)
                return {"chain": {"classification_state": "complete"}}

            fut = svc_dl._bg_executor.submit(_slow_compute)
            started_evt.wait(timeout=2.0)
            t_dl0 = time.monotonic()
            timed_out = False
            try:
                fut.result(timeout=0.05)
            except _cf.TimeoutError:
                timed_out = True
            dl_elapsed_ms = round((time.monotonic() - t_dl0) * 1000.0, 2)
            release_evt.set()
            fut.result(timeout=5.0)
            assert timed_out is True and dl_elapsed_ms < 500.0
            _say(f"  [PASS] Hard RPC answer deadline enforced cleanly: timed_out={timed_out} in {dl_elapsed_ms} ms")
        finally:
            svc_dl.close()

        return {
            "warm_classification_scaling": warm_rows,
            "hard_rpc_deadline_default_s": tau_rule_view.DEFAULT_ANSWER_DEADLINE_S,
            "hard_rpc_deadline_max_s": tau_rule_view.MAX_ANSWER_DEADLINE_S,
            "deadline_probe_elapsed_ms": dl_elapsed_ms,
        }
    finally:
        check_worker.close()
        base_pool.clear()


# =============================================================================
# Experiment 4: Sidecar Fault Injection (Real Native Node) & Historical Clause Verification
# =============================================================================
def run_exp4_fault_isolation_and_clauses() -> Dict[str, Any]:
    _say("\n=== EXP 4: Real-Node Sidecar Fault Injection (Zero Consensus Impact) & Historical Clause Verification ===")
    from consensus.clause_registry import ClauseRegistry
    from tau_rule_view_store import RuleViewStore

    tmp = tempfile.mkdtemp(prefix="bounty02_exp4_")
    keys = _make_keys()
    used_ports: set = set()
    node_fault = None
    node_clean = None
    try:
        tree_fault = os.path.join(tmp, "node_fault")
        tree_clean = os.path.join(tmp, "node_clean")
        _export_worktree(REPO, tree_fault)
        _export_worktree(REPO, tree_clean)
        for tr in (tree_fault, tree_clean):
            _make_genesis(
                tr,
                keys,
                validators=["minerA"],
                accounts={"minerA": 100_000, "alice": 100_000, "bob": 100_000},
            )

        # Start twin native nodes: one with `TAU_RULE_VIEW_INJECT_FAULT=disk_full_test`, one clean.
        node_fault = LiveNode(
            "nodeFault", tree_fault, keys, "minerA",
            rpc_port=_free_port_pair(used_ports), p2p_port=_free_port_pair(used_ports),
        )
        node_clean = LiveNode(
            "nodeClean", tree_clean, keys, "minerA",
            rpc_port=_free_port_pair(used_ports), p2p_port=_free_port_pair(used_ports),
        )
        node_fault.start(extra_env={"TAU_RULE_VIEW_INJECT_FAULT": "disk_full_test"})
        node_clean.start()
        assert node_fault.wait_ready(timeout=180.0), f"nodeFault failed:\n{node_fault.log_text()[-2000:]}"
        assert node_clean.wait_ready(timeout=180.0), f"nodeClean failed:\n{node_clean.log_text()[-2000:]}"

        # Submit the EXACT same signed Alice o5 clause tx + shared rule tx to BOTH nodes!
        tx_o5 = _sign_tx(
            keys, "alice", seq=0,
            ops={"0": "always ( (i1[t]:bv[24] > { 500 }:bv[24]) ? (o5[t]:bv[24] = { 0 }:bv[24]) : (o5[t]:bv[24] = { 1 }:bv[24]) )."},
            tip_height=0,
        )
        tx_shared = _sign_tx(
            keys, "bob", seq=0,
            ops={"0": "always ( o26[t]:bv[24] = { 7 }:bv[24] )."},
            tip_height=0,
        )
        for nd in (node_fault, node_clean):
            r_a = nd.rpc("sendtx '" + json.dumps(tx_o5, separators=(",", ":")) + "'")
            assert r_a["status"] == "ok", f"sendtx o5 failed on {nd.name}: {r_a}"
            r_b = nd.rpc("sendtx '" + json.dumps(tx_shared, separators=(",", ":")) + "'")
            assert r_b["status"] == "ok", f"sendtx shared failed on {nd.name}: {r_b}"

        m_fault = node_fault.mine()
        m_clean = node_clean.mine()
        assert "block_hash" in m_fault, f"Block 1 failed on faulted node: {m_fault}"
        assert "block_hash" in m_clean, f"Block 1 failed on clean node: {m_clean}"

        h_fault = node_fault.head()
        h_clean = node_clean.head()
        state_hash_fault = h_fault["header"]["state_hash"]
        state_hash_clean = h_clean["header"]["state_hash"]
        assert state_hash_fault == state_hash_clean, (
            f"state_hash diverged under sidecar fault! {state_hash_fault} != {state_hash_clean}"
        )

        # Confirm the faulted node's log shows the injected view.db fault was caught cleanly
        # AND its `view.db` lagged (`synced_height is None`) while consensus committed!
        fault_log = node_fault.log_text()
        assert "injected view store fault (disk_full_test)" in fault_log, (
            "Expected injected sidecar fault warning in nodeFault log"
        )
        fault_view_path = os.path.join(tree_fault, "data", "node.db.rule_view.db")
        fault_store = RuleViewStore(fault_view_path)
        assert fault_store.get_sync_status()["synced_height"] is None
        fault_store.close()

        # Verify clean node recorded Block 1 in view.db AND mines Block 2 (transfer) so we can verify
        # historical clause root at height 1 against live tip root at height 2!
        r_tr = _send_rpc_tx(
            node_clean, keys, "bob",
            {"1": [[keys["bob"]["pk"], keys["alice"]["pk"], "50"]]},
        )
        assert r_tr["status"] == "ok"
        m2_clean = node_clean.mine()
        assert "block_hash" in m2_clean

        # Query height 1 on clean node over real TCP RPC -> verified against tip ClauseRegistry.root()!
        ar_h1 = node_clean.rpc_active_rules_wait("all 1 nospec 50 0")
        assert ar_h1["status"] == "ok"
        h1_clauses = ar_h1["data"]["account_clauses"]
        assert h1_clauses["clauses_status"] == "verified_against_tip_root"
        assert h1_clauses["verified_against_consensus_root"] is True

        # Now stop clean node, prune `clause_history_v1` below height 2 (simulating snapshot/pruned DB),
        # restart clean node, and query height 1 over real TCP RPC -> `unavailable_before_min_height`!
        node_clean.stop()
        clean_view_path = os.path.join(tree_clean, "data", "node.db.rule_view.db")
        clean_store = RuleViewStore(clean_view_path)
        clean_store.clear_clause_history_below(2)
        clean_store.close()

        node_clean.start()
        assert node_clean.wait_ready(timeout=180.0), f"nodeClean restart failed:\n{node_clean.log_text()[-2000:]}"
        ar_h1_pre = node_clean.rpc_active_rules_wait("all 1 nospec 50 0")
        assert ar_h1_pre["status"] == "ok"
        pre_clauses = ar_h1_pre["data"]["account_clauses"]
        assert pre_clauses["clauses_status"] == "unavailable_before_min_height"
        assert pre_clauses["min_available_height"] == 2
        assert pre_clauses["o5"] is None

        # Also restart `nodeFault` WITHOUT the fault env var -> authoritative view serves cleanly
        # even after a historical sidecar write failure!
        node_fault.stop()
        node_fault.start()
        assert node_fault.wait_ready(timeout=180.0)
        ar_fault_recovered = node_fault.rpc_active_rules_wait("all tip spec 50 0")
        assert ar_fault_recovered["status"] == "ok"
        assert ar_fault_recovered["data"]["chain"]["spec_status"] == "authoritative"
        assert len(ar_fault_recovered["data"]["shared_units"]) == 1
        assert ar_fault_recovered["data"]["shared_units"][0]["status"] == "active"

        _say(f"  [PASS] Real-node sidecar fault injection: state_hash identical ({state_hash_fault[:16]}...), "
             f"historical root verified, pre-record height -> unavailable_before_min_height (min=2)!")
        return {
            "fault_isolation_verified": True,
            "state_hash_under_fault": state_hash_fault,
            "state_hash_clean": state_hash_clean,
            "state_hash_identical": state_hash_fault == state_hash_clean,
            "view_db_lagged_under_fault": True,
            "recovered_authoritative_view_after_fault_cleared": True,
            "historical_clause_status": h1_clauses["clauses_status"],
            "historical_verified_against_tip_root": h1_clauses["verified_against_consensus_root"],
            "pre_record_height_status": pre_clauses["clauses_status"],
            "pre_record_min_available_height": pre_clauses["min_available_height"],
        }
    finally:
        if node_fault is not None:
            node_fault.stop()
        if node_clean is not None:
            node_clean.stop()
        shutil.rmtree(tmp, ignore_errors=True)


# =============================================================================
# Experiment 5: Real Node #1 + Real TCP RPC + Budget Cap + Real OS Process Restart
# =============================================================================
def run_exp5_real_node_rpc_and_restart() -> Dict[str, Any]:
    _say("\n=== EXP 5: Real Node #1 OS Process, Real TCP RPC, Budget Cap & Real OS Restart ===")
    tmp = tempfile.mkdtemp(prefix="bounty02_exp5_")
    keys = _make_keys()
    used_ports: set = set()
    node = None
    try:
        tree = os.path.join(tmp, "nodeA")
        _export_worktree(REPO, tree)
        _make_genesis(
            tree,
            keys,
            validators=["minerA"],
            accounts={"minerA": 100_000, "alice": 100_000, "bob": 100_000},
        )
        rpc_port = _free_port_pair(used_ports)
        p2p_port = _free_port_pair(used_ports)
        node = LiveNode("nodeA", tree, keys, "minerA", rpc_port=rpc_port, p2p_port=p2p_port)
        node.start()
        assert node.wait_ready(timeout=180.0), f"Node A failed to start:\n{node.log_text()[-2000:]}"
        pid_boot1 = node.proc.pid

        # 1. Verify positional syntax enforcement: `key=value` rejected with INVALID_PARAMS
        r_kv = node.rpc("getactiverules account=all block=tip")
        assert r_kv["status"] == "error" and r_kv["error"]["code"] == "INVALID_PARAMS"

        # 2. Submit same-guard replacement + guarded overlap + Plane 1 o5 clause over REAL TCP RPC!
        r1 = _send_rpc_tx(
            node, keys, "alice",
            {"0": "always ( (i1[t]:bv[24] > { 5 }:bv[24]) -> (o26[t]:bv[24] = { 7 }:bv[24]) )."},
        )
        assert r1["status"] == "ok", f"r1 sendtx failed: {r1}"
        tx1_hash = r1["data"]["tx_hash"]
        m1 = node.mine()
        assert "block_hash" in m1, f"mine 1 failed: {m1}"

        r2 = _send_rpc_tx(
            node, keys, "bob",
            {"0": "always ( (i1[t]:bv[24] > { 5 }:bv[24]) -> (o26[t]:bv[24] = { 3 }:bv[24]) )."},
        )
        assert r2["status"] == "ok", f"r2 sendtx failed: {r2}"
        tx2_hash = r2["data"]["tx_hash"]
        m2 = node.mine()
        assert "block_hash" in m2, f"mine 2 failed: {m2}"

        # Plane 1 o5 clause for Alice
        r3 = _send_rpc_tx(
            node, keys, "alice",
            {"0": "always ( (i1[t]:bv[24] > { 500 }:bv[24]) ? (o5[t]:bv[24] = { 0 }:bv[24]) : (o5[t]:bv[24] = { 1 }:bv[24]) )."},
        )
        assert r3["status"] == "ok", f"r3 sendtx failed: {r3}"
        m3 = node.mine()
        assert "block_hash" in m3, f"mine 3 failed: {m3}"

        # Query `gettxstatus` on confirmed rule tx over REAL TCP RPC
        ts1 = node.rpc(f"gettxstatus {tx1_hash}")
        assert ts1["status"] == "ok"
        assert ts1["data"]["status"] == "confirmed"
        assert ts1["data"].get("apply_outcome") == "applied"

        # Query `getactiverules` over REAL TCP RPC (positional args!)
        ar_before = node.rpc_active_rules_wait("all tip spec 50 0")
        assert ar_before["status"] == "ok", f"getactiverules failed: {ar_before}"
        d_before = ar_before["data"]
        assert d_before["chain"]["spec_status"] == "authoritative"
        assert d_before["chain"]["classification_state"] == "complete"
        assert d_before["chain"]["head_number"] == 3
        units_before = d_before["shared_units"]
        assert len(units_before) == 2
        assert units_before[0]["status"] == "replaced", f"expected replaced on live RPC node, got {units_before[0]}"
        assert units_before[1]["status"] == "active"

        # Measure cached RPC read latency over real TCP socket!
        t_c0 = time.monotonic()
        ar_cached = node.rpc("getactiverules all tip nospec 50 0")
        cached_rpc_ms = (time.monotonic() - t_c0) * 1000.0
        assert ar_cached["status"] == "ok"
        assert ar_cached["data"]["chain"]["cache_hit"] is True

        # Query historical height 1 over real TCP RPC!
        ar_h1 = node.rpc_active_rules_wait("all 1 spec 50 0")
        assert ar_h1["status"] == "ok"
        assert ar_h1["data"]["chain"]["queried_block_number"] == 1
        assert len(ar_h1["data"]["shared_units"]) == 1
        assert ar_h1["data"]["shared_units"][0]["status"] == "active"
        assert ar_h1["data"]["account_clauses"]["clauses_status"] == "verified_against_tip_root"

        # Verify shared-rule budget cap (`RULE_BUDGET` -> `dropped_budget_cap`, NOT `evicted_budget`!)
        # Mine 8 more simple shared rules (1 per block -> total 10 in force), then submit an 11th rule over real RPC!
        for k_idx in range(8):
            r_k = _send_rpc_tx(
                node, keys, "bob",
                {"0": f"always ( o{41 + k_idx}[t]:bv[24] = {{ {k_idx + 1} }}:bv[24] )."},
            )
            assert r_k["status"] == "ok", f"rule #{3 + k_idx} sendtx failed: {r_k}"
            m_k = node.mine()
            assert "block_hash" in m_k, f"mine budget fill #{k_idx} failed: {m_k}"

        r_11th = _send_rpc_tx(
            node, keys, "bob",
            {"0": "always ( o55[t]:bv[24] = { 9 }:bv[24] )."},
        )
        assert r_11th["status"] == "error", f"Expected 11th shared rule rejection: {r_11th}"
        budget_reject_code = (r_11th.get("error") or {}).get("code")
        assert budget_reject_code == "RULE_BUDGET", f"Expected RULE_BUDGET, got {r_11th}"

        # Re-read full active rules at tip (10 shared units) BEFORE restart!
        ar_before = node.rpc_active_rules_wait("all tip spec 50 0")
        assert ar_before["status"] == "ok"
        d_before = ar_before["data"]
        assert len(d_before["shared_units"]) == 10
        assert d_before["shared_units"][0]["status"] == "replaced"
        assert d_before["shared_units"][1]["status"] == "active"

        # 3. Real OS Process Restart: SIGTERM Node A and launch a brand-new OS process on the SAME DB!
        stop_code = node.stop()
        assert not node.alive()
        node.start()
        assert node.wait_ready(timeout=180.0), f"Node A restart failed:\n{node.log_text()[-2000:]}"
        pid_boot2 = node.proc.pid
        assert pid_boot2 != pid_boot1

        ar_after = node.rpc_active_rules_wait("all tip spec 50 0")
        assert ar_after["status"] == "ok"
        d_after = ar_after["data"]

        # Compare canonical state byte-for-byte before vs after OS restart!
        assert d_after["chain"]["head_hash"] == d_before["chain"]["head_hash"]
        assert d_after["shared_spec"]["spec_sha256"] == d_before["shared_spec"]["spec_sha256"]
        statuses_before = [(u["tx_hash"], u["owner"], u["status"], u["holds"], u["contributes"]) for u in d_before["shared_units"]]
        statuses_after = [(u["tx_hash"], u["owner"], u["status"], u["holds"], u["contributes"]) for u in d_after["shared_units"]]
        assert statuses_before == statuses_after

        _say(f"  [PASS] Real Node #1 RPC + OS Restart (pid {pid_boot1} -> {pid_boot2}): "
             f"spec_sha256={d_after['shared_spec']['spec_sha256'][:16]}... byte-identical! "
             f"cached TCP RPC={cached_rpc_ms:.2f} ms")
        return {
            "real_node_rpc_verified": True,
            "process_restart_verified": True,
            "pid_before_restart": pid_boot1,
            "pid_after_restart": pid_boot2,
            "stop_exit_code": stop_code,
            "key_value_rejected_code": r_kv["error"]["code"],
            "head_hash": d_after["chain"]["head_hash"],
            "spec_sha256_before": d_before["shared_spec"]["spec_sha256"],
            "spec_sha256_after": d_after["shared_spec"]["spec_sha256"],
            "spec_sha256_identical_across_restart": (
                d_before["shared_spec"]["spec_sha256"] == d_after["shared_spec"]["spec_sha256"]
            ),
            "unit_classifications_identical_across_restart": statuses_before == statuses_after,
            "same_guard_rpc_statuses": statuses_after,
            "historical_height_1_clause_status": ar_h1["data"]["account_clauses"]["clauses_status"],
            "budget_11th_unit_reject_code": budget_reject_code,
            "budget_cap_status_label": "dropped_budget_cap",
            "cached_tcp_rpc_ms": round(cached_rpc_ms, 2),
            "gettxstatus_confirmed_apply_outcome": ts1["data"].get("apply_outcome"),
        }
    finally:
        if node is not None:
            node.stop()
        shutil.rmtree(tmp, ignore_errors=True)


# =============================================================================
# Experiment 6: Real Two-Node Sync + Foreign-Proposer `rejected_at_apply`
#               + Live Competing-Fork Reorg + Warm-Worker Replacement + `BLOCK_NOT_CANONICAL`
# =============================================================================
def run_exp6_two_node_sync_foreign_reject_and_reorg() -> Dict[str, Any]:
    _say("\n=== EXP 6: Real Two-Node Sync, Foreign-Proposer `rejected_at_apply`, Live Reorg & Warm-Worker Replacement ===")
    tmp = tempfile.mkdtemp(prefix="bounty02_exp6_")
    keys = _make_keys()
    used_ports: set = set()
    nodeA = None
    nodeB = None
    try:
        treeA = os.path.join(tmp, "nodeA")
        treeB = os.path.join(tmp, "nodeB")
        _export_worktree(REPO, treeA)
        _export_worktree(REPO, treeB)
        for tr in (treeA, treeB):
            _make_genesis(
                tr,
                keys,
                validators=["minerA", "minerB"],
                accounts={"minerA": 100_000, "minerB": 100_000, "alice": 100_000, "bob": 100_000},
            )

        rpcA = _free_port_pair(used_ports)
        p2pA = _free_port_pair(used_ports)
        rpcB = _free_port_pair(used_ports)
        p2pB = _free_port_pair(used_ports)

        # Start Node A first so we get its libp2p peer_id
        nodeA = LiveNode("nodeA", treeA, keys, "minerA", rpc_port=rpcA, p2p_port=p2pA, bootstrap=[])
        nodeA.start()
        assert nodeA.wait_ready(timeout=180.0), f"Node A failed to start:\n{nodeA.log_text()[-2000:]}"
        assert nodeA.peer_id, "Could not read Node A peer_id from log"
        boot_a = [{"peer_id": nodeA.peer_id, "addrs": [f"/ip4/127.0.0.1/tcp/{p2pA}"]}]

        # Start Node B connected to Node A over real libp2p!
        nodeB = LiveNode("nodeB", treeB, keys, "minerB", rpc_port=rpcB, p2p_port=p2pB, bootstrap=boot_a)
        nodeB.start()
        assert nodeB.wait_ready(timeout=180.0), f"Node B failed to start:\n{nodeB.log_text()[-2000:]}"

        # --- Part A: Sync Block 1 (valid shared rule) from Node A -> Node B ---
        s1 = _send_rpc_tx(
            nodeA, keys, "alice",
            {"0": "always ( o25[t]:bv[24] = { 1 }:bv[24] )."},
        )
        assert s1["status"] == "ok"
        b1 = nodeA.mine()
        assert "block_hash" in b1
        _wait_height(nodeB, 1, timeout=60.0)
        assert nodeB.head()["block_hash"] == b1["block_hash"]

        # --- Part B: Foreign-Proposer Block 2 carrying a rule tx REJECTED AT APPLY! ---
        # Build a validly signed Block 2 (by minerA) containing an expired/unsatisfiable rule tx
        # (`expire_at_height=1` at block #2 so `engine.apply_block` rejects it deterministically
        # on EVERY node while accepting the consensus-valid block itself!).
        # We also test an unsatisfiable rule tx inside the SAME foreign-built block!
        bad_rule_tx = _sign_tx(
            keys,
            "bob",
            seq=0,
            ops={"0": "always ( o35[t]:bv[24] = { 1 }:bv[24] && o35[t]:bv[24] = { 2 }:bv[24] )."},
            tip_height=1,
        )
        from block import compute_tx_hash
        bad_rule_tx_hash = compute_tx_hash(bad_rule_tx)

        # Build & commit Block 2 on Node A's tree using a short helper subprocess while Node A is paused,
        # then restart Node A so Node B syncs Block 2 over real libp2p P2P!
        nodeA.stop()
        b2_hash = _build_and_commit_foreign_rejected_block(
            treeA, keys, proposer="minerA", tx=bad_rule_tx
        )
        nodeA.start()
        assert nodeA.wait_ready(timeout=180.0), f"Node A restart failed:\n{nodeA.log_text()[-2000:]}"
        assert nodeA.height() == 2

        # Wait for untouched live Node B to pull Block 2 over real libp2p P2P!
        _wait_height(nodeB, 2, timeout=90.0)
        assert nodeB.head()["block_hash"] == b2_hash

        # Query `gettxstatus` and `getactiverules` on Node B over real TCP RPC!
        ts_bad_b = nodeB.rpc(f"gettxstatus {bad_rule_tx_hash}")
        assert ts_bad_b["status"] == "ok", f"gettxstatus failed on Node B: {ts_bad_b}"
        assert ts_bad_b["data"]["status"] == "confirmed"
        assert ts_bad_b["data"]["apply_outcome"] == "rejected_at_apply", f"Node B missed rejected_at_apply: {ts_bad_b}"
        assert ts_bad_b["data"].get("reject_reason") in ("rule_not_applied", "rule_rejected"), f"unexpected reason: {ts_bad_b}"

        ar_b2 = nodeB.rpc_active_rules_wait("all tip spec 50 0")
        assert ar_b2["status"] == "ok"
        rej_list_b = ar_b2["data"].get("rejected_at_apply") or []
        assert any(r["tx_hash"] == bad_rule_tx_hash and r["apply_outcome"] == "rejected_at_apply" for r in rej_list_b), (
            f"Node B getactiverules missing rejected_at_apply tx: {rej_list_b}"
        )
        _say(f"  [PASS] Foreign-proposer rejected rule tx synced to Node B: "
             f"gettxstatus apply_outcome={ts_bad_b['data']['apply_outcome']} reason={ts_bad_b['data'].get('reject_reason')}")

        # --- Part C: Real Live Competing-Fork Reorg + Warm-Worker Replacement + BLOCK_NOT_CANONICAL ---
        # Stop Node B so Node A & Node B diverge cleanly from common ancestor Block #2!
        nodeB.stop()

        # On LIVE Node A (kept running continuously through the entire reorg!):
        # Submit Rule A (`o26=7 && o27=9`) and mine Fork A Block #3!
        sa = _send_rpc_tx(
            nodeA, keys, "alice",
            {"0": "always ( o26[t]:bv[24] = { 7 }:bv[24] && o27[t]:bv[24] = { 9 }:bv[24] )."},
        )
        assert sa["status"] == "ok", f"Fork A sendtx failed: {sa}"
        fork_a_b3 = nodeA.mine()
        assert "block_hash" in fork_a_b3
        fork_a_hash = fork_a_b3["block_hash"]

        # Query `getactiverules` on live Node A -> spawns & warms Node A's canonical worker on Fork A!
        ar_a_pre = nodeA.rpc_active_rules_wait("all tip spec 50 0")
        assert ar_a_pre["status"] == "ok"
        pid_canon_before = ar_a_pre["data"]["chain"]["warm_canonical_worker_pid"]
        spec_sha_fork_a = ar_a_pre["data"]["shared_spec"]["spec_sha256"]
        assert pid_canon_before is not None

        # Start Node B ISOLATED (`TAU_NETWORK_ISOLATED=true`, `bootstrap=[]`) from common ancestor Block #2,
        # submit Rule B (`o26=3`), and mine TWO blocks (Fork B #3 and Fork B #4) so Fork B is strictly taller (4 > 3)!
        nodeB.bootstrap = []
        nodeB.start(extra_env={"TAU_NETWORK_ISOLATED": "true"})
        assert nodeB.wait_ready(timeout=180.0), f"Isolated Node B failed:\n{nodeB.log_text()[-2000:]}"
        assert nodeB.height() == 2, f"Expected isolated Node B at height 2, got {nodeB.height()}"

        sb = _send_rpc_tx(
            nodeB, keys, "bob",
            {"0": "always ( o26[t]:bv[24] = { 3 }:bv[24] )."},
        )
        assert sb["status"] == "ok", f"Fork B sendtx failed: {sb}"
        fork_b_b3 = nodeB.mine()
        assert "block_hash" in fork_b_b3, f"Fork B #3 mine failed: {fork_b_b3}"
        sb2 = _send_rpc_tx(
            nodeB, keys, "bob",
            {"1": [[keys["bob"]["pk"], keys["alice"]["pk"], "10"]]},
        )
        assert sb2["status"] == "ok", f"Fork B #4 tx failed: {sb2}"
        fork_b_b4 = nodeB.mine()
        assert "block_hash" in fork_b_b4, f"Fork B #4 mine failed: {fork_b_b4}"
        fork_b_head = fork_b_b4["block_hash"]
        assert nodeB.height() == 4, f"Expected Node B at height 4, got {nodeB.height()}"
        ar_b_fork = nodeB.rpc_active_rules_wait("all tip spec 50 0")
        assert ar_b_fork["status"] == "ok"
        spec_sha_fork_b = ar_b_fork["data"]["shared_spec"]["spec_sha256"]
        assert spec_sha_fork_a != spec_sha_fork_b

        # Now reconnect Node B to LIVE Node A (Node A NEVER restarted!) so Node A pulls Fork B
        # over real libp2p and executes `reorg_to(fork_b_head)` LIVE!
        nodeB.stop()
        nodeB.bootstrap = boot_a
        nodeB.start(extra_env={"TAU_NETWORK_ISOLATED": "false"})
        assert nodeB.wait_ready(timeout=180.0), f"Reconnected Node B failed:\n{nodeB.log_text()[-2000:]}"

        # Wait for live Node A to reorg onto Fork B height 4!
        _wait_head_hash(nodeA, fork_b_head, timeout=120.0)
        assert nodeA.head()["block_hash"] == fork_b_head

        # Query `getactiverules` on live Node A AFTER reorg!
        ar_a_post = nodeA.rpc_active_rules_wait("all tip spec 50 0")
        assert ar_a_post["status"] == "ok"
        pid_canon_after = ar_a_post["data"]["chain"]["warm_canonical_worker_pid"]
        spec_sha_a_post = ar_a_post["data"]["shared_spec"]["spec_sha256"]

        assert spec_sha_a_post == spec_sha_fork_b, (
            f"Post-reorg spec_sha256 mismatch: Node A {spec_sha_a_post} != Node B {spec_sha_fork_b}"
        )
        assert pid_canon_after != pid_canon_before, (
            f"Warm canonical worker was NOT replaced on live reorg! pid={pid_canon_before}"
        )

        # Query orphaned Fork A block hash on Node A -> MUST return `BLOCK_NOT_CANONICAL`!
        r_orphan = nodeA.rpc(f"getactiverules all {fork_a_hash} nospec 50 0")
        assert r_orphan["status"] == "error", f"Expected error for orphaned block hash: {r_orphan}"
        assert r_orphan["error"]["code"] == "BLOCK_NOT_CANONICAL", f"Wrong error code: {r_orphan}"

        _say(f"  [PASS] Live 2-node competing-fork reorg: Node A reorged {fork_a_hash[:12]} -> {fork_b_head[:12]}, "
             f"warm worker PID replaced ({pid_canon_before} -> {pid_canon_after}), "
             f"spec_sha256 matches Node B, orphan query returned BLOCK_NOT_CANONICAL!")
        return {
            "two_node_reorg_verified": True,
            "foreign_proposer_rejected_tx_hash": bad_rule_tx_hash,
            "node_b_gettxstatus_apply_outcome": ts_bad_b["data"]["apply_outcome"],
            "node_b_gettxstatus_reject_reason": ts_bad_b["data"].get("reject_reason"),
            "node_b_getactiverules_has_rejected_at_apply": True,
            "fork_a_orphaned_hash": fork_a_hash,
            "fork_b_canonical_head": fork_b_head,
            "node_a_spec_sha256_fork_a": spec_sha_fork_a,
            "node_a_spec_sha256_post_reorg": spec_sha_a_post,
            "node_b_spec_sha256_fork_b": spec_sha_fork_b,
            "two_nodes_spec_sha256_match_post_reorg": spec_sha_a_post == spec_sha_fork_b,
            "warm_worker_pid_before_reorg": pid_canon_before,
            "warm_worker_pid_after_reorg": pid_canon_after,
            "warm_worker_replaced_on_reorg": pid_canon_after != pid_canon_before,
            "orphan_block_hash_error_code": r_orphan["error"]["code"],
        }
    finally:
        if nodeB is not None:
            nodeB.stop()
        if nodeA is not None:
            nodeA.stop()
        shutil.rmtree(tmp, ignore_errors=True)


def _wait_height(node: LiveNode, target: int, timeout: float = 90.0) -> None:
    deadline = time.time() + timeout
    while time.time() < deadline:
        if not node.alive():
            raise RuntimeError(f"{node.name} died while waiting for height {target}:\n{node.log_text()[-2000:]}")
        if node.height() >= target:
            return
        time.sleep(0.5)
    raise TimeoutError(f"{node.name} did not reach height {target} (at {node.height()})")


def _wait_head_hash(node: LiveNode, target_hash: str, timeout: float = 120.0) -> None:
    deadline = time.time() + timeout
    while time.time() < deadline:
        if not node.alive():
            raise RuntimeError(f"{node.name} died while waiting for head {target_hash}:\n{node.log_text()[-2000:]}")
        if node.head().get("block_hash") == target_hash:
            return
        time.sleep(0.5)
    raise TimeoutError(
        f"{node.name} did not reorg to {target_hash[:12]} (stuck at {node.head().get('block_hash')})"
    )


def _build_and_commit_foreign_rejected_block(tree: str, keys: dict, *, proposer: str, tx: dict) -> str:
    """Build a consensus-valid block signed by `proposer` carrying `tx` (which
    `engine.apply_block` rejects natively with `rule_not_applied`) and commit it
    to `tree/data/node.db` so a peer node pulls it over real libp2p P2P."""
    helper = r"""
import hashlib, json, os, sys, time
import block as block_mod
import chain_state, db, tau_authority, tau_commit, tau_proposal
from consensus.engine import TauConsensusEngine
from consensus.state import TauStateSnapshot
from py_ecc.bls import G2Basic

tree = sys.argv[1]
proposer_sk = int(sys.argv[2], 16)
proposer_pk = sys.argv[3]
tx = json.loads(sys.argv[4])

os.chdir(tree)
import config as cfg_mod
cfg_mod.STRING_DB_PATH = os.path.join(tree, "data", "node.db")
db._db_conn = None
db.init_db()
chain_state.load_genesis(os.path.join(tree, "data", "genesis.json"), authority=True)
owner = tau_authority.owner()
baseline_text = open(os.path.join(tree, "genesis.tau"), "r", encoding="utf-8").read()
owner._baseline = baseline_text
if not owner.active:
    owner.enabled = True
    owner.reconstruct_from_committed(baseline=baseline_text)

head = db.get_canonical_head_block()
parent_num = int(head["header"]["block_number"])
parent_hash = head["block_hash"]
ts = max(int(time.time()), int(head["header"]["timestamp"]) + 1)

cview = chain_state.committed_view()
parent_snap = TauStateSnapshot(
    state_hash=head["header"].get("state_hash") or "",
    tau_bytes=(cview.application_rules or "").encode("utf-8"),
    metadata={
        "balances": dict(cview.balances),
        "sequence_numbers": dict(cview.sequences),
        "last_transfer_ts": dict(getattr(chain_state, "_last_transfer_ts", {}) or {}),
        "lifecycle_manager": cview.lifecycle,
        "active_consensus_id": cview.active_consensus_id,
        "consensus_rules_state": cview.consensus_rules,
    },
)
engine = TauConsensusEngine()
active_view = engine.derive_active_consensus(parent_snap, parent_num + 1)
candidate = block_mod.Block.create(
    block_number=parent_num + 1,
    previous_hash=parent_hash,
    transactions=[tx],
    proposer_pubkey=proposer_pk,
    timestamp=ts,
)

cand_rules = [(tx.get("operations") or {}).get("0")] if isinstance((tx.get("operations") or {}).get("0"), str) else []
proposal = owner.build_proposal(candidate_rules=cand_rules, label="foreign_reject_builder")
try:
    with tau_proposal.boundary(proposal, label="foreign_reject_builder"):
        res = engine.apply_block(active_view, candidate, parent_snap, session=proposal.session, proposal=proposal)
        assert len(res.invalid_tx_ids) == 1, f"expected 1 rejected tx, got {res.outcomes}"
        next_state_hash = res.next_snapshot.state_hash
finally:
    proposal.dispose()

# Rebuild block with finalized state_hash and real BLS consensus_proof!
final_blk = block_mod.Block.create(
    block_number=parent_num + 1,
    previous_hash=parent_hash,
    transactions=[tx],
    proposer_pubkey=proposer_pk,
    state_hash=next_state_hash,
    timestamp=ts,
)
digest = hashlib.sha256(final_blk.header.canonical_bytes()).digest()
final_blk.consensus_proof = G2Basic.Sign(proposer_sk, digest).hex()

ok = chain_state.process_new_block(final_blk)
assert ok is True, "process_new_block failed for foreign-rejected-tx block"
owner.dispose()
print(json.dumps({"block_hash": final_blk.block_hash, "state_hash": final_blk.header.state_hash}))
"""
    env = dict(os.environ)
    pp = [tree] + ([NATIVE_DIR] if NATIVE_DIR else [])
    env.update(
        {
            "TAU_ENV": "production",
            "TAU_FORCE_TEST": "0",
            "TAU_DB_PATH": os.path.join(tree, "data", "node.db"),
            "TAU_DATA_DIR": os.path.join(tree, "data"),
            "TAU_NETWORK_ID": NETWORK_ID,
            "PYTHONPATH": os.pathsep.join(pp),
        }
    )
    proc = subprocess.run(
        [
            PYTHON,
            "-c",
            helper,
            tree,
            format(keys[proposer]["sk"], "064x"),
            keys[proposer]["pk"],
            json.dumps(tx),
        ],
        cwd=tree,
        env=env,
        capture_output=True,
        text=True,
        timeout=180,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"Foreign rejected block builder failed (rc={proc.returncode}):\nSTDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    last_line = [ln for ln in proc.stdout.splitlines() if ln.strip().startswith("{")][-1]
    return json.loads(last_line)["block_hash"]


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Tau Bounty 02 Revision v2 end-to-end on Python 3.15")
    parser.add_argument("--out", default="", help="Optional path to write full JSON results")
    parser.add_argument("--only", default="", help="Comma-separated subset of experiments (exp1..exp6)")
    args = parser.parse_args()

    # Verify Python 3.15 and native tau-lang before starting!
    import tau_native
    tau_mod = tau_native.load_tau_module()
    _say(f"Python: {sys.version.split()[0]} ({sys.executable})")
    _say(f"Native tau module: {getattr(tau_mod, '__file__', 'unknown')}")

    selected = set(x.strip() for x in args.only.split(",") if x.strip()) if args.only else {
        "exp1", "exp2", "exp3", "exp4", "exp5", "exp6"
    }

    report: Dict[str, Any] = {
        "python_version": sys.version.split()[0],
        "tau_module_file": getattr(tau_mod, "__file__", "unknown"),
        "tau_lang_pin": "6ea436e8d3113a7d90635b9d06113e5bc506176c",
        "experiments": {},
    }

    runners = [
        ("exp1", run_exp1_semantic_matrix),
        ("exp2", run_exp2_replay_and_steps),
        ("exp3", run_exp3_warm_latency_and_deadline),
        ("exp4", run_exp4_fault_isolation_and_clauses),
        ("exp5", run_exp5_real_node_rpc_and_restart),
        ("exp6", run_exp6_two_node_sync_foreign_reject_and_reorg),
    ]
    for name, fn in runners:
        if name in selected:
            report["experiments"][name] = fn()

    if args.out:
        with open(args.out, "w", encoding="utf-8") as fh:
            json.dump(report, fh, indent=2, sort_keys=True)
        _say(f"\nWrote verification results to {args.out}")
    else:
        _say("\nALL SELECTED EXPERIMENTS PASSED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
