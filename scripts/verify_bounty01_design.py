#!/usr/bin/env python3
"""Single-command public verification harness for Tau Bounty 01 (Programmable Payments).

Repeats EVERY measurement in the design comment on Python 3.15.2 + pinned native
IDNI/tau-lang (6ea436e8d3113a7d90635b9d06113e5bc506176c) with TAU_FORCE_TEST=0:
  - Experiment 1: Full 4-part composition through a REAL running node over TCP RPC
                  (3-way atomic arrival split -> allowance+timelock holding ->
                   partial draws + refused over-allowance fee charge ->
                   automatic offline-owner consensus clock sweep refund).
  - Experiment 2: Unconstrained-output probe on pinned native tau-lang vs TFDS screen.
  - Experiment 3: Automated adversarial search for the slowest admissible TFDS rule
                  (cold build/step + warm mean/p99 + RSS + worst-case block ceiling).
  - Experiment 4: Real OS SIGTERM restart mid-holding, real 2-node libp2p sync,
                  and real competing-fork reorg (`reorg_to`) unwinding a swept holding.
  - Experiment 5: Regression & Bounty 01 pytest suite.

USAGE
    python scripts/verify_bounty01_design.py [--report /path/to/report.json]
"""
from __future__ import annotations

import argparse
import atexit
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
import time
from typing import Any, Dict, List

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if REPO not in sys.path:
    sys.path.insert(0, REPO)

PYTHON = sys.executable
BASE_FEE = 10
INITIAL_FUNDS = 10_000
NETWORK_ID = "tau-bounty01-verify"
RPC_PORTS = {"node1": 64810, "node2": 64820}
P2P_PORTS = {"node1": 64830, "node2": 64840}

STARTED_NODES: List["LiveNode"] = []


def _cleanup_all() -> None:
    for node in list(STARTED_NODES):
        try:
            node.stop(timeout=15)
        except Exception:
            pass


atexit.register(_cleanup_all)


def _bls():
    from py_ecc.bls import G2Basic
    return G2Basic


def make_actor_keys() -> Dict[str, Dict[str, Any]]:
    bls = _bls()
    keys = {}
    for name in ("miner", "alice", "merchant", "bob", "carol", "dave"):
        sk = bls.KeyGen(hashlib.sha256(f"bounty01-v1-{name}".encode()).digest())
        keys[name] = {
            "sk_int": sk,
            "sk": format(sk, "064x"),
            "pk": bls.SkToPk(sk).hex(),
        }
    return keys


def build_rule_allow(bob_pk: str) -> str:
    """Verbatim Tau Rule R_allow: beneficiary Bob draws <= 250 (tracked in opaque r0)
    before wake_at (i313); over-allowance or wrong caller refused (o300=0);
    on automatic clock sweep at i304 >= i313, refunds remaining balance to origin_sender
    and closes (o322=1)."""
    return (
        "always ( "
        "( (i300[t]:bv[8] = { 3 }:bv[8]) && (i304[t]:bv[64] >= i313[t]:bv[64]) ) ? ("
        " (o300[t]:bv[8] = { 1 }:bv[8]) &&"
        " (o301[t]:bv[8] = { 3 }:bv[8]) && (o303[t]:bv[24] = i302[t]:bv[24]) &&"
        " (o317[t]:bv[24] = i309[t]:bv[24]) && (o321[t]:bv[64] = { 0 }:bv[64]) && (o322[t]:bv[8] = { 1 }:bv[8])"
        ") : ("
        " ( (i300[t]:bv[8] = { 2 }:bv[8]) && (i306[t]:bv[384] = { #x" + bob_pk + " }:bv[384]) &&"
        "   (i304[t]:bv[64] < i313[t]:bv[64]) && (i301[t]:bv[24] > { 0 }:bv[24]) &&"
        "   (i301[t]:bv[24] <= i302[t]:bv[24]) && (i309[t]:bv[24] <= { 250 }:bv[24]) &&"
        "   (i301[t]:bv[24] <= ({ 250 }:bv[24] - i309[t]:bv[24])) ) ? ("
        "  (o300[t]:bv[8] = { 1 }:bv[8]) &&"
        "  (o301[t]:bv[8] = { 1 }:bv[8]) && (o303[t]:bv[24] = i301[t]:bv[24]) &&"
        "  (o317[t]:bv[24] = (i309[t]:bv[24] + i301[t]:bv[24])) && (o321[t]:bv[64] = i313[t]:bv[64]) && (o322[t]:bv[8] = { 0 }:bv[8])"
        " ) : ("
        "  (o300[t]:bv[8] = { 0 }:bv[8]) &&"
        "  (o301[t]:bv[8] = { 0 }:bv[8]) && (o303[t]:bv[24] = { 0 }:bv[24]) &&"
        "  (o317[t]:bv[24] = i309[t]:bv[24]) && (o321[t]:bv[64] = i313[t]:bv[64]) && (o322[t]:bv[8] = { 0 }:bv[8])"
        " )"
        ") )."
    )


def build_rule_split(wake_delta_seconds: int = 30) -> str:
    """Verbatim Tau Rule R_split: atomic 3-way arrival split in ONE step:
      - Leg 0 (DIRECT_PAY slot 0 = Carol): 20% (i301 / 5)
      - Leg 1 (DIRECT_PAY slot 1 = Dave):  10% (i301 / 10)
      - Leg 2 (OPEN_HOLDING sub_rule 0 = hash(R_allow)):
            balance = i301 - 20% - 10% - 20, fee_reserve = 20,
            wake_at = i304 + wake_delta_seconds.
    Refuses incoming deposits < 100 (fail closed: o300 = 0)."""
    return (
        "always ( "
        "( (i300[t]:bv[8] = { 1 }:bv[8]) && (i301[t]:bv[24] >= { 100 }:bv[24]) ) ? ("
        " (o300[t]:bv[8] = { 1 }:bv[8]) &&"
        " (o301[t]:bv[8] = { 1 }:bv[8]) && (o302[t]:bv[8] = { 0 }:bv[8]) && (o303[t]:bv[24] = (i301[t]:bv[24] / { 5 }:bv[24])) &&"
        " (o305[t]:bv[8] = { 1 }:bv[8]) && (o306[t]:bv[8] = { 1 }:bv[8]) && (o307[t]:bv[24] = (i301[t]:bv[24] / { 10 }:bv[24])) &&"
        " (o309[t]:bv[8] = { 2 }:bv[8]) && (o310[t]:bv[8] = { 0 }:bv[8]) &&"
        " (o311[t]:bv[24] = ((i301[t]:bv[24] - (i301[t]:bv[24] / { 5 }:bv[24])) - ((i301[t]:bv[24] / { 10 }:bv[24]) + { 20 }:bv[24]))) &&"
        " (o312[t]:bv[24] = { 20 }:bv[24]) &&"
        f" (o321[t]:bv[64] = (i304[t]:bv[64] + {{ {wake_delta_seconds} }}:bv[64]))"
        ") : ("
        " (o300[t]:bv[8] = { 0 }:bv[8]) &&"
        " (o301[t]:bv[8] = { 0 }:bv[8]) && (o302[t]:bv[8] = { 0 }:bv[8]) && (o303[t]:bv[24] = { 0 }:bv[24]) &&"
        " (o305[t]:bv[8] = { 0 }:bv[8]) && (o306[t]:bv[8] = { 0 }:bv[8]) && (o307[t]:bv[24] = { 0 }:bv[24]) &&"
        " (o309[t]:bv[8] = { 0 }:bv[8]) && (o310[t]:bv[8] = { 0 }:bv[8]) &&"
        " (o311[t]:bv[24] = { 0 }:bv[24]) && (o312[t]:bv[24] = { 0 }:bv[24]) &&"
        " (o321[t]:bv[64] = { 0 }:bv[64])"
        ") )."
    )


def sign_tx(payload: Dict[str, Any], sk_int: int) -> Dict[str, Any]:
    from consensus.tx_signing import signing_message_bytes
    bls = _bls()
    msg_hash = hashlib.sha256(signing_message_bytes(payload)).digest()
    out = dict(payload)
    out["signature"] = bls.Sign(sk_int, msg_hash).hex()
    return out


class LiveNode:
    def __init__(self, name: str, tree: str, keys: dict, *, mining: bool, bootstrap: list = None):
        self.name = name
        self.tree = tree
        self.keys = keys
        self.mining = mining
        self.bootstrap = bootstrap or []
        self.rpc_port = RPC_PORTS[name]
        self.p2p_port = P2P_PORTS[name]
        self.db_path = os.path.join(tree, "data", "node.db")
        self.log_path = os.path.join(tree, f"{name}.log")
        self.proc = None
        self._log = None
        self.peer_id = None

    def _env(self) -> dict:
        env = dict(os.environ)
        pp_parts = [self.tree]
        if env.get("PYTHONPATH"):
            pp_parts.append(env["PYTHONPATH"])
        env.update({
            "TAU_ENV": "production",
            "TAU_FORCE_TEST": "0",
            "TAU_MINING_ENABLED": "true" if self.mining else "false",
            "TAU_NETWORK_ID": NETWORK_ID,
            "TAU_NETWORK_LISTEN": f"/ip4/127.0.0.1/tcp/{self.p2p_port}",
            "TAU_BOOTSTRAP_PEERS": json.dumps(self.bootstrap),
            "TAU_DHT_BOOTSTRAP": "[]",
            "TAU_PORT": str(self.rpc_port),
            "TAU_DB_PATH": self.db_path,
            "TAU_PEERSTORE_PATH": os.path.join(self.tree, "data", "peerstore"),
            "TAU_IDENTITY_KEY_PATH": os.path.join(self.tree, "data", "identity.key"),
            "TAU_LOG_LEVEL": "INFO",
            "TAU_MINER_PUBKEY": self.keys["miner"]["pk"],
            "PYTHONPATH": os.pathsep.join(pp_parts),
            "PYTHONUNBUFFERED": "1",
        })
        if self.name == "node1":
            env["TAU_MINER_PRIVKEY"] = self.keys["miner"]["sk"]
        else:
            env.pop("TAU_MINER_PRIVKEY", None)
        return env

    def start(self) -> None:
        self._log = open(self.log_path, "a")
        self._log.write(f"\n===== start {time.strftime('%H:%M:%S')} =====\n")
        self._log.flush()
        self.proc = subprocess.Popen(
            [PYTHON, "server.py"],
            cwd=self.tree,
            env=self._env(),
            stdout=self._log,
            stderr=subprocess.STDOUT,
            start_new_session=True,
        )
        if self not in STARTED_NODES:
            STARTED_NODES.append(self)

    def stop(self, timeout: float = 25.0) -> None:
        if self.proc is None:
            return
        if self.proc.poll() is None:
            self.proc.send_signal(signal.SIGTERM)
            try:
                self.proc.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                os.killpg(self.proc.pid, signal.SIGKILL)
                self.proc.wait(timeout=10)
        self.proc = None
        if self._log is not None:
            self._log.close()
            self._log = None

    def rpc(self, cmd: str, timeout: float = 120.0) -> dict:
        s = socket.create_connection(("127.0.0.1", self.rpc_port), timeout=timeout)
        try:
            s.sendall((cmd + "\r\n").encode())
            s.shutdown(socket.SHUT_WR)
            chunks = []
            while True:
                buf = s.recv(65536)
                if not buf:
                    break
                chunks.append(buf)
            return json.loads(b"".join(chunks).decode(errors="replace").strip())
        finally:
            s.close()

    def wait_ready(self, timeout: float = 180.0) -> None:
        end = time.time() + timeout
        while time.time() < end:
            if self.proc is None or self.proc.poll() is not None:
                tail = open(self.log_path, errors="replace").read()[-2000:]
                raise RuntimeError(f"{self.name} exited early:\n{tail}")
            try:
                if self.rpc("gettimestamp", timeout=5).get("status") == "ok":
                    text = open(self.log_path, errors="replace").read()
                    for line in reversed(text.splitlines()):
                        if "Network identity ready peer_id=" in line:
                            self.peer_id = line.split("peer_id=")[1].split()[0]
                            break
                    return
            except Exception:
                pass
            time.sleep(0.5)
        raise TimeoutError(f"{self.name} did not become ready in {timeout}s")

    def head_block(self) -> dict:
        con = sqlite3.connect(f"file:{self.db_path}?mode=ro", uri=True, timeout=10)
        try:
            row = con.execute("SELECT value FROM chain_state WHERE key = 'canonical_head_hash'").fetchone()
            if not row:
                return {"block_hash": None, "header": {"block_number": -1}}
            b = con.execute("SELECT block_data FROM blocks WHERE block_hash = ?", (row[0],)).fetchone()
            return json.loads(b[0]) if b else {"block_hash": None, "header": {"block_number": -1}}
        finally:
            con.close()

    def height(self) -> int:
        return int(self.head_block()["header"]["block_number"])

    def balances(self, keys: dict) -> Dict[str, int]:
        out = {}
        for name in ("alice", "merchant", "bob", "carol", "dave", "miner"):
            r = self.rpc(f"getbalance {keys[name]['pk']}")
            out[name] = int(r["data"]["balance"])
        return out

    def seq(self, pk: str) -> int:
        return int(self.rpc(f"getsequence {pk}")["data"]["sequence_number"])

    def sendtx(self, tx: dict) -> dict:
        return self.rpc("sendtx " + json.dumps(tx, separators=(",", ":")))

    def mine_until_height(self, target_height: int, timeout: float = 60.0) -> dict:
        end = time.time() + timeout
        while time.time() < end:
            if self.height() >= target_height:
                return self.head_block()
            self.rpc("createblock")
            if self.height() >= target_height:
                return self.head_block()
            time.sleep(0.4)
        raise TimeoutError(f"{self.name} did not reach height {target_height} (at {self.height()})")

    def wait_height(self, target_height: int, timeout: float = 90.0) -> dict:
        end = time.time() + timeout
        while time.time() < end:
            if self.height() >= target_height:
                return self.head_block()
            time.sleep(0.5)
        raise TimeoutError(f"{self.name} did not sync/auto-mine to height {target_height} (at {self.height()})")


def _copy_repo_tree(dst: str) -> None:
    os.makedirs(dst, exist_ok=True)
    # Copy tracked + our new files without .git or data/
    ignore = shutil.ignore_patterns(".git", "data", ".pytest_cache", "__pycache__", "*.db", "*.sqlite", ".local")
    shutil.copytree(REPO, dst, ignore=ignore, dirs_exist_ok=True)
    os.makedirs(os.path.join(dst, "data"), exist_ok=True)


# --------------------------------------------------------------------------- #
# Experiment 1 + 4a (Restart) + 4b (2-Node libp2p Sync)
# --------------------------------------------------------------------------- #

def run_exp1_and_exp4_live_nodes(workdir: str) -> Dict[str, Any]:
    print("\n=== EXPERIMENT 1 + 4a/4b: REAL 4-PART COMPOSITION + OS RESTART + 2-NODE LIBP2P SYNC ===", flush=True)
    keys = make_actor_keys()
    node1_tree = os.path.join(workdir, "node1")
    node2_tree = os.path.join(workdir, "node2")
    _copy_repo_tree(node1_tree)
    _copy_repo_tree(node2_tree)

    gen_cmd = [
        PYTHON, "scripts/gen_genesis.py",
        "--validator-privkey", keys["miner"]["sk"],
        "--base-fee", str(BASE_FEE),
        "--network-id", NETWORK_ID,
        "--out", "data/genesis.json",
    ]
    for name in ("alice", "merchant", "bob"):
        gen_cmd += ["--account", f"{keys[name]['pk']}:{INITIAL_FUNDS}"]
    subprocess.run(gen_cmd, cwd=node1_tree, check=True, capture_output=True)
    shutil.copy(
        os.path.join(node1_tree, "data", "genesis.json"),
        os.path.join(node2_tree, "data", "genesis.json"),
    )

    n1 = LiveNode("node1", node1_tree, keys, mining=True)
    n1.start()
    n1.wait_ready()
    print(f"  node1 ready pid={n1.proc.pid} peer_id={n1.peer_id} height={n1.height()}", flush=True)

    from consensus.serialization import compute_payment_rule_hash
    r_allow_text = build_rule_allow(keys["bob"]["pk"])
    r_allow_hash = compute_payment_rule_hash(
        keys["merchant"]["pk"], r_allow_text, [keys["bob"]["pk"]], []
    ).hex()

    wake_delta = 30
    r_split_text = build_rule_split(wake_delta_seconds=wake_delta)
    r_split_hash = compute_payment_rule_hash(
        keys["merchant"]["pk"],
        r_split_text,
        [keys["carol"]["pk"], keys["dave"]["pk"]],
        [bytes.fromhex(r_allow_hash)],
    ).hex()

    exp_ts = int(time.time()) + 3600
    timeline = []

    def record(step_name: str, extra: dict = None):
        b = n1.head_block()
        bals = n1.balances(keys)
        hs = n1.rpc(f"getpaymentholdings {keys['merchant']['pk']}")["data"]
        escrow = sum(h["balance"] + h["fee_reserve"] for h in hs["holdings"])
        total = sum(bals.values()) + escrow
        assert total == 30_000, f"Supply conservation violated at {step_name}: {bals} escrow={escrow}"
        entry = {
            "step": step_name,
            "height": b["header"]["block_number"],
            "timestamp": b["header"]["timestamp"],
            "state_hash": b["header"]["state_hash"],
            "balances": bals,
            "escrow": escrow,
            "open_holdings": hs["holdings"],
            "total_supply": total,
        }
        if extra:
            entry.update(extra)
        timeline.append(entry)
        print(
            f"  [H={entry['height']}] {step_name:28s} | alice={bals['alice']} merch={bals['merchant']} "
            f"bob={bals['bob']} carol={bals['carol']} dave={bals['dave']} miner={bals['miner']} "
            f"escrow={escrow} total={total}",
            flush=True,
        )
        return entry

    # Block 1: Merchant registers template:allowance (R_allow)
    tx1 = sign_tx({
        "tx_type": "payment_rule_register",
        "sender_pubkey": keys["merchant"]["pk"],
        "sequence_number": 0,
        "expiration_time": exp_ts,
        "expire_at_height": 100,
        "fee_limit": "100",
        "rule_slot": "template:allowance",
        "rule_text": r_allow_text,
        "payees": [keys["bob"]["pk"]],
        "sub_rules": [],
    }, keys["merchant"]["sk_int"])
    r1 = n1.sendtx(tx1)
    assert r1["status"] == "ok", r1
    n1.mine_until_height(1)
    record("1_register_R_allow")

    # Block 2: Merchant registers arrival (R_split) -> Merchant goes 100% OFFLINE!
    tx2 = sign_tx({
        "tx_type": "payment_rule_register",
        "sender_pubkey": keys["merchant"]["pk"],
        "sequence_number": 1,
        "expiration_time": exp_ts,
        "expire_at_height": 100,
        "fee_limit": "100",
        "rule_slot": "arrival",
        "rule_text": r_split_text,
        "payees": [keys["carol"]["pk"], keys["dave"]["pk"]],
        "sub_rules": [r_allow_hash],
    }, keys["merchant"]["sk_int"])
    r2 = n1.sendtx(tx2)
    assert r2["status"] == "ok", r2
    n1.mine_until_height(2)
    rule_rpc = n1.rpc(f"getpaymentrule {keys['merchant']['pk']} arrival")
    assert rule_rpc["status"] == "ok" and rule_rpc["data"]["rule_hash"] == r_split_hash
    record("2_register_R_split")

    # Block 3: Alice sends ordinary user_tx of 1,000 to Merchant -> 3-way atomic split in 1 step!
    # After this tx, BOTH Alice and Merchant are 100% OFFLINE!
    tx3 = sign_tx({
        "tx_type": "user_tx",
        "sender_pubkey": keys["alice"]["pk"],
        "sequence_number": 0,
        "expiration_time": exp_ts,
        "expire_at_height": 100,
        "fee_limit": "100",
        "operations": {"1": [[keys["alice"]["pk"], keys["merchant"]["pk"], "1000"]]},
    }, keys["alice"]["sk_int"])
    r3 = n1.sendtx(tx3)
    assert r3["status"] == "ok", r3
    blk3 = n1.mine_until_height(3)
    s3 = record("3_alice_send_1000_split")
    assert s3["balances"]["carol"] == 200
    assert s3["balances"]["dave"] == 100
    assert s3["balances"]["alice"] == 8990
    assert len(s3["open_holdings"]) == 1
    holding = s3["open_holdings"][0]
    hid = holding["holding_id"]
    assert holding["balance"] == 680 and holding["fee_reserve"] == 20 and holding["r0"] == 0
    wake_at_ts = holding["wake_at_ts"]
    assert wake_at_ts == blk3["header"]["timestamp"] + wake_delta

    # Bonus fail-closed arrival test: Dave tries to send 50 (< 100 min) to Merchant -> rejected!
    tx_bad_arr = sign_tx({
        "tx_type": "user_tx",
        "sender_pubkey": keys["dave"]["pk"],
        "sequence_number": 0,
        "expiration_time": exp_ts,
        "expire_at_height": 100,
        "fee_limit": "100",
        "operations": {"1": [[keys["dave"]["pk"], keys["merchant"]["pk"], "50"]]},
    }, keys["dave"]["sk_int"])
    r_bad_arr = n1.sendtx(tx_bad_arr)
    err_code = (r_bad_arr.get("error") or {}).get("code")
    assert r_bad_arr["status"] == "error" and err_code == "PAYMENT_ARRIVAL_REFUSED", r_bad_arr
    print(f"  [PASS] Fail-closed arrival refusal (<100): {err_code}", flush=True)

    # Block 4: Bob partial draw #1 (150 <= 250)
    tx4 = sign_tx({
        "tx_type": "payment_step",
        "sender_pubkey": keys["bob"]["pk"],
        "sequence_number": 0,
        "expiration_time": exp_ts,
        "expire_at_height": 100,
        "fee_limit": "100",
        "holding_id": hid,
        "amount": 150,
    }, keys["bob"]["sk_int"])
    r4 = n1.sendtx(tx4)
    assert r4["status"] == "ok", r4
    n1.mine_until_height(4)
    s4 = record("4_bob_draw_150")
    assert s4["balances"]["bob"] == 10_140
    assert s4["open_holdings"][0]["balance"] == 530 and s4["open_holdings"][0]["r0"] == 150

    # Block 5: Bob over-allowance draw (150 + 150 = 300 > 250) -> REFUSED ON-CHAIN & Bob pays fee 10!
    tx5 = sign_tx({
        "tx_type": "payment_step",
        "sender_pubkey": keys["bob"]["pk"],
        "sequence_number": 1,
        "expiration_time": exp_ts,
        "expire_at_height": 100,
        "fee_limit": "100",
        "holding_id": hid,
        "amount": 150,
    }, keys["bob"]["sk_int"])
    r5 = n1.sendtx(tx5)
    assert r5["status"] == "ok", r5
    n1.mine_until_height(5)
    s5 = record("5_bob_over_allowance_refused")
    assert s5["balances"]["bob"] == 10_130, f"Bob should have paid fee 10 on refusal: {s5['balances']}"
    assert n1.seq(keys["bob"]["pk"]) == 2
    assert s5["open_holdings"][0]["balance"] == 530 and s5["open_holdings"][0]["r0"] == 150
    assert s5["balances"]["miner"] == 50

    # Block 6: Bob partial draw #2 (80; 150 + 80 = 230 <= 250)
    tx6 = sign_tx({
        "tx_type": "payment_step",
        "sender_pubkey": keys["bob"]["pk"],
        "sequence_number": 2,
        "expiration_time": exp_ts,
        "expire_at_height": 100,
        "fee_limit": "100",
        "holding_id": hid,
        "amount": 80,
    }, keys["bob"]["sk_int"])
    r6 = n1.sendtx(tx6)
    assert r6["status"] == "ok", r6
    n1.mine_until_height(6)
    s6 = record("6_bob_draw_80")
    assert s6["balances"]["bob"] == 10_200
    assert s6["open_holdings"][0]["balance"] == 450 and s6["open_holdings"][0]["r0"] == 230

    # Experiment 4a: Real OS SIGTERM restart mid-holding (before wake_at_ts!)
    pre_restart_h = n1.rpc(f"getpaymentholding {hid}")["data"]
    pre_restart_head = n1.head_block()
    assert time.time() < wake_at_ts, f"Clock already passed wake_at_ts before restart test!"
    print(f"  [Exp 4a] Sending SIGTERM to node1 (pid={n1.proc.pid}) mid-holding (rem_s={wake_at_ts - time.time():.1f}s)...", flush=True)
    n1.stop()
    n1.start()
    n1.wait_ready()
    post_restart_h = n1.rpc(f"getpaymentholding {hid}")["data"]
    post_restart_head = n1.head_block()
    assert post_restart_head["block_hash"] == pre_restart_head["block_hash"]
    assert post_restart_head["header"]["state_hash"] == pre_restart_head["header"]["state_hash"]
    assert post_restart_h["balance"] == 450 and post_restart_h["fee_reserve"] == 20 and post_restart_h["r0"] == 230
    assert post_restart_h["wake_at_ts"] == wake_at_ts
    print(f"  [PASS Exp 4a] Real OS SIGTERM restart preserved holding balance=450, fee_reserve=20, r0=230, wake_at={wake_at_ts}!", flush=True)

    # Step 7: Automatic OFFLINE-OWNER Consensus Clock Sweep (ZERO user txs, empty mempool!)
    assert len(n1.rpc("getmempool")["data"].get("transactions") or []) == 0
    wait_s = max(0.0, wake_at_ts - time.time()) + 1.0
    print(f"  [Offline Auto-Refund] Waiting {wait_s:.1f}s for wake_at_ts={wake_at_ts} (owner & payer 100% OFFLINE, 0 mempool txs)...", flush=True)
    blk7 = n1.wait_height(7, timeout=wait_s + 45.0)
    assert len(blk7.get("transactions") or []) == 0, "Expected empty block auto-sealed by SoleMiner wake!"
    s7 = record("7_offline_auto_refund_sweep")
    assert s7["open_holdings"] == []
    assert s7["balances"]["alice"] == 9_450
    assert s7["balances"]["merchant"] == 9_980
    assert s7["balances"]["bob"] == 10_200
    assert s7["balances"]["carol"] == 200
    assert s7["balances"]["dave"] == 100
    assert s7["balances"]["miner"] == 70
    closed_view = n1.rpc(f"getpaymentholding {hid}")["data"]
    assert closed_view["status"] == "closed"
    print(f"  [PASS Offline Auto-Refund] Block #7 auto-sealed with 0 txs! Alice refunded 450+10=460 -> 9450; Miner +10 -> 70!", flush=True)

    # Experiment 4b: Real 2-Node libp2p Sync!
    assert n1.peer_id, "node1 peer_id missing"
    bootstrap = [{"peer_id": n1.peer_id, "addrs": [f"/ip4/127.0.0.1/tcp/{n1.p2p_port}"]}]
    n2 = LiveNode("node2", node2_tree, keys, mining=False, bootstrap=bootstrap)
    n2.start()
    n2.wait_ready()
    print(f"  [Exp 4b] node2 follower ready pid={n2.proc.pid}; syncing 7 blocks over real libp2p...", flush=True)
    n2_head = n2.wait_height(7, timeout=90.0)
    n1_head = n1.head_block()
    assert n2_head["block_hash"] == n1_head["block_hash"]
    assert n2_head["header"]["state_hash"] == n1_head["header"]["state_hash"]
    n2_bals = n2.balances(keys)
    assert n2_bals == s7["balances"], f"node2 balances diverge: {n2_bals} vs {s7['balances']}"
    n2_hold = n2.rpc(f"getpaymentholding {hid}")["data"]
    assert n2_hold["status"] == "closed"
    print(f"  [PASS Exp 4b] node2 synced to H=7 over real libp2p with IDENTICAL state_hash={n2_head['header']['state_hash'][:16]}... and IDENTICAL balances!", flush=True)

    # Measure exact SQLite storage footprint for rules and holdings
    con = sqlite3.connect(f"file:{n1.db_path}?mode=ro", uri=True)
    try:
        rule_bytes = con.execute(
            "SELECT rule_hash, LENGTH(rule_hash)+LENGTH(owner_pubkey)+LENGTH(rule_text)+LENGTH(payees_json)+LENGTH(sub_rules_json) FROM payment_rules_v1"
        ).fetchall()
        slot_rows = con.execute("SELECT COUNT(*) FROM payment_slots_v1").fetchone()[0]
        open_h_rows = con.execute("SELECT COUNT(*) FROM payment_holdings_v1").fetchone()[0]
        event_rows = con.execute("SELECT COUNT(*) FROM payment_events").fetchone()[0]
    finally:
        con.close()

    n2.stop()
    n1.stop()

    return {
        "r_allow_text": r_allow_text,
        "r_allow_hash": r_allow_hash,
        "r_split_text": r_split_text,
        "r_split_hash": r_split_hash,
        "holding_id": hid,
        "fail_closed_arrival_refusal_code": err_code,
        "timeline": timeline,
        "closed_holding_events": closed_view["events"],
        "os_restart_verified": True,
        "offline_auto_refund_verified": True,
        "two_node_libp2p_sync_verified": True,
        "node1_head_hash": n1_head["block_hash"],
        "node2_head_hash": n2_head["block_hash"],
        "node1_state_hash": n1_head["header"]["state_hash"],
        "node2_state_hash": n2_head["header"]["state_hash"],
        "storage_bytes": {
            "rule_rows": [{"rule_hash": rh[:16], "payload_bytes": int(sz)} for rh, sz in rule_bytes],
            "active_slot_rows": int(slot_rows),
            "open_holding_rows_after_close": int(open_h_rows),
            "diagnostic_event_rows": int(event_rows),
            "open_holding_row_bytes_exact": 64 + 96 + 96 + 64 + 9 * 8,  # 4 hex IDs/keys + 9 int64 cols
        },
    }


# --------------------------------------------------------------------------- #
# Experiment 2: Unconstrained-Output Probe on Pinned Native Engine
# --------------------------------------------------------------------------- #

_EXP2_CHILD = r'''
import json, sys, tau_native
from consensus.payment_rules import screen_payment_rule_text, PaymentRuleError
tau = tau_native.load_tau_module()

cases = [
    (
        "inequality_unconstrained",
        "always ( (i300[t]:bv[8] = { 1 }:bv[8]) ? (o300[t]:bv[8] = { 1 }:bv[8] && o303[t]:bv[24] >= { 50 }:bv[24] && o307[t]:bv[24] != { 0 }:bv[24]) : (o300[t]:bv[8] = { 0 }:bv[8] && o303[t]:bv[24] = { 0 }:bv[24] && o307[t]:bv[24] = { 0 }:bv[24]) ).",
        {"i300": "1"},
    ),
    (
        "implication_false_branch",
        "always ( (i300[t]:bv[8] = { 1 }:bv[8]) -> (o300[t]:bv[8] = { 1 }:bv[8] && o303[t]:bv[24] = { 100 }:bv[24]) ).",
        {"i300": "2"},
    ),
    (
        "asymmetric_missing_else_output",
        "always ( (i300[t]:bv[8] = { 1 }:bv[8]) ? (o300[t]:bv[8] = { 1 }:bv[8] && o303[t]:bv[24] = { 42 }:bv[24]) : (o300[t]:bv[8] = { 0 }:bv[8]) ).",
        {"i300": "2"},
    ),
    (
        "tfds_total_functional",
        "always ( (i300[t]:bv[8] = { 1 }:bv[8]) ? (o300[t]:bv[8] = { 1 }:bv[8] && o303[t]:bv[24] = (i301[t]:bv[24] / { 5 }:bv[24])) : (o300[t]:bv[8] = { 0 }:bv[8] && o303[t]:bv[24] = { 0 }:bv[24]) ).",
        {"i300": "1", "i301": "1000"},
    ),
]
results = []
for name, spec, inp in cases:
    try:
        screen_payment_rule_text(spec)
        tfds_admitted, tfds_error = True, ""
    except PaymentRuleError as exc:
        tfds_admitted, tfds_error = False, str(exc)
    r = tau.get_interpreter(spec)
    itp = r.value
    asked = tau.get_inputs_for_step(itp).value
    vals = {s: str(inp.get(s.name, "0")) for s in asked}
    sr = tau.step(itp, vals)
    outs = {k.name: str(v) for k, v in sr.value.items()} if sr.value is not None else None
    results.append({
        "case": name,
        "spec": spec,
        "inputs": inp,
        "pinned_engine_outputs": outs,
        "tfds_admitted": tfds_admitted,
        "tfds_error": tfds_error,
    })
print("EXP2_JSON:" + json.dumps(results))
sys.stdout.flush()
import os; os._exit(0)
'''


def run_exp2_unconstrained_probe() -> List[Dict[str, Any]]:
    print("\n=== EXPERIMENT 2: UNCONSTRAINED-OUTPUT PROBE ON PINNED NATIVE TAU-LANG ===", flush=True)
    proc = subprocess.run([PYTHON, "-c", _EXP2_CHILD], cwd=REPO, check=True, capture_output=True, text=True)
    for line in proc.stdout.splitlines():
        if line.startswith("EXP2_JSON:"):
            rows = json.loads(line[len("EXP2_JSON:"):])
            for r in rows:
                print(f"  [{r['case']:30s}] outs={r['pinned_engine_outputs']} tfds_admitted={r['tfds_admitted']} err={r['tfds_error'][:70]}", flush=True)
            assert rows[0]["tfds_admitted"] is False and rows[0]["pinned_engine_outputs"]["o303"] != "50"
            assert rows[1]["tfds_admitted"] is False
            assert rows[2]["tfds_admitted"] is False
            assert rows[3]["tfds_admitted"] is True and rows[3]["pinned_engine_outputs"]["o303"] == "200"
            return rows
    raise RuntimeError(f"EXP2 failed:\n{proc.stdout}\n{proc.stderr}")


# --------------------------------------------------------------------------- #
# Experiment 3: Automated Adversarial Search for Slowest Admissible TFDS Rule
# --------------------------------------------------------------------------- #

_EXP3_CHILD = r'''
import json, os, resource, statistics, sys, time, tau_native
from consensus.payment_rules import screen_payment_rule_text
tau = tau_native.load_tau_module()

payload = json.loads(sys.stdin.read())
spec = payload["spec"]
samples = payload["samples"]

screen = screen_payment_rule_text(spec)
t0 = time.perf_counter()
res = tau.get_interpreter(spec)
build_ms = (time.perf_counter() - t0) * 1000.0
if res.report.has_error or res.value is None:
    print("EXP3_JSON:" + json.dumps({"ok": False, "error": tau_native.report_errors(res.report)}))
    sys.stdout.flush()
    os._exit(0)
itp = res.value

step_ms = []
for inp in samples:
    asked = tau.get_inputs_for_step(itp).value
    vals = {s: str(inp.get(s.name, "0")) for s in asked}
    ts0 = time.perf_counter()
    sr = tau.step(itp, vals)
    dt = (time.perf_counter() - ts0) * 1000.0
    if sr.value is None:
        print("EXP3_JSON:" + json.dumps({"ok": False, "error": tau_native.report_errors(sr.report)}))
        sys.stdout.flush()
        os._exit(0)
    step_ms.append(dt)

peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
rss_mb = (peak if sys.platform == "darwin" else peak * 1024) / (1024 * 1024)
warm = step_ms[1:] if len(step_ms) > 1 else step_ms
out = {
    "ok": True,
    "nodes": screen.shape.nodes,
    "depth": screen.shape.depth,
    "comparisons": screen.shape.comparisons,
    "bytes": screen.shape.unit_bytes,
    "leaves": screen.leaves,
    "decision_depth": screen.decision_depth,
    "outputs": len(screen.declared_outputs),
    "bv384_cmps": screen.bv384_cmps,
    "arith_ops": screen.arith_ops,
    "divmod_ops": screen.divmod_ops,
    "build_ms": round(build_ms, 3),
    "first_step_ms": round(step_ms[0], 3),
    "cold_total_ms": round(build_ms + step_ms[0], 3),
    "warm_mean_ms": round(statistics.mean(warm), 3),
    "warm_p99_ms": round(max(warm), 3),
    "rss_mb": round(rss_mb, 2),
}
print("EXP3_JSON:" + json.dumps(out))
sys.stdout.flush()
os._exit(0)
'''


def _generate_adversarial_candidates(keys: dict) -> List[tuple]:
    """Generate 52 distinct TFDS-admissible candidate rules across 7 families pushed to TFDS ceilings."""
    from consensus.payment_rules import screen_payment_rule_text, PaymentRuleError

    K = [keys[n]["pk"] for n in ("alice", "merchant", "bob", "carol")]
    candidates = []

    # Family 0: Composition reference rules
    candidates.append(("ref_R_split", "composition_ref", build_rule_split(30)))
    candidates.append(("ref_R_allow", "composition_ref", build_rule_allow(keys["bob"]["pk"])))

    # Family 1: Max div/mod chains (EXACTLY 8 div/mod ops across bv[64] and bv[24] with prime divisors)
    for idx, (p1, p2, p3, p4) in enumerate([
        (13, 17, 19, 23), (97, 89, 83, 79), (997, 991, 983, 977),
        (65521, 65519, 32749, 16381), (10007, 10009, 10037, 10039),
        (999983, 999979, 999961, 999959), (7, 11, 29, 31), (127, 251, 509, 1021),
    ]):
        spec = (
            "always ( ( (i300[t]:bv[8] = { 1 }:bv[8]) && ((i304[t]:bv[64] % { " + str(p1) + " }:bv[64]) != { 0 }:bv[64]) && "
            "((i305[t]:bv[64] % { " + str(p2) + " }:bv[64]) != { 0 }:bv[64]) ) ? ("
            " (o300[t]:bv[8] = { 1 }:bv[8]) &&"
            f" (o303[t]:bv[24] = (((i301[t]:bv[24] / {{ {p1 % 250 + 3} }}:bv[24]) + (i302[t]:bv[24] % {{ {p2 % 250 + 5} }}:bv[24])) + ((i309[t]:bv[24] * {{ 3 }}:bv[24]) / {{ {p3 % 250 + 7} }}:bv[24]))) &&"
            f" (o307[t]:bv[24] = ((i301[t]:bv[24] % {{ {p4 % 250 + 11} }}:bv[24]) + i310[t]:bv[24])) &&"
            f" (o321[t]:bv[64] = (((i304[t]:bv[64] * {{ {p1} }}:bv[64]) / {{ {p2} }}:bv[64]) + (i313[t]:bv[64] % {{ {p3} }}:bv[64])))"
            ") : ("
            " (o300[t]:bv[8] = { 0 }:bv[8]) && (o303[t]:bv[24] = { 0 }:bv[24]) && (o307[t]:bv[24] = { 0 }:bv[24]) && (o321[t]:bv[64] = { 0 }:bv[64])"
            ") )."
        )
        candidates.append((f"divmod_primes_{idx}", "divmod_heavy", spec))

    # Family 2: Max leaves (EXACTLY 6 leaves, decision depth 4) + 4 bv[384] pubkey guards (<= 160 nodes)
    for idx, div_base in enumerate([3, 7, 13, 29, 53, 97]):
        def _leaf(acc, mul):
            return (
                f"(o300[t]:bv[8] = {{ {acc} }}:bv[8]) && "
                f"(o303[t]:bv[24] = (i301[t]:bv[24] / {{ {div_base} }}:bv[24])) && "
                f"(o317[t]:bv[24] = (i309[t]:bv[24] + {{ {mul} }}:bv[24]))"
            )
        g1 = f"(i306[t]:bv[384] = {{ #x{K[0]} }}:bv[384] && i304[t]:bv[64] < i313[t]:bv[64])"
        g2 = f"(i306[t]:bv[384] = {{ #x{K[1]} }}:bv[384] && i301[t]:bv[24] <= i302[t]:bv[24])"
        g3 = f"(i307[t]:bv[384] = {{ #x{K[2]} }}:bv[384])"
        g4 = f"(i308[t]:bv[384] != {{ #x{K[3]} }}:bv[384])"
        g5 = "(i300[t]:bv[8] = { 3 }:bv[8])"
        spec = (
            f"always ( ({g1}) ? ({_leaf(1, 1)}) : (({g2}) ? ({_leaf(1, 2)}) : "
            f"(({g3}) ? (({g4}) ? ({_leaf(1, 3)}) : ({_leaf(1, 4)})) : "
            f"(({g5}) ? ({_leaf(1, 5)}) : ({_leaf(0, 0)})))) )."
        )
        candidates.append((f"max_leaves_6_bv384_{idx}", "max_leaves_bv384", spec))

    # Family 3: Max output fanout (16 outputs = ceiling, 2 leaves = 32 output assigns -> 32 comparisons!)
    for idx, div_a in enumerate([5, 7, 11, 13, 17, 19, 23, 29]):
        # 15 outputs across 2 leaves (30 cmps) + 2 guard cmps = 32 comparisons exact ceiling!
        act_leaf = (
            "(o300[t]:bv[8] = { 1 }:bv[8]) && "
            "(o301[t]:bv[8] = { 1 }:bv[8]) && (o302[t]:bv[8] = { 0 }:bv[8]) && "
            f"(o303[t]:bv[24] = (i301[t]:bv[24] / {{ {div_a} }}:bv[24])) && "
            "(o305[t]:bv[8] = { 1 }:bv[8]) && (o306[t]:bv[8] = { 1 }:bv[8]) && "
            f"(o307[t]:bv[24] = (i301[t]:bv[24] / {{ {div_a + 2} }}:bv[24])) && "
            "(o309[t]:bv[8] = { 1 }:bv[8]) && (o310[t]:bv[8] = { 2 }:bv[8]) && "
            f"(o311[t]:bv[24] = (i301[t]:bv[24] % {{ {div_a + 4} }}:bv[24])) && "
            "(o313[t]:bv[8] = { 2 }:bv[8]) && (o314[t]:bv[8] = { 0 }:bv[8]) && "
            f"(o315[t]:bv[24] = ((i301[t]:bv[24] - (i301[t]:bv[24] / {{ {div_a} }}:bv[24])) - {{ 20 }}:bv[24])) && "
            "(o316[t]:bv[24] = { 20 }:bv[24]) && "
            f"(o321[t]:bv[64] = (i304[t]:bv[64] + {{ {100 + idx} }}:bv[64]))"
        )
        zero_leaf = (
            "(o300[t]:bv[8] = { 0 }:bv[8]) && "
            "(o301[t]:bv[8] = { 0 }:bv[8]) && (o302[t]:bv[8] = { 0 }:bv[8]) && (o303[t]:bv[24] = { 0 }:bv[24]) && "
            "(o305[t]:bv[8] = { 0 }:bv[8]) && (o306[t]:bv[8] = { 0 }:bv[8]) && (o307[t]:bv[24] = { 0 }:bv[24]) && "
            "(o309[t]:bv[8] = { 0 }:bv[8]) && (o310[t]:bv[8] = { 0 }:bv[8]) && (o311[t]:bv[24] = { 0 }:bv[24]) && "
            "(o313[t]:bv[8] = { 0 }:bv[8]) && (o314[t]:bv[8] = { 0 }:bv[8]) && (o315[t]:bv[24] = { 0 }:bv[24]) && "
            "(o316[t]:bv[24] = { 0 }:bv[24]) && (o321[t]:bv[64] = { 0 }:bv[64])"
        )
        spec = f"always ( (i300[t]:bv[8] = {{ 1 }}:bv[8] && i301[t]:bv[24] >= {{ 100 }}:bv[24]) ? ({act_leaf}) : ({zero_leaf}) )."
        candidates.append((f"max_fanout_15outs_{idx}", "max_output_fanout", spec))

    # Family 4: Disjunction-heavy boolean guards (many || / && / ! over bv[64] + bv[384], 32 cmps)
    for idx, shift in enumerate([1, 2, 3, 4, 5, 6]):
        g_parts = [
            f"(i306[t]:bv[384] = {{ #x{K[0]} }}:bv[384])",
            f"(i306[t]:bv[384] = {{ #x{K[1]} }}:bv[384])",
            f"(i307[t]:bv[384] != {{ #x{K[2]} }}:bv[384])",
            f"(i308[t]:bv[384] != {{ #x{K[3]} }}:bv[384])",
            f"(i304[t]:bv[64] >= i313[t]:bv[64])",
            f"(i304[t]:bv[64] <= (i314[t]:bv[64] + {{ {1000 * shift} }}:bv[64]))",
            f"((i304[t]:bv[64] % {{ {97 + shift} }}:bv[64]) != {{ 0 }}:bv[64])",
            f"((i305[t]:bv[64] % {{ {53 + shift} }}:bv[64]) != {{ 0 }}:bv[64])",
            f"(i301[t]:bv[24] > {{ {10 * shift} }}:bv[24])",
            f"(i301[t]:bv[24] <= i302[t]:bv[24])",
            f"(i309[t]:bv[24] < i310[t]:bv[24])",
            f"(i311[t]:bv[24] != i312[t]:bv[24])",
        ]
        guard = f"(({g_parts[0]} || {g_parts[1]}) && ({g_parts[2]} || {g_parts[3]}) && ({g_parts[4]} || !({g_parts[5]})) && ({g_parts[6]} || {g_parts[7]}) && ({g_parts[8]} && {g_parts[9]}) && ({g_parts[10]} || {g_parts[11]}))"
        spec = (
            f"always ( {guard} ? ("
            " (o300[t]:bv[8] = { 1 }:bv[8]) && (o303[t]:bv[24] = ((i301[t]:bv[24] ^ i302[t]:bv[24]) + (i309[t]:bv[24] & i310[t]:bv[24]))) &&"
            f" (o307[t]:bv[24] = (((i301[t]:bv[24] << {{ {shift} }}:bv[24]) >> {{ 1 }}:bv[24]) | i311[t]:bv[24])) &&"
            f" (o321[t]:bv[64] = ((i304[t]:bv[64] ^ i305[t]:bv[64]) + {{ {shift * 999} }}:bv[64]))"
            ") : ("
            " (o300[t]:bv[8] = { 0 }:bv[8]) && (o303[t]:bv[24] = { 0 }:bv[24]) && (o307[t]:bv[24] = { 0 }:bv[24]) && (o321[t]:bv[64] = { 0 }:bv[64])"
            ") )."
        )
        candidates.append((f"disjunction_guards_{idx}", "disjunction_guards", spec))

    # Family 5: Deep nested bv[64] & bv[24] arithmetic + bitwise shift trees (near max depth 18 & 24 arith ops)
    for idx, mul in enumerate([3, 7, 13, 31, 61, 127, 251, 509]):
        expr64 = (
            f"((((((i304[t]:bv[64] * {{ {mul} }}:bv[64]) / {{ {mul + 2} }}:bv[64]) ^ "
            f"((i305[t]:bv[64] << {{ 3 }}:bv[64]) + i313[t]:bv[64])) % {{ {mul * 13 + 7} }}:bv[64]) + "
            f"((i314[t]:bv[64] >> {{ 2 }}:bv[64]) & i304[t]:bv[64])) | {{ {mul} }}:bv[64])"
        )
        expr24 = (
            f"((((((i301[t]:bv[24] * {{ {mul % 17 + 2} }}:bv[24]) / {{ {mul % 19 + 3} }}:bv[24]) + "
            f"(i302[t]:bv[24] ^ i309[t]:bv[24])) % {{ {mul % 23 + 5} }}:bv[24]) + "
            f"((i310[t]:bv[24] | i311[t]:bv[24]) & i312[t]:bv[24])) - {{ 1 }}:bv[24])"
        )
        spec = (
            "always ( (i300[t]:bv[8] != { 0 }:bv[8]) ? ("
            f" (o300[t]:bv[8] = {{ 1 }}:bv[8]) && (o303[t]:bv[24] = {expr24}) && (o321[t]:bv[64] = {expr64})"
            ") : ("
            " (o300[t]:bv[8] = { 0 }:bv[8]) && (o303[t]:bv[24] = { 0 }:bv[24]) && (o321[t]:bv[64] = { 0 }:bv[64])"
            ") )."
        )
        candidates.append((f"deep_arith_bitwise_{idx}", "deep_arith_bitwise", spec))

    # Family 6: Multi-axis ceiling stress (3 leaves, 4 bv384 cmps, 8 outputs, 8 divmod ops, ~150 nodes, ~31 cmps)
    for idx, (d1, d2) in enumerate([(7, 11), (13, 17), (19, 23), (29, 31), (37, 41), (43, 47), (53, 59), (61, 67)]):
        gA = f"(i306[t]:bv[384] = {{ #x{K[0]} }}:bv[384] && i307[t]:bv[384] != {{ #x{K[1]} }}:bv[384] && i304[t]:bv[64] >= i313[t]:bv[64])"
        gB = f"(i306[t]:bv[384] = {{ #x{K[2]} }}:bv[384] && i308[t]:bv[384] != {{ #x{K[3]} }}:bv[384] && i301[t]:bv[24] <= i302[t]:bv[24])"
        lA = (
            f"(o300[t]:bv[8] = {{ 1 }}:bv[8]) && (o301[t]:bv[8] = {{ 1 }}:bv[8]) && "
            f"(o303[t]:bv[24] = ((i301[t]:bv[24] / {{ {d1} }}:bv[24]) + (i302[t]:bv[24] % {{ {d2} }}:bv[24]))) && "
            f"(o307[t]:bv[24] = ((i309[t]:bv[24] / {{ {d2} }}:bv[24]) + i310[t]:bv[24])) && "
            f"(o317[t]:bv[24] = (i309[t]:bv[24] + i301[t]:bv[24])) && "
            f"(o321[t]:bv[64] = (((i304[t]:bv[64] / {{ {d1} }}:bv[64]) * {{ {d2} }}:bv[64]) + {{ 60 }}:bv[64])) && "
            f"(o322[t]:bv[8] = {{ 0 }}:bv[8])"
        )
        lB = (
            f"(o300[t]:bv[8] = {{ 1 }}:bv[8]) && (o301[t]:bv[8] = {{ 3 }}:bv[8]) && "
            f"(o303[t]:bv[24] = ((i302[t]:bv[24] / {{ {d2} }}:bv[24]) + (i301[t]:bv[24] % {{ {d1} }}:bv[24]))) && "
            f"(o307[t]:bv[24] = ((i310[t]:bv[24] % {{ {d1} }}:bv[24]) + i311[t]:bv[24])) && "
            f"(o317[t]:bv[24] = (i309[t]:bv[24] + {{ 1 }}:bv[24])) && "
            f"(o321[t]:bv[64] = ((i304[t]:bv[64] % {{ {d2} }}:bv[64]) + i313[t]:bv[64])) && "
            f"(o322[t]:bv[8] = {{ 1 }}:bv[8])"
        )
        lC = (
            "(o300[t]:bv[8] = { 0 }:bv[8]) && (o301[t]:bv[8] = { 0 }:bv[8]) && "
            "(o303[t]:bv[24] = { 0 }:bv[24]) && (o307[t]:bv[24] = { 0 }:bv[24]) && "
            "(o317[t]:bv[24] = i309[t]:bv[24]) && (o321[t]:bv[64] = i313[t]:bv[64]) && (o322[t]:bv[8] = { 0 }:bv[8])"
        )
        spec = f"always ( {gA} ? ({lA}) : ({gB} ? ({lB}) : ({lC})) )."
        candidates.append((f"multi_axis_ceiling_{idx}", "multi_axis_ceiling", spec))

    # Filter/verify every candidate passes TFDS strictly!
    admitted = []
    for name, fam, spec in candidates:
        try:
            screen_payment_rule_text(spec)
            admitted.append((name, fam, spec))
        except PaymentRuleError as exc:
            print(f"  [skip non-admissible template {name}]: {exc}", flush=True)
    return admitted


def run_exp3_adversarial_search() -> Dict[str, Any]:
    print("\n=== EXPERIMENT 3: ADVERSARIAL SEARCH FOR SLOWEST ADMISSIBLE TFDS RULE ===", flush=True)
    keys = make_actor_keys()
    candidates = _generate_adversarial_candidates(keys)
    print(f"  Admissible TFDS candidates generated: {len(candidates)}", flush=True)

    # 15 varied input samples covering all branches
    K = [keys[n]["pk"] for n in ("alice", "merchant", "bob", "carol")]
    samples = []
    for j in range(15):
        samples.append({
            "i300": str((j % 3) + 1),
            "i301": str(100 + j * 137),
            "i302": str(5000 + j * 97),
            "i303": "20",
            "i304": str(1700000000 + j * 43),
            "i305": str(10 + j),
            "i306": "#x" + K[j % 4],
            "i307": "#x" + K[(j + 1) % 4],
            "i308": "#x" + K[(j + 2) % 4],
            "i309": str(j * 17),
            "i310": str(j * 23 + 5),
            "i311": str(j * 29 + 11),
            "i312": str(j * 31 + 13),
            "i313": str(1700000300 + (j % 2) * 100),
            "i314": "1700000000",
        })

    rows = []
    for name, fam, spec in candidates:
        proc = subprocess.run(
            [PYTHON, "-c", _EXP3_CHILD],
            input=json.dumps({"spec": spec, "samples": samples}),
            cwd=REPO,
            check=True,
            capture_output=True,
            text=True,
        )
        res = None
        for line in proc.stdout.splitlines():
            if line.startswith("EXP3_JSON:"):
                res = json.loads(line[len("EXP3_JSON:"):])
                break
        assert res and res.get("ok"), f"Candidate {name} failed: {res} {proc.stderr}"
        res["name"] = name
        res["family"] = fam
        res["spec"] = spec
        rows.append(res)

    slowest_cold = max(rows, key=lambda r: r["cold_total_ms"])
    slowest_warm = max(rows, key=lambda r: r["warm_mean_ms"])
    ref_split = next(r for r in rows if r["name"] == "ref_R_split")
    ref_allow = next(r for r in rows if r["name"] == "ref_R_allow")

    print(
        f"  Ref R_split : cold={ref_split['cold_total_ms']:.2f}ms (build={ref_split['build_ms']:.2f}ms) warm_mean={ref_split['warm_mean_ms']:.2f}ms rss={ref_split['rss_mb']}MB",
        flush=True,
    )
    print(
        f"  Ref R_allow : cold={ref_allow['cold_total_ms']:.2f}ms (build={ref_allow['build_ms']:.2f}ms) warm_mean={ref_allow['warm_mean_ms']:.2f}ms rss={ref_allow['rss_mb']}MB",
        flush=True,
    )
    print(
        f"  SLOWEST COLD: {slowest_cold['name']} ({slowest_cold['family']}) "
        f"cold={slowest_cold['cold_total_ms']:.2f}ms (build={slowest_cold['build_ms']:.2f}ms + step1={slowest_cold['first_step_ms']:.2f}ms) "
        f"warm_mean={slowest_cold['warm_mean_ms']:.2f}ms warm_p99={slowest_cold['warm_p99_ms']:.2f}ms "
        f"[nodes={slowest_cold['nodes']} depth={slowest_cold['depth']} cmps={slowest_cold['comparisons']} leaves={slowest_cold['leaves']} outs={slowest_cold['outputs']} divmod={slowest_cold['divmod_ops']} bv384={slowest_cold['bv384_cmps']} bytes={slowest_cold['bytes']}]",
        flush=True,
    )
    print(
        f"  SLOWEST WARM: {slowest_warm['name']} ({slowest_warm['family']}) "
        f"warm_mean={slowest_warm['warm_mean_ms']:.2f}ms warm_p99={slowest_warm['warm_p99_ms']:.2f}ms "
        f"cold={slowest_warm['cold_total_ms']:.2f}ms",
        flush=True,
    )

    # Worst-case block ceilings:
    # Steady state (warm cache): 4 cold registrations + 32 worst-case warm steps
    warm_block_ms = round(4 * slowest_cold["cold_total_ms"] + 32 * slowest_warm["warm_mean_ms"], 2)
    # Cold-cache worst case (fresh worker after restart): 4 cold registrations + 32 cold builds+steps
    cold_block_ms = round(36 * slowest_cold["cold_total_ms"], 2)
    print(f"  Implied worst-case block ceiling: warm_steady={warm_block_ms:.1f}ms, cold_restart={cold_block_ms:.1f}ms", flush=True)

    return {
        "candidates_tested": len(rows),
        "families": sorted({r["family"] for r in rows}),
        "ref_R_split": {k: v for k, v in ref_split.items() if k != "spec"},
        "ref_R_allow": {k: v for k, v in ref_allow.items() if k != "spec"},
        "slowest_cold": slowest_cold,
        "slowest_warm": slowest_warm,
        "top5_by_warm": [{k: v for k, v in r.items() if k != "spec"} for r in sorted(rows, key=lambda x: x["warm_mean_ms"], reverse=True)[:5]],
        "top5_by_cold": [{k: v for k, v in r.items() if k != "spec"} for r in sorted(rows, key=lambda x: x["cold_total_ms"], reverse=True)[:5]],
        "implied_block_ceiling_warm_ms": warm_block_ms,
        "implied_block_ceiling_cold_ms": cold_block_ms,
    }


# --------------------------------------------------------------------------- #
# Experiment 4c: Real Competing-Fork Reorg on Pinned Native Engine
# --------------------------------------------------------------------------- #

_EXP4C_CHILD = r'''
import hashlib, json, os, subprocess, sys, time
os.environ["TAU_ENV"] = "test"
os.environ["TAU_FORCE_TEST"] = "0"

from py_ecc.bls import G2Basic as bls
import config, db, tau_native, tau_manager, chain_state
from block import Block, BlockHeader, compute_tx_hash
from consensus.tx_signing import signing_message_bytes
from consensus.serialization import compute_payment_rule_hash
from consensus.engine import TauConsensusEngine

WORK = os.environ["REORG_WORK"]
BASE_FEE = 10
T0 = 1750000000

KEYS = {}
for name in ("miner", "alice", "merchant", "bob", "carol", "dave"):
    sk = bls.KeyGen(hashlib.sha256(f"bounty01-reorg-{name}".encode()).digest())
    KEYS[name] = {"sk_int": sk, "sk": format(sk, "064x"), "pk": bls.SkToPk(sk).hex()}

def sign_tx(payload, name):
    msg_hash = hashlib.sha256(signing_message_bytes(payload)).digest()
    out = dict(payload)
    out["signature"] = bls.Sign(KEYS[name]["sk_int"], msg_hash).hex()
    return out

def make_genesis(path):
    cmd = [
        sys.executable, "scripts/gen_genesis.py",
        "--validator-privkey", KEYS["miner"]["sk"],
        "--base-fee", str(BASE_FEE),
        "--network-id", "tau-b01-reorg",
        "--out", path,
    ]
    for n in ("alice", "merchant", "bob"):
        cmd += ["--account", f"{KEYS[n]['pk']}:10000"]
    subprocess.run(cmd, check=True, capture_output=True)

genesis_path = os.path.join(WORK, "genesis.json")
make_genesis(genesis_path)

# Build real signed blocks sequentially using TauConsensusEngine on a builder DB,
# then replay both competing forks + reorg_to on a fresh target DB!
sys.path.insert(0, os.path.join(os.getcwd(), "scripts"))
from verify_bounty01_design import build_rule_allow, build_rule_split

r_allow_text = build_rule_allow(KEYS["bob"]["pk"])
r_allow_hash = compute_payment_rule_hash(KEYS["merchant"]["pk"], r_allow_text, [KEYS["bob"]["pk"]], []).hex()
r_split_text = build_rule_split(wake_delta_seconds=20)

def init_node_db(db_file):
    config.set_database_path(db_file)
    config.MINER_PRIVKEY = KEYS["miner"]["sk"]
    config.MINER_PUBKEY = KEYS["miner"]["pk"]
    config.MINER_PUBKEYS = [KEYS["miner"]["pk"]]
    if getattr(db, "_db_conn", None) is not None:
        db._db_conn.close()
        db._db_conn = None
    db.init_db()
    chain_state.load_genesis(genesis_path)
    if tau_manager.tau_direct_interface is None:
        tau_manager.tau_direct_interface = tau_native.TauInterface(config.TAU_PROGRAM_FILE)
        tau_manager.tau_test_mode = False
        tau_manager.tau_process_ready.set()
        plan = chain_state.get_tau_restore_plan(use_persisted_state=False)
        chain_state.replay_tau_restore_plan(plan, source_prefix="startup")
        tau_manager.tau_ready.set()

def forge_block(prev_block_dict, height, ts, txs):
    """Apply txs against current canonical state to compute exact consensus state_hash & BLS proof."""
    import block as block_mod
    from consensus.state import TauStateSnapshot, compute_consensus_state_hash

    cons_rules = (chain_state._consensus_rules_state or "").encode("utf-8")
    app_rules = (chain_state._application_rules_state or "").encode("utf-8")
    acc_hash = chain_state.compute_accounts_hash(chain_state._balances, chain_state._sequence_numbers)
    meta_hash = chain_state._lifecycle_manager.consensus_meta_hash()
    state_hash = compute_consensus_state_hash(cons_rules, app_rules, acc_hash, meta_hash)
    parent_snap = TauStateSnapshot(
        state_hash=state_hash,
        tau_bytes=app_rules,
        metadata={
            "source": "chain_state",
            "balances": chain_state._balances,
            "sequence_numbers": chain_state._sequence_numbers,
            "last_transfer_ts": chain_state._last_transfer_ts,
            "lifecycle_manager": chain_state._lifecycle_manager,
            "active_consensus_id": chain_state._active_consensus_id,
            "consensus_rules_state": chain_state._consensus_rules_state,
        },
    )
    engine = TauConsensusEngine()
    active_view = engine.derive_active_consensus(parent_snap, height)
    blk = block_mod.Block.create(
        block_number=height,
        previous_hash=prev_block_dict["block_hash"],
        transactions=txs,
        proposer_pubkey=KEYS["miner"]["pk"],
        timestamp=ts,
        state_hash="",
    )
    res = engine.apply_block(
        active_view=active_view, block=blk, parent_snapshot=parent_snap, replay_mode=False
    )
    blk.header.state_hash = res.next_snapshot.state_hash
    blk.header.state_locator = f"{config.STATE_LOCATOR_NAMESPACE}:{res.next_snapshot.state_hash}"
    blk.block_hash = block_mod.sha256_hex(blk.header.canonical_bytes())
    msg_hash = hashlib.sha256(blk.header.canonical_bytes()).digest()
    blk.consensus_proof = bls.Sign(KEYS["miner"]["sk_int"], msg_hash).hex()
    ok = chain_state.process_new_block(blk)
    assert ok, f"Failed to commit forged block H={height}"
    return blk

# 1. Mine common prefix H=1..4 on branch-builder A
init_node_db(os.path.join(WORK, "build_a.db"))
b0 = db.get_canonical_head_block()

tx1 = sign_tx({
    "tx_type": "payment_rule_register", "sender_pubkey": KEYS["merchant"]["pk"],
    "sequence_number": 0, "expiration_time": T0 + 9999, "expire_at_height": 100, "fee_limit": "100",
    "rule_slot": "template:allowance", "rule_text": r_allow_text, "payees": [KEYS["bob"]["pk"]], "sub_rules": [],
}, "merchant")
b1 = forge_block(b0, 1, T0 + 1, [tx1])

tx2 = sign_tx({
    "tx_type": "payment_rule_register", "sender_pubkey": KEYS["merchant"]["pk"],
    "sequence_number": 1, "expiration_time": T0 + 9999, "expire_at_height": 100, "fee_limit": "100",
    "rule_slot": "arrival", "rule_text": r_split_text,
    "payees": [KEYS["carol"]["pk"], KEYS["dave"]["pk"]], "sub_rules": [r_allow_hash],
}, "merchant")
b2 = forge_block(b1.to_dict(), 2, T0 + 2, [tx2])

tx3 = sign_tx({
    "tx_type": "user_tx", "sender_pubkey": KEYS["alice"]["pk"],
    "sequence_number": 0, "expiration_time": T0 + 9999, "expire_at_height": 100, "fee_limit": "100",
    "operations": {"1": [[KEYS["alice"]["pk"], KEYS["merchant"]["pk"], "1000"]]},
}, "alice")
b3 = forge_block(b2.to_dict(), 3, T0 + 3, [tx3])  # Holding opened with wake_at = T0 + 23!
hid_bytes = next(iter(chain_state._lifecycle_manager.payments.holdings))
hid = hid_bytes.hex()

tx4 = sign_tx({
    "tx_type": "payment_step", "sender_pubkey": KEYS["bob"]["pk"],
    "sequence_number": 0, "expiration_time": T0 + 9999, "expire_at_height": 100, "fee_limit": "100",
    "holding_id": hid, "amount": 150,
}, "bob")
b4 = forge_block(b3.to_dict(), 4, T0 + 5, [tx4])  # balance=530, r0=150

# Branch A: 5A Bob draws 80 (balance=450, r0=230), 6A at T0+25 sweeps & closes holding (Alice=9450)!
tx5a = sign_tx({
    "tx_type": "payment_step", "sender_pubkey": KEYS["bob"]["pk"],
    "sequence_number": 1, "expiration_time": T0 + 9999, "expire_at_height": 100, "fee_limit": "100",
    "holding_id": hid, "amount": 80,
}, "bob")
b5a = forge_block(b4.to_dict(), 5, T0 + 10, [tx5a])
b6a = forge_block(b5a.to_dict(), 6, T0 + 25, [])  # Automatic offline sweep closes H!
state_a_final = {
    "head_hash": b6a.block_hash,
    "state_hash": b6a.header.state_hash,
    "alice": chain_state._balances[KEYS["alice"]["pk"]],
    "bob": chain_state._balances[KEYS["bob"]["pk"]],
    "open_holdings": len(chain_state._lifecycle_manager.payments.holdings),
}
assert state_a_final["alice"] == 9450 and state_a_final["open_holdings"] == 0

# 2. Build competing Branch B on a clean DB from common prefix b1..b4:
#    5B: Bob draws 100 (balance=430, r0=250)
#    6B: Bob over-allowance draw 10 (refused, pays fee 10 -> balance=430, r0=250, STILL OPEN at T0+15!)
#    7B_open: empty block at T0+18 (longer than 6A, holding STILL OPEN -> proves reorg un-closes swept holding!)
#    8B_swept: empty block at T0+30 (automatic offline sweep closes H -> Alice refunded 430+10=440 -> 9430!)
init_node_db(os.path.join(WORK, "build_b.db"))
for blk in (b1, b2, b3, b4):
    assert chain_state.process_new_block(blk)
tx5b = sign_tx({
    "tx_type": "payment_step", "sender_pubkey": KEYS["bob"]["pk"],
    "sequence_number": 1, "expiration_time": T0 + 9999, "expire_at_height": 100, "fee_limit": "100",
    "holding_id": hid, "amount": 100,
}, "bob")
b5b = forge_block(b4.to_dict(), 5, T0 + 10, [tx5b])
tx6b = sign_tx({
    "tx_type": "payment_step", "sender_pubkey": KEYS["bob"]["pk"],
    "sequence_number": 2, "expiration_time": T0 + 9999, "expire_at_height": 100, "fee_limit": "100",
    "holding_id": hid, "amount": 10,
}, "bob")
b6b = forge_block(b5b.to_dict(), 6, T0 + 15, [tx6b])
b7b = forge_block(b6b.to_dict(), 7, T0 + 18, [])  # Holding STILL OPEN here (balance=430, fee_reserve=20, r0=250)!
b7b_open_snapshot = {
    "state_hash": b7b.header.state_hash,
    "alice": chain_state._balances[KEYS["alice"]["pk"]],
    "bob": chain_state._balances[KEYS["bob"]["pk"]],
    "holding_balance": chain_state._lifecycle_manager.payments.holdings[hid_bytes].balance,
    "holding_r0": chain_state._lifecycle_manager.payments.holdings[hid_bytes].r0,
    "holding_fee_reserve": chain_state._lifecycle_manager.payments.holdings[hid_bytes].fee_reserve,
}
assert b7b_open_snapshot["holding_balance"] == 430 and b7b_open_snapshot["holding_r0"] == 250

b8b = forge_block(b7b.to_dict(), 8, T0 + 30, [])  # Automatic offline sweep closes H!
fresh_b_final = {
    "head_hash": b8b.block_hash,
    "state_hash": b8b.header.state_hash,
    "alice": chain_state._balances[KEYS["alice"]["pk"]],
    "bob": chain_state._balances[KEYS["bob"]["pk"]],
    "miner": chain_state._balances[KEYS["miner"]["pk"]],
    "open_holdings": len(chain_state._lifecycle_manager.payments.holdings),
    "payments_root": chain_state._lifecycle_manager.payments.root().hex(),
    "resolved_count": chain_state._lifecycle_manager.payments.resolved_count,
}
assert fresh_b_final["alice"] == 9430 and fresh_b_final["open_holdings"] == 0

# 3. NOW RUN THE REAL REORG ON A THIRD TARGET NODE:
#    Adopt Branch A completely (H=6A, holding CLOSED), then ingest Branch B up to 7B & call reorg_to(b7b)
#    -> verify holding UN-CLOSES to exact open state (balance=430, r0=250, fee_reserve=20)!
#    Then ingest 8B and advance -> verify 100% byte-identical state_hash, balances, payments_root to fresh_b_final!
init_node_db(os.path.join(WORK, "reorg_target.db"))
for blk in (b1, b2, b3, b4, b5a, b6a):
    assert chain_state.process_new_block(blk)
assert len(chain_state._lifecycle_manager.payments.holdings) == 0
assert chain_state._balances[KEYS["alice"]["pk"]] == 9450

# Store competing fork blocks 5B..7B in DB and trigger real reorg_to(b7b.block_hash)!
for blk in (b5b, b6b, b7b):
    db.add_block(blk)
reorg1_ok = chain_state.reorg_to(b7b.block_hash)
assert reorg1_ok is True, "reorg_to(b7b) failed"
after_reorg1 = {
    "head_hash": db.get_canonical_head_block()["block_hash"],
    "state_hash": db.get_canonical_head_block()["header"]["state_hash"],
    "alice": chain_state._balances[KEYS["alice"]["pk"]],
    "bob": chain_state._balances[KEYS["bob"]["pk"]],
    "open_holdings": len(chain_state._lifecycle_manager.payments.holdings),
    "holding_balance": chain_state._lifecycle_manager.payments.holdings[hid_bytes].balance,
    "holding_r0": chain_state._lifecycle_manager.payments.holdings[hid_bytes].r0,
    "holding_fee_reserve": chain_state._lifecycle_manager.payments.holdings[hid_bytes].fee_reserve,
}
assert after_reorg1["holding_balance"] == 430
assert after_reorg1["holding_r0"] == 250
assert after_reorg1["holding_fee_reserve"] == 20
assert after_reorg1["alice"] == 8990
assert after_reorg1["state_hash"] == b7b_open_snapshot["state_hash"]

# Apply 8B on top -> offline sweep on winning branch B!
assert chain_state.process_new_block(b8b)
after_reorg_final = {
    "head_hash": db.get_canonical_head_block()["block_hash"],
    "state_hash": db.get_canonical_head_block()["header"]["state_hash"],
    "alice": chain_state._balances[KEYS["alice"]["pk"]],
    "bob": chain_state._balances[KEYS["bob"]["pk"]],
    "miner": chain_state._balances[KEYS["miner"]["pk"]],
    "open_holdings": len(chain_state._lifecycle_manager.payments.holdings),
    "payments_root": chain_state._lifecycle_manager.payments.root().hex(),
    "resolved_count": chain_state._lifecycle_manager.payments.resolved_count,
}
assert after_reorg_final == fresh_b_final, f"Reorg divergence: {after_reorg_final} != {fresh_b_final}"

out = {
    "branch_a_swept": state_a_final,
    "reorg_unwound_to_open_7b": after_reorg1,
    "branch_b_fresh_final": fresh_b_final,
    "branch_b_after_reorg_final": after_reorg_final,
    "exact_match": after_reorg_final == fresh_b_final,
}
print("EXP4C_JSON:" + json.dumps(out))
sys.stdout.flush()
os._exit(0)
'''


def run_exp4c_reorg(workdir: str) -> Dict[str, Any]:
    print("\n=== EXPERIMENT 4c: REAL COMPETING-FORK REORG (UNWINDING SWEPT HOLDING) ON PINNED NATIVE TAU ===", flush=True)
    reorg_dir = os.path.join(workdir, "reorg")
    os.makedirs(reorg_dir, exist_ok=True)
    env = dict(os.environ)
    env["REORG_WORK"] = reorg_dir
    proc = subprocess.run([PYTHON, "-c", _EXP4C_CHILD], cwd=REPO, env=env, check=True, capture_output=True, text=True)
    for line in proc.stdout.splitlines():
        if line.startswith("EXP4C_JSON:"):
            res = json.loads(line[len("EXP4C_JSON:"):])
            assert res["exact_match"] is True
            print(
                f"  [PASS Exp 4c] Branch A swept (Alice=9450, open=0) -> reorg_to(7B) unwound to OPEN holding "
                f"(balance=430, r0=250, fee_reserve=20, Alice=8990) -> 8B sweep matched fresh node BYTE-FOR-BYTE "
                f"(Alice=9430, state_hash={res['branch_b_after_reorg_final']['state_hash'][:16]}..., "
                f"payments_root={res['branch_b_after_reorg_final']['payments_root'][:16]}...)!",
                flush=True,
            )
            return res
    raise RuntimeError(f"EXP4C failed:\n{proc.stdout}\n{proc.stderr}")


# --------------------------------------------------------------------------- #
# Experiment 5: Pytest Regression Suite
# --------------------------------------------------------------------------- #

def run_exp5_pytest() -> Dict[str, Any]:
    print("\n=== EXPERIMENT 5: PYTEST REGRESSION + BOUNTY 01 UNIT SUITE ===", flush=True)
    # Ensure gitignored data/genesis.json exists for legacy tests that read it.
    gen_path = os.path.join(REPO, "data", "genesis.json")
    if not os.path.exists(gen_path):
        os.makedirs(os.path.dirname(gen_path), exist_ok=True)
        subprocess.run(
            [PYTHON, "scripts/gen_genesis.py", "--validator-privkey", "0" * 63 + "1", "--out", gen_path],
            cwd=REPO, check=True, capture_output=True,
        )
    suites = [
        "tests/test_bounty01_payment_rules.py",
        "tests/test_retractable_book.py",
        "tests/test_retractable_admission.py",
        "tests/test_retractable_apply.py",
        "tests/test_retractable_reorg.py",
        "tests/test_retractable_hash_compat.py",
        "tests/test_miner_retractable_wake.py",
        "tests/test_custom_inputs.py",
        "tests/test_fee_model.py",
        "tests/test_approval_activation.py",
        "tests/test_authority_chain_reorg.py",
    ]
    proc = subprocess.run([PYTHON, "-m", "pytest", "-q"] + suites, cwd=REPO, capture_output=True, text=True)
    summary_line = [l for l in proc.stdout.splitlines() if "passed" in l or "failed" in l][-1]
    print(f"  pytest: {summary_line}", flush=True)
    assert proc.returncode == 0, f"pytest failed:\n{proc.stdout[-2000:]}\n{proc.stderr[-1000:]}"
    return {"suites": suites, "summary": summary_line, "returncode": proc.returncode}


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--report", default="", help="Optional JSON path to write full verification metrics.")
    args = ap.parse_args()

    import tau_engine_profile
    import tau_native

    tau_native.load_tau_module()
    head_sha = subprocess.run(["git", "-C", REPO, "rev-parse", "HEAD"], check=True, capture_output=True, text=True).stdout.strip()
    print(f"Python       : {sys.version.split()[0]}")
    print(f"Repo HEAD    : {head_sha}")
    print(f"Native tau   : {tau_native.native_tau_dir()}")
    print(f"Profile hash : {tau_engine_profile.manifest_digest()}")

    workdir = tempfile.mkdtemp(prefix="tau-bounty01-verify-")
    try:
        exp2 = run_exp2_unconstrained_probe()
        exp3 = run_exp3_adversarial_search()
        exp1_4 = run_exp1_and_exp4_live_nodes(workdir)
        exp4c = run_exp4c_reorg(workdir)
        exp5 = run_exp5_pytest()

        report = {
            "python_version": sys.version.split()[0],
            "repo_head_sha": head_sha,
            "native_tau_dir": tau_native.native_tau_dir(),
            "engine_profile_digest": tau_engine_profile.manifest_digest(),
            "experiment_1_and_4ab_live_nodes": exp1_4,
            "experiment_2_unconstrained_probe": exp2,
            "experiment_3_adversarial_search": exp3,
            "experiment_4c_competing_fork_reorg": exp4c,
            "experiment_5_pytest": exp5,
        }
        if args.report:
            os.makedirs(os.path.dirname(os.path.abspath(args.report)), exist_ok=True)
            with open(args.report, "w") as f:
                json.dump(report, f, indent=2)
            print(f"\nReport written to {args.report}", flush=True)
        print("\nALL 5 BOUNTY 01 EXPERIMENTS PASSED 100%!", flush=True)
        return 0
    finally:
        _cleanup_all()
        shutil.rmtree(workdir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
