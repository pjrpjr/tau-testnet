"""Read-only RPC: committed per-payee programmable payment receipts with completeness anchor & Merkle proofs."""
from __future__ import annotations

import re

import api_response
from consensus.facade import TipAdmissionView

_CMD = "getpaymentreceipts"
_PUBKEY_RE = re.compile(r"^[0-9a-fA-F]{96}$")


def execute(raw_command: str, container=None) -> str:
    parts = raw_command.strip().split()
    if len(parts) < 2 or len(parts) > 4:
        return api_response.error_response(
            _CMD, f"Usage: {_CMD} <payee_pubkey> [since_seq] [limit]", "INVALID_PARAMS"
        )
    pk = parts[1].lower()
    if not _PUBKEY_RE.match(pk):
        return api_response.error_response(
            _CMD, "payee_pubkey must be 96 hex characters.", "INVALID_PARAMS"
        )
    since_seq = 0
    limit = 256
    if len(parts) >= 3:
        try:
            since_seq = int(parts[2])
            if since_seq < 0:
                raise ValueError
        except ValueError:
            return api_response.error_response(
                _CMD, "since_seq must be a non-negative integer.", "INVALID_PARAMS"
            )
    if len(parts) == 4:
        try:
            limit = int(parts[3])
            if limit <= 0 or limit > 1000:
                raise ValueError
        except ValueError:
            return api_response.error_response(
                _CMD, "limit must be an integer in 1..1000.", "INVALID_PARAMS"
            )
    view = TipAdmissionView()
    result = view.get_payment_receipts_for(pk, since_seq=since_seq, limit=limit)
    return api_response.success_response(_CMD, result)
