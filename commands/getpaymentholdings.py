"""Read-only RPC: list open programmable payment holdings for an account."""
from __future__ import annotations

import re

import api_response
from consensus.facade import TipAdmissionView

_CMD = "getpaymentholdings"
_PUBKEY_RE = re.compile(r"^[0-9a-fA-F]{96}$")


def execute(raw_command: str, container=None) -> str:
    parts = raw_command.strip().split()
    if len(parts) != 2:
        return api_response.error_response(
            _CMD, f"Usage: {_CMD} <pubkey>", "INVALID_PARAMS"
        )
    pk = parts[1].lower()
    if not _PUBKEY_RE.match(pk):
        return api_response.error_response(
            _CMD, "pubkey must be 96 hex characters.", "INVALID_PARAMS"
        )
    view = TipAdmissionView()
    rows = view.get_payment_holdings_for(pk)
    return api_response.success_response(
        _CMD,
        {
            "pubkey": pk,
            "open_count": len(rows),
            "holdings": rows,
        },
    )
