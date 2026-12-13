"""Read-only RPC: inspect registered programmable payment rule(s) for an account."""
from __future__ import annotations

import re

import api_response
from consensus.facade import TipAdmissionView

_CMD = "getpaymentrule"
_PUBKEY_RE = re.compile(r"^[0-9a-fA-F]{96}$")


def execute(raw_command: str, container=None) -> str:
    parts = raw_command.strip().split()
    if len(parts) < 2 or len(parts) > 3:
        return api_response.error_response(
            _CMD, f"Usage: {_CMD} <owner_pubkey> [slot]", "INVALID_PARAMS"
        )
    owner = parts[1].lower()
    if not _PUBKEY_RE.match(owner):
        return api_response.error_response(
            _CMD, "owner_pubkey must be 96 hex characters.", "INVALID_PARAMS"
        )
    view = TipAdmissionView()
    if len(parts) == 3:
        slot = parts[2]
        row = view.get_payment_slot(owner, slot)
        if row is None:
            return api_response.error_response(
                _CMD, f"No payment rule registered in slot '{slot}'.", "PAYMENT_RULE_UNKNOWN"
            )
        return api_response.success_response(_CMD, row)
    slots = view.get_payment_slots_for_owner(owner)
    return api_response.success_response(_CMD, {"owner_pubkey": owner, "slots": slots})
