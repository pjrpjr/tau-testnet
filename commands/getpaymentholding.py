"""Read-only RPC: inspect one payment holding (open state or canonical close events)."""
from __future__ import annotations

import re

import api_response
import db
from consensus.facade import TipAdmissionView

_CMD = "getpaymentholding"
_ID_RE = re.compile(r"^[0-9a-fA-F]{64}$")


def execute(raw_command: str, container=None) -> str:
    parts = raw_command.strip().split()
    if len(parts) != 2:
        return api_response.error_response(
            _CMD, f"Usage: {_CMD} <holding_id>", "INVALID_PARAMS"
        )
    hid = parts[1].lower()
    if not _ID_RE.match(hid):
        return api_response.error_response(
            _CMD, "holding_id must be 64 hex characters.", "INVALID_PARAMS"
        )
    view = TipAdmissionView()
    row = view.get_payment_holding(hid)
    events = db.get_canonical_payment_events(hid)
    if row is not None:
        return api_response.success_response(_CMD, {**row, "events": events})
    if events:
        return api_response.success_response(
            _CMD, {"holding_id": hid, "status": "closed", "events": events}
        )
    return api_response.error_response(
        _CMD, f"Unknown payment holding: {hid}", "PAYMENT_HOLDING_UNKNOWN"
    )
