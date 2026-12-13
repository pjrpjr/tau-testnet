"""Transaction status lookup by hash (issue #11).

Resolution order:
  1. mempool  -> "queued"  (both 'pending' and 'reserved'), or "expired" if the
                 row is past its expiration_time but not yet pruned. A row that
                 the canonical chain holds is skipped.
  2. tx_index -> "confirmed" for the first location on the canonical chain
                 (with block_hash/number and confirmation depth). Fork-only
                 locations fall through (a reorged-out tx is re-queued into the
                 mempool, so step 1 usually catches it).
  3. mempool_dropped -> "expired" / "evicted" / "rejected". A "rejected" row
                 may carry the apply receipt's `reason` code and a `detail`
                 log trail. Only the node that built the block records these;
                 other nodes see the tx stay queued until it expires.
  4. "unknown".

"unknown" is a valid answer, not an error; the envelope stays ok. Only a
malformed hash / usage yields INVALID_PARAMS.
"""
import json
import logging
import time
from datetime import datetime, timezone

import api_response

logger = logging.getLogger(__name__)


def _iso_from_ms(ms) -> str:
    try:
        return datetime.fromtimestamp(int(ms) / 1000.0, tz=timezone.utc).isoformat()
    except Exception:
        return ""


def _iso_from_seconds(secs) -> str:
    try:
        return datetime.fromtimestamp(int(secs), tz=timezone.utc).isoformat()
    except Exception:
        return ""


def _retractable_fields(db, tx_hash: str, block_hash: str) -> dict:
    """`retractable` for a confirmed park, `retracts` for a confirmed retract."""
    try:
        block = db.get_block_by_hash(block_hash) or {}
        txs = block.get("transactions") or []
        ids = block.get("tx_ids") or []
        if tx_hash not in ids or len(ids) != len(txs):
            return {}
        tx = txs[ids.index(tx_hash)]
        tx_type = tx.get("tx_type") if isinstance(tx, dict) else None
        if tx_type == "retract_transfer":
            return {"retracts": tx.get("retractable_id")}
        if tx_type != "retractable_transfer":
            return {}
        from commands.getretractable import resolution
        from consensus.facade import TipAdmissionView
        from consensus.retractable import parse_retractable_transfer

        rid = parse_retractable_transfer(tx).retractable_id
        if TipAdmissionView().get_retractable(rid) is not None:
            status = "open"
        else:
            resolved = resolution(rid.hex())
            status = resolved[0] if resolved else "not_recorded"
        return {"retractable": {"id": rid.hex(), "status": status}}
    except Exception:
        logger.exception("Failed to resolve retractable detail for %s", tx_hash)
        return {}


def _rule_outcome_fields(
    tx_hash: str,
    block_hash: str,
    *,
    block_number: int | None = None,
    head_number: int | None = None,
) -> dict:
    """Canonical block-apply outcome recorded by the sidecar rule view store.

    Includes `apply_outcome = "rejected_at_apply"` for rule txs rejected during
    `engine.apply_block` (whether built locally or by another block proposer).
    Fail-closed on sidecar lag (Revision v3): when the tx sits in a missing
    height range after a sidecar write fault, explicitly returns
    `complete: False`, `outcomes_status: "sidecar_catching_up"`, and
    `apply_outcome: "sidecar_catching_up"` instead of silently omitting it!
    """
    try:
        import tau_rule_view
        store = tau_rule_view.service().store
        rec = store.get_tx_outcome(tx_hash, block_hash)
        if rec is None:
            if block_number is not None and head_number is not None:
                sync = store.get_sync_status(canonical_head_height=int(head_number))
                mrange = sync.get("missing_height_range")
                if sync.get("lagging") and mrange is not None and mrange[0] <= int(block_number) <= mrange[1]:
                    return {
                        "complete": False,
                        "outcomes_status": "sidecar_catching_up",
                        "apply_outcome": "sidecar_catching_up",
                        "sidecar_synced_height": sync.get("synced_height"),
                        "canonical_head_height": int(head_number),
                        "missing_height_range": mrange,
                    }
            return {}
        out = {
            "complete": True,
            "outcomes_status": "complete",
            "apply_outcome": rec.get("apply_outcome"),
            "rule_outcome": rec.get("rule_outcome"),
            "receipt_logs": rec.get("receipt_logs") or [],
        }
        if rec.get("proposer_pubkey") is not None:
            out["proposer_pubkey"] = rec.get("proposer_pubkey")
        if rec.get("foreign_builder") is not None:
            out["foreign_builder"] = bool(rec.get("foreign_builder"))
        if rec.get("provenance_leaf_digest"):
            out["provenance_leaf_digest"] = rec.get("provenance_leaf_digest")
        if rec.get("reject_reason"):
            out["reject_reason"] = rec["reject_reason"]
        if rec.get("apply_outcome") == "rejected_at_apply":
            out["rule_status_at_tip"] = {
                "status": "rejected_at_apply",
                "reason": rec.get("reject_reason"),
                "scope": "canonical_block",
            }
        return out
    except Exception:
        logger.debug("Rule outcome lookup unavailable for %s", tx_hash, exc_info=True)
        return {}


def execute(raw_command: str, container):
    parts = raw_command.split()
    if len(parts) != 2:
        return api_response.error_response(
            "gettxstatus", "Usage: gettxstatus <tx_hash>", "INVALID_PARAMS"
        )
    tx_hash = parts[1].lower()
    if len(tx_hash) != 64 or any(c not in "0123456789abcdef" for c in tx_hash):
        return api_response.error_response(
            "gettxstatus", "tx_hash must be 64 hex characters.", "INVALID_PARAMS"
        )

    db = container.db
    try:
        # 1. In the mempool?
        entry = db.get_mempool_entry(tx_hash)
        loc = db.get_canonical_tx_location(tx_hash)
        if entry is not None and loc is None:
            payload = {}
            try:
                payload = json.loads(entry.get("payload") or "{}")
            except Exception:
                payload = {}
            exp = payload.get("expiration_time")
            now_s = int(time.time())
            data = {
                "tx_hash": tx_hash,
                "sender": payload.get("sender_pubkey"),
                "sequence_number": payload.get("sequence_number"),
                "received_at": _iso_from_ms(entry.get("received_at", 0)),
                "fee_limit": entry.get("fee_limit", 0),
                "estimated_fee": entry.get("estimated_fee", 0),
            }
            if isinstance(exp, int) and exp < now_s:
                data["status"] = "expired"
                data["expires_at"] = _iso_from_seconds(exp)
            else:
                data["status"] = "queued"
                data["expires_at"] = _iso_from_seconds(exp)
            return api_response.success_response("gettxstatus", data)

        # 2. Confirmed on the canonical chain?
        if loc is not None:
            confirmations = loc["head_number"] - loc["block_number"] + 1
            data = {
                "tx_hash": tx_hash,
                "status": "confirmed",
                "block_hash": loc["block_hash"],
                "block_number": loc["block_number"],
                "confirmations": max(1, confirmations),
            }
            data.update(_retractable_fields(db, tx_hash, loc["block_hash"]))
            data.update(
                _rule_outcome_fields(
                    tx_hash,
                    loc["block_hash"],
                    block_number=loc["block_number"],
                    head_number=loc["head_number"],
                )
            )
            return api_response.success_response("gettxstatus", data)

        # 3. Dropped without being mined?
        dropped = db.get_dropped_tx(tx_hash)
        if dropped is not None:
            data = {
                "tx_hash": tx_hash,
                "status": dropped["reason"],  # expired | evicted | rejected
                "scope": "node_local_admission",
                "dropped_at": _iso_from_ms(dropped.get("dropped_at", 0)),
            }
            # Apply-time rejection cause, when the node that mined the block
            # recorded one (e.g. rule_not_applied, width_mismatch).
            if dropped.get("reject_code"):
                data["reason"] = dropped["reject_code"]
                code_norm = str(dropped["reject_code"]).strip().lower()
                if code_norm in ("rule_budget", "shared_rule_budget"):
                    data["rule_status"] = "dropped_budget_cap"
                elif dropped["reason"] == "rejected":
                    data["rule_status"] = "rejected_at_admission"
            if dropped.get("reject_detail"):
                data["detail"] = dropped["reject_detail"]
            return api_response.success_response("gettxstatus", data)

        # 4. Never seen.
        return api_response.success_response("gettxstatus", {
            "tx_hash": tx_hash,
            "status": "unknown",
        })
    except Exception as exc:
        logger.exception("Failed to resolve status for %s", tx_hash)
        return api_response.error_response(
            "gettxstatus", f"Failed to resolve tx status: {exc}", "INTERNAL_ERROR"
        )
