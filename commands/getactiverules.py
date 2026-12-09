"""Active Rules View RPC command (Bounty 02 Revision v2).

Positional syntax matching `getruleoffers` and `getblocks`:

    getactiverules [account|all] [tip|<height>|<64-hex-block-hash>] [nospec|spec] [limit] [offset]

Defaults:
    account = all
    block   = tip
    spec    = nospec
    limit   = 50      (1..200)
    offset  = 0       (>= 0)

Error codes:
    INVALID_PARAMS       -- malformed positional arguments (or key=value syntax)
    BLOCK_NOT_FOUND      -- unknown block hash or height above canonical tip
    BLOCK_NOT_CANONICAL  -- block hash exists in storage but is off the canonical chain
    INTERNAL_ERROR       -- unexpected local failure
"""
from __future__ import annotations

import logging

import api_response
import tau_rule_view
from consensus.rule_offers import RuleOfferShapeError, normalize_acceptor_pubkey

logger = logging.getLogger(__name__)

_CMD = "getactiverules"
_USAGE = (
    "Usage: getactiverules [account|all] [tip|<height>|<64-hex-block-hash>] "
    "[nospec|spec] [limit] [offset]"
)
_MAX_LIMIT = 200
_DEFAULT_LIMIT = 50


def execute(raw_command: str, container):
    parts = raw_command.split()
    if len(parts) > 6:
        return api_response.error_response(_CMD, _USAGE, "INVALID_PARAMS")

    # Reject key=value arguments explicitly to stay consistent with positional CLI/RPC conventions.
    for tok in parts[1:]:
        if "=" in tok:
            return api_response.error_response(
                _CMD,
                f"Positional arguments required (got {tok!r}). {_USAGE}",
                "INVALID_PARAMS",
            )

    # 1. account (optional; default "all")
    account = None
    if len(parts) >= 2:
        raw_acc = parts[1].strip()
        if raw_acc.lower() != "all":
            try:
                account = normalize_acceptor_pubkey(raw_acc)
            except RuleOfferShapeError as exc:
                return api_response.error_response(
                    _CMD, f"Invalid account: {exc}. {_USAGE}", "INVALID_PARAMS"
                )

    # 2. block selector (optional; default "tip")
    block_selector = "tip"
    if len(parts) >= 3:
        raw_blk = parts[2].strip().lower()
        if raw_blk in ("tip", "head", "latest"):
            block_selector = "tip"
        elif len(raw_blk) == 64 and all(c in "0123456789abcdef" for c in raw_blk):
            block_selector = raw_blk
        else:
            try:
                h = int(raw_blk)
                if h < 0:
                    raise ValueError("negative height")
                block_selector = str(h)
            except ValueError:
                return api_response.error_response(
                    _CMD,
                    f"Invalid block selector {parts[2]!r} (expected tip, height, or 64-hex hash). {_USAGE}",
                    "INVALID_PARAMS",
                )

    # 3. spec mode (optional; default "nospec")
    include_spec = False
    if len(parts) >= 4:
        mode = parts[3].strip().lower()
        if mode == "spec":
            include_spec = True
        elif mode == "nospec":
            include_spec = False
        else:
            return api_response.error_response(
                _CMD,
                f"Spec flag must be 'spec' or 'nospec' (got {parts[3]!r}). {_USAGE}",
                "INVALID_PARAMS",
            )

    # 4. limit (optional; default 50, range 1..200)
    limit = _DEFAULT_LIMIT
    if len(parts) >= 5:
        try:
            limit = int(parts[4])
        except ValueError:
            return api_response.error_response(
                _CMD, f"limit must be an integer (1..{_MAX_LIMIT}). {_USAGE}", "INVALID_PARAMS"
            )
        if limit < 1 or limit > _MAX_LIMIT:
            return api_response.error_response(
                _CMD, f"limit must be between 1 and {_MAX_LIMIT}. {_USAGE}", "INVALID_PARAMS"
            )

    # 5. offset (optional; default 0, >= 0)
    offset = 0
    if len(parts) >= 6:
        try:
            offset = int(parts[5])
        except ValueError:
            return api_response.error_response(
                _CMD, f"offset must be a non-negative integer. {_USAGE}", "INVALID_PARAMS"
            )
        if offset < 0:
            return api_response.error_response(
                _CMD, f"offset must be >= 0. {_USAGE}", "INVALID_PARAMS"
            )

    svc = getattr(container, "rule_view", None) or tau_rule_view.service()
    try:
        data = svc.get_active_rules(
            db_mod=container.db,
            chain_state_mod=container.chain_state,
            account=account,
            block_selector=block_selector,
            include_spec=include_spec,
            limit=limit,
            offset=offset,
            deadline_s=tau_rule_view.DEFAULT_ANSWER_DEADLINE_S,
        )
    except tau_rule_view.BlockNotFoundError as exc:
        return api_response.error_response(_CMD, str(exc), "BLOCK_NOT_FOUND")
    except tau_rule_view.BlockNotCanonicalError as exc:
        return api_response.error_response(_CMD, str(exc), "BLOCK_NOT_CANONICAL")
    except ValueError as exc:
        return api_response.error_response(_CMD, str(exc), "INVALID_PARAMS")
    except Exception as exc:
        logger.exception("getactiverules failed")
        return api_response.error_response(
            _CMD, f"Failed to build active rules view: {exc}", "INTERNAL_ERROR"
        )

    return api_response.success_response(_CMD, data)
