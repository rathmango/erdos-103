#!/usr/bin/env python3
"""
Phase 0 / Benchmark 0 Colab Hardware, Exact Grid B Geometry, Shard/Checkpoint &
Layer-0->Layer-1 Witness Handoff Probe for Project 103 (`research/103-gpu`).

Schema: project103.gpu_certified.benchmark0.v11 (remediates L3 Audit 017 B5 committed-budget write-lag carry-forward via kernel st_mtime)

Design invariants:
  - Python >= 3.10 recommended (stdlib fallback included for Python 3.9 compatibility).
  - Runs on CPU-only local hosts (0 Colab CUs, pure stdlib supported) and on
    Google Colab CUDA GPUs. In Colab mode (`--require-gpu`), fails closed (exit 1)
    if a working GPU benchmark backend (Torch CUDA) is unavailable.
  - ZERO GPU proof trust (Layer 0 -> Layer 1): every geometric count, algebraic
    identity, and primal upper bound is verified strictly in exact Python `int`
    / `Fraction` arithmetic using non-removable runtime checks (safe under `-O`).
  - Independently replayable primal witnesses (`primal_witnesses.json`) export
    exact integer coordinates `[[X_i, Y_i], ...]` verifiable via `--verify-witnesses`.
  - Preemption-safe persistence: deterministic shard partitioning `[start, end)`,
    resumable atomic JSON checkpoints (`tmp -> fsync -> os.replace`) bound to
    immutable input hashes, structural validation on load, and optional prefix
    replay verification. Never unlinks existing checkpoints unless `--fresh`.
  - ZERO synthetic fill (`assay I6.a`/`I6.c`): unavailable hardware or CU fields
    remain explicitly `null`, JSON rejects NaN/Infinity (`allow_nan=False`), and
    every `null` metric is enumerated in `unknown_fields` / `n_unknown`.
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
from fractions import Fraction
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import random
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from typing import Any

SCHEMA_VERSION = "project103.gpu_certified.benchmark0.v11"
CHECKPOINT_SCHEMA_VERSION = "project103.gpu_certified.checkpoint.v11"
WITNESS_SCHEMA_VERSION = "project103.gpu_certified.primal_witness.v11"
BUDGET_LEDGER_SCHEMA = "project103.gpu_certified.budget_ledger.v3"
INFLIGHT_LEASE_SCHEMA = "project103.gpu_certified.budget_inflight.v2"
INFLIGHT_LEASE_FILENAME = ".budget_inflight.json"
COMMITTED_BUDGET_SCHEMA = "project103.gpu_certified.budget_committed.v1"
COMMITTED_BUDGET_FILENAME = ".budget_committed.json"

U = 1 << 25  # 33,554,432 (Huang / Grid B integer scale)
U2 = U * U

EXPECTED_N11_CERT_GZ_SHA256 = (
    "7daa2eceb2ad0408860f218006682eb78da3a793f29a23f4c8918017a72e335b"
)
EXPECTED_N11_L11 = 136932555224861
EXPECTED_N12_L12 = 133020603725856

HEX_CHARS = frozenset("0123456789abcdef")

# Exact verified Grid B (4x8, ymax = 7/8 U, 28 valid cells, 54 incompat pairs)
# reference numbers across n = 9..12 (ledger C051, independently verified in Audit 009).
EXPECTED_GRID_B_STATS = {
    9: {
        "k_free": 7,
        "total_cliques": 159952,
        "v4_canon_roots": 39988,
        "legacy_canon_roots": 39988,
        "legacy_even_k_dupes": 0,
        "orbit_sizes": {"1": 0, "2": 0, "4": 39988},
    },
    10: {
        "k_free": 8,
        "total_cliques": 246246,
        "v4_canon_roots": 61726,
        "legacy_canon_roots": 72658,
        "legacy_even_k_dupes": 10932,
        "orbit_sizes": {"1": 6, "2": 320, "4": 61400},
    },
    11: {
        "k_free": 9,
        "total_cliques": 303160,
        "v4_canon_roots": 75790,
        "legacy_canon_roots": 75790,
        "legacy_even_k_dupes": 0,
        "orbit_sizes": {"1": 0, "2": 0, "4": 75790},
    },
    12: {
        "k_free": 10,
        "total_cliques": 299728,
        "v4_canon_roots": 75114,
        "legacy_canon_roots": 85888,
        "legacy_even_k_dupes": 10774,
        "orbit_sizes": {"1": 0, "2": 364, "4": 74750},
    },
}


# ---------------------------------------------------------------------------
# Non-Removable Runtime Checks, Budget Guard & Utility Helpers
# ---------------------------------------------------------------------------

class VerificationError(RuntimeError):
    """Raised when an exact mathematical, checkpoint, or manifest invariant fails."""


class BudgetExceededError(RuntimeError):
    """Raised when hard wall-clock or Compute-Unit caps are exceeded."""


def _require(cond: bool, msg: str) -> None:
    """Non-removable runtime check (never stripped by `python3 -O`)."""
    if not cond:
        raise VerificationError(msg)


def _is_strict_int(val: Any) -> bool:
    return type(val) is int


def _is_hex64(val: Any) -> bool:
    return isinstance(val, str) and len(val) == 64 and all(c in HEX_CHARS for c in val)


def _bit_count(x: int) -> int:
    if hasattr(x, "bit_count"):
        return x.bit_count()
    return bin(x).count("1")


def utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def canonical_json_bytes(obj: Any) -> bytes:
    # allow_nan=False strictly blocks non-standard JSON NaN/Infinity tokens.
    return (json.dumps(obj, sort_keys=True, indent=2, allow_nan=False) + "\n").encode("utf-8")


def atomic_write_bytes(path: Path, data: bytes) -> str:
    """Write bytes atomically via same-directory temp file + fsync + os.replace."""
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(prefix=f".{path.name}.", suffix=".tmp", dir=str(path.parent))
    tmp_path = Path(tmp_name)
    try:
        with os.fdopen(fd, "wb") as f:
            f.write(data)
            f.flush()
            os.fsync(f.fileno())
        os.replace(tmp_path, path)
        try:
            dir_fd = os.open(str(path.parent), os.O_RDONLY)
            try:
                os.fsync(dir_fd)
            finally:
                os.close(dir_fd)
        except OSError:
            pass
    except BaseException:
        try:
            tmp_path.unlink(missing_ok=True)
        except OSError:
            pass
        raise
    return sha256_bytes(data)


def atomic_write_json(path: Path, obj: Any) -> str:
    return atomic_write_bytes(path, canonical_json_bytes(obj))


class BudgetGuard:
    """Hard cumulative wall-clock and CU stop enforced via startup ledger, checks, and POSIX timer."""

    def __init__(
        self,
        t_start: float,
        max_wall_sec: float | None,
        max_cu: float | None,
        cu_per_hour: float | None,
    ) -> None:
        self.t_start = t_start
        self.max_wall_sec = max_wall_sec
        self.max_cu = max_cu
        self.cu_per_hour = cu_per_hour
        self.prior_wall_sec = 0.0
        self.prior_cu: float | None = None
        self.prior_unrated_wall_sec = 0.0
        self._timer_armed = False
        self._prev_handler: Any = None

    def load_prior_usage(
        self,
        prior_wall_sec: float,
        prior_cu: float | None,
        prior_unrated_wall_sec: float = 0.0,
    ) -> None:
        self.prior_wall_sec = max(self.prior_wall_sec, float(prior_wall_sec))
        if prior_cu is not None:
            self.prior_cu = float(prior_cu) if self.prior_cu is None else max(self.prior_cu, float(prior_cu))
        self.prior_unrated_wall_sec = min(
            self.prior_wall_sec, max(self.prior_unrated_wall_sec, float(prior_unrated_wall_sec))
        )
        self.check("startup_prior_budget")

    def arm_os_timer(self) -> None:
        """Arm POSIX ITIMER_REAL so even slow imports/replays/writes are preempted promptly."""
        if not hasattr(signal, "SIGALRM") or not hasattr(signal, "setitimer"):
            return
        limit_sec: float | None = None
        if self.max_wall_sec is not None:
            limit_sec = self.max_wall_sec - self.cumulative_wall_sec()
        if self.max_cu is not None and self.cu_per_hour is not None and self.cu_per_hour > 0.0:
            cu_sec = ((self.max_cu - (self.cumulative_cu() or 0.0)) / self.cu_per_hour) * 3600.0
            limit_sec = cu_sec if limit_sec is None else min(limit_sec, cu_sec)
        if limit_sec is None:
            return
        if limit_sec <= 0.0:
            raise BudgetExceededError("Cumulative budget cap already exhausted before new work")

        def _on_alarm(_signum: int, _frame: Any) -> None:
            raise BudgetExceededError(
                f"OS deadline timer expired (cumulative_wall={self.cumulative_wall_sec():.3f}s)"
            )

        self._prev_handler = signal.signal(signal.SIGALRM, _on_alarm)
        signal.setitimer(signal.ITIMER_REAL, max(0.001, limit_sec))
        self._timer_armed = True

    def disarm_os_timer(self) -> None:
        if self._timer_armed and hasattr(signal, "setitimer"):
            signal.setitimer(signal.ITIMER_REAL, 0.0)
            if self._prev_handler is not None:
                signal.signal(signal.SIGALRM, self._prev_handler)
            self._timer_armed = False

    def cumulative_wall_sec(self) -> float:
        return self.prior_wall_sec + (time.perf_counter() - self.t_start)

    def cumulative_cu(self) -> float | None:
        if self.cu_per_hour is not None:
            base = self.prior_cu if self.prior_cu is not None else 0.0
            return base + ((time.perf_counter() - self.t_start) / 3600.0) * self.cu_per_hour
        # Never erase previously metered CU across an unrated/uncapped retry!
        return self.prior_cu

    def unrated_wall_sec(self) -> float:
        if self.cu_per_hour is None:
            return self.prior_unrated_wall_sec + (time.perf_counter() - self.t_start)
        return self.prior_unrated_wall_sec

    def snapshot(self) -> tuple[float, float | None, float]:
        """Atomic single-clock accounting snapshot: (cum_wall, cum_cu, unrated_wall)."""
        dt = time.perf_counter() - self.t_start
        cum_wall = round(self.prior_wall_sec + dt, 6)
        if self.cu_per_hour is not None:
            base = self.prior_cu if self.prior_cu is not None else 0.0
            cum_cu: float | None = round(base + (dt / 3600.0) * self.cu_per_hour, 6)
            unrated = round(self.prior_unrated_wall_sec, 6)
        else:
            cum_cu = round(self.prior_cu, 6) if self.prior_cu is not None else None
            unrated = round(self.prior_unrated_wall_sec + dt, 6)
        unrated = min(unrated, cum_wall)
        return cum_wall, cum_cu, unrated

    def remaining_sec(self, default_sec: float = 10.0) -> float:
        rem = default_sec
        if self.max_wall_sec is not None:
            rem = min(rem, max(0.05, self.max_wall_sec - self.cumulative_wall_sec()))
        if self.max_cu is not None and self.cu_per_hour is not None and self.cu_per_hour > 0.0:
            rem_cu = self.max_cu - (self.cumulative_cu() or 0.0)
            rem = min(rem, max(0.05, (rem_cu / self.cu_per_hour) * 3600.0))
        return rem

    def check(self, stage: str) -> None:
        elapsed = self.cumulative_wall_sec()
        if self.max_wall_sec is not None and elapsed > self.max_wall_sec:
            raise BudgetExceededError(
                f"Wall-clock cap exceeded at {stage}: {elapsed:.3f}s > {self.max_wall_sec:.3f}s"
            )
        if self.max_cu is not None:
            _require(
                self.cu_per_hour is not None,
                "Internal invariant: --max-cu requires --cu-per-hour",
            )
            used_cu = self.cumulative_cu()
            assert used_cu is not None
            if used_cu > self.max_cu:
                raise BudgetExceededError(
                    f"Cumulative CU cap exceeded at {stage}: {used_cu:.6f} CU > {self.max_cu:.6f} CU"
                )


def load_startup_budget_ledger(
    ckpt_dir: Path,
    shard_ckpt_path: Path | None,
    fresh: bool,
) -> tuple[float, float | None, float, int]:
    """
    Load cumulative prior wall, metered CU, and unrated wall usage BEFORE telemetry
    or new compute. Checks both `budget_ledger.json` and `.budget_inflight.json`.
    Pairs each snapshot's total strictly with its OWN heartbeat, preserves previously
    metered CU across rate changes or uncapped retries, and NEVER invents a synthetic
    CU rate for an interrupted unrated interval (`assay I6.a`, `Spec 007 §5`): any
    interrupted unrated gap is accounted explicitly in `unrated_wall_sec` ([U]).
    """
    ledger_path = ckpt_dir / "budget_ledger.json"
    lease_path = ckpt_dir / INFLIGHT_LEASE_FILENAME
    commit_path = ckpt_dir / COMMITTED_BUDGET_FILENAME
    if fresh:
        for p in (ledger_path, lease_path, commit_path):
            if p.exists():
                p.unlink()
        return 0.0, None, 0.0, 0

    ledger_snap: dict[str, Any] | None = None
    lease_snap: dict[str, Any] | None = None
    commit_snap: dict[str, Any] | None = None
    inv_count = 0
    max_recorded_cu: float | None = None

    def _note_cu(val: float | None) -> None:
        nonlocal max_recorded_cu
        if val is not None:
            max_recorded_cu = val if max_recorded_cu is None else max(max_recorded_cu, val)

    if ledger_path.exists():
        _require(ledger_path.stat().st_size > 0, "budget_ledger.json is empty")
        try:
            raw = json.loads(ledger_path.read_text(encoding="utf-8"))
        except Exception as exc:
            raise VerificationError(f"budget_ledger.json JSON parse failed: {exc}") from exc
        _require(
            isinstance(raw, dict) and raw.get("schema_version") == BUDGET_LEDGER_SCHEMA,
            "Invalid budget_ledger.json schema",
        )
        w = raw.get("cumulative_wall_sec")
        c = raw.get("cumulative_estimated_cu")
        uw = raw.get("unrated_wall_sec")
        cnt = raw.get("invocation_count")
        hb = raw.get("last_heartbeat_epoch_sec")
        status = raw.get("last_status")
        _require(
            isinstance(w, (int, float)) and not isinstance(w, bool) and math.isfinite(w) and w >= 0.0,
            "Invalid budget_ledger cumulative_wall_sec",
        )
        _require(
            c is None or (isinstance(c, (int, float)) and not isinstance(c, bool) and math.isfinite(c) and c >= 0.0),
            "Invalid budget_ledger cumulative_estimated_cu",
        )
        _require(
            isinstance(uw, (int, float)) and not isinstance(uw, bool) and math.isfinite(uw) and 0.0 <= uw <= float(w) + 1e-6,
            "Invalid budget_ledger unrated_wall_sec",
        )
        _require(_is_strict_int(cnt) and cnt >= 0, "Invalid budget_ledger invocation_count")
        _require(
            status in {"IN_FLIGHT", "PASS", "FAIL", "BUDGET_EXCEEDED", "VERIFICATION_FAILED"},
            f"Invalid budget_ledger last_status: {status}",
        )
        _require(
            isinstance(hb, (int, float)) and not isinstance(hb, bool) and math.isfinite(hb) and hb > 0.0,
            "Invalid budget_ledger last_heartbeat_epoch_sec",
        )
        cap_h = raw.get("in_flight_max_wall_sec")
        rt = raw.get("in_flight_cu_per_hour")
        c_val = float(c) if c is not None else None
        _note_cu(c_val)
        inv_count = max(inv_count, cnt)
        ledger_snap = {
            "inv": cnt,
            "hb": float(hb),
            "wall": float(w),
            "cu": c_val,
            "unrated": min(float(uw), float(w)),
            "status": status,
            "cap_hint": (
                float(cap_h)
                if isinstance(cap_h, (int, float)) and not isinstance(cap_h, bool) and math.isfinite(cap_h) and cap_h > 0.0
                else None
            ),
            "rate": (
                float(rt)
                if isinstance(rt, (int, float)) and not isinstance(rt, bool) and math.isfinite(rt) and rt >= 0.0
                else None
            ),
        }

    if lease_path.exists():
        _require(lease_path.stat().st_size > 0, f"{INFLIGHT_LEASE_FILENAME} is empty")
        try:
            lease = json.loads(lease_path.read_text(encoding="utf-8"))
        except Exception as exc:
            raise VerificationError(f"{INFLIGHT_LEASE_FILENAME} JSON parse failed: {exc}") from exc
        _require(
            isinstance(lease, dict) and lease.get("schema_version") == INFLIGHT_LEASE_SCHEMA,
            f"Invalid {INFLIGHT_LEASE_FILENAME} schema",
        )
        lw = lease.get("cumulative_wall_sec")
        lc = lease.get("cumulative_estimated_cu")
        luw = lease.get("unrated_wall_sec")
        lcnt = lease.get("invocation_count")
        lhb = lease.get("last_heartbeat_epoch_sec")
        _require(
            isinstance(lw, (int, float)) and not isinstance(lw, bool) and math.isfinite(lw) and lw >= 0.0,
            f"Invalid {INFLIGHT_LEASE_FILENAME} cumulative_wall_sec",
        )
        _require(
            lc is None or (isinstance(lc, (int, float)) and not isinstance(lc, bool) and math.isfinite(lc) and lc >= 0.0),
            f"Invalid {INFLIGHT_LEASE_FILENAME} cumulative_estimated_cu",
        )
        _require(
            isinstance(luw, (int, float)) and not isinstance(luw, bool) and math.isfinite(luw) and 0.0 <= luw <= float(lw) + 1e-6,
            f"Invalid {INFLIGHT_LEASE_FILENAME} unrated_wall_sec",
        )
        _require(_is_strict_int(lcnt) and lcnt >= 1, f"Invalid {INFLIGHT_LEASE_FILENAME} invocation_count")
        _require(
            isinstance(lhb, (int, float)) and not isinstance(lhb, bool) and math.isfinite(lhb) and lhb > 0.0,
            f"Invalid {INFLIGHT_LEASE_FILENAME} last_heartbeat_epoch_sec",
        )
        cap_h = lease.get("in_flight_max_wall_sec")
        rt = lease.get("in_flight_cu_per_hour")
        lc_val = float(lc) if lc is not None else None
        _note_cu(lc_val)
        inv_count = max(inv_count, lcnt)
        lease_snap = {
            "inv": lcnt,
            "hb": float(lhb),
            "wall": float(lw),
            "cu": lc_val,
            "unrated": min(float(luw), float(lw)),
            "status": "IN_FLIGHT",
            "cap_hint": (
                float(cap_h)
                if isinstance(cap_h, (int, float)) and not isinstance(cap_h, bool) and math.isfinite(cap_h) and cap_h > 0.0
                else None
            ),
            "rate": (
                float(rt)
                if isinstance(rt, (int, float)) and not isinstance(rt, bool) and math.isfinite(rt) and rt >= 0.0
                else None
            ),
        }

    if commit_path.exists():
        _require(commit_path.stat().st_size > 0, f"{COMMITTED_BUDGET_FILENAME} is empty")
        try:
            comm = json.loads(commit_path.read_text(encoding="utf-8"))
        except Exception as exc:
            raise VerificationError(f"{COMMITTED_BUDGET_FILENAME} JSON parse failed: {exc}") from exc
        _require(
            isinstance(comm, dict) and comm.get("schema_version") == COMMITTED_BUDGET_SCHEMA,
            f"Invalid {COMMITTED_BUDGET_FILENAME} schema",
        )
        cw = comm.get("cumulative_wall_sec")
        cc = comm.get("cumulative_estimated_cu")
        cuw = comm.get("unrated_wall_sec")
        ccnt = comm.get("invocation_count")
        chb = comm.get("last_heartbeat_epoch_sec")
        _require(
            isinstance(cw, (int, float)) and not isinstance(cw, bool) and math.isfinite(cw) and cw >= 0.0,
            f"Invalid {COMMITTED_BUDGET_FILENAME} cumulative_wall_sec",
        )
        _require(
            cc is None or (isinstance(cc, (int, float)) and not isinstance(cc, bool) and math.isfinite(cc) and cc >= 0.0),
            f"Invalid {COMMITTED_BUDGET_FILENAME} cumulative_estimated_cu",
        )
        _require(
            isinstance(cuw, (int, float)) and not isinstance(cuw, bool) and math.isfinite(cuw) and 0.0 <= cuw <= float(cw) + 1e-6,
            f"Invalid {COMMITTED_BUDGET_FILENAME} unrated_wall_sec",
        )
        _require(_is_strict_int(ccnt) and ccnt >= 1, f"Invalid {COMMITTED_BUDGET_FILENAME} invocation_count")
        _require(
            isinstance(chb, (int, float)) and not isinstance(chb, bool) and math.isfinite(chb) and chb > 0.0,
            f"Invalid {COMMITTED_BUDGET_FILENAME} last_heartbeat_epoch_sec",
        )
        _require(_is_hex64(comm.get("receipt_sha256")), f"Invalid {COMMITTED_BUDGET_FILENAME} receipt_sha256")
        cap_h = comm.get("in_flight_max_wall_sec")
        rt = comm.get("in_flight_cu_per_hour")
        cap_hint_c = (
            float(cap_h)
            if isinstance(cap_h, (int, float)) and not isinstance(cap_h, bool) and math.isfinite(cap_h) and cap_h > 0.0
            else None
        )
        rate_c = (
            float(rt)
            if isinstance(rt, (int, float)) and not isinstance(rt, bool) and math.isfinite(rt) and rt >= 0.0
            else None
        )
        # Telescoping post-write accounting: capture latency of writing .budget_committed.json itself
        # via the OS kernel's post-write st_mtime (stamped via os.utime after final budget check!).
        post_mtime = float(commit_path.stat().st_mtime)
        write_lag = min(max(0.0, post_mtime - float(chb)), cap_hint_c if cap_hint_c is not None else 900.0)
        eff_hb = max(float(chb), post_mtime)
        eff_wall = float(cw) + write_lag
        cc_base = float(cc) if cc is not None else None
        if rate_c is not None:
            eff_cu: float | None = (cc_base if cc_base is not None else 0.0) + (write_lag / 3600.0) * rate_c
            eff_unrated = min(float(cuw), eff_wall)
        else:
            eff_cu = cc_base
            eff_unrated = min(float(cuw) + write_lag, eff_wall)
        _note_cu(eff_cu)
        inv_count = max(inv_count, ccnt)
        commit_snap = {
            "inv": ccnt,
            "hb": eff_hb,
            "wall": eff_wall,
            "cu": eff_cu,
            "unrated": eff_unrated,
            "status": "COMMITTED",
            "cap_hint": cap_hint_c,
            "rate": rate_c,
        }

    was_interrupted = (lease_snap is not None) or (
        ledger_snap is not None and ledger_snap["status"] == "IN_FLIGHT"
    )
    prior_wall = 0.0
    prior_cu: float | None = None
    prior_unrated = 0.0

    if was_interrupted:
        # Pair EACH snapshot's total strictly with its OWN heartbeat (zero double-counting!)
        active_snaps: list[dict[str, Any]] = []
        if lease_snap is not None:
            active_snaps.append(lease_snap)
        if ledger_snap is not None and (
            ledger_snap["status"] == "IN_FLIGHT"
            or (lease_snap is not None and ledger_snap["inv"] >= lease_snap["inv"])
        ):
            active_snaps.append(ledger_snap)
        if commit_snap is not None and lease_snap is not None and commit_snap["inv"] >= lease_snap["inv"]:
            active_snaps.append(commit_snap)
        best = max(active_snaps, key=lambda s: (s["inv"], s["hb"]))
        gap = max(0.0, time.time() - best["hb"])
        gap = min(gap, best["cap_hint"] if best["cap_hint"] is not None else 900.0)
        prior_wall = best["wall"] + gap
        for s in (ledger_snap, commit_snap):
            if s is not None:
                prior_wall = max(prior_wall, s["wall"])
        base_cu = best["cu"] if best["cu"] is not None else max_recorded_cu
        # STRICT NO SYNTHETIC FILL (assay I6.a): ONLY charge CU for the interrupted gap if
        # the interrupted invocation itself had an observed rate! Never retroactively apply
        # a new invocation's rate to a prior unrated interval; track unrated time explicitly.
        if best["rate"] is not None:
            prior_cu = (base_cu if base_cu is not None else 0.0) + (gap / 3600.0) * float(best["rate"])
            prior_unrated = best["unrated"]
        else:
            prior_cu = base_cu
            prior_unrated = best["unrated"] + gap
        if commit_snap is not None:
            prior_unrated = max(prior_unrated, commit_snap["unrated"])
        if max_recorded_cu is not None:
            prior_cu = max_recorded_cu if prior_cu is None else max(prior_cu, max_recorded_cu)
        prior_unrated = min(prior_unrated, prior_wall)
    else:
        completed_snaps = [s for s in (ledger_snap, commit_snap) if s is not None]
        if completed_snaps:
            latest = max(completed_snaps, key=lambda s: (s["inv"], s["hb"]))
            prior_wall = max(s["wall"] for s in completed_snaps)
            prior_cu = latest["cu"]
            if max_recorded_cu is not None:
                prior_cu = max_recorded_cu if prior_cu is None else max(prior_cu, max_recorded_cu)
            prior_unrated = min(prior_wall, max(s["unrated"] for s in completed_snaps))

    # Also respect any pre-existing shard checkpoint prior usage before running telemetry/work!
    if shard_ckpt_path is not None and shard_ckpt_path.exists() and shard_ckpt_path.stat().st_size > 0:
        try:
            ck = json.loads(shard_ckpt_path.read_text(encoding="utf-8"))
            if isinstance(ck, dict):
                w = ck.get("cumulative_wall_sec")
                c = ck.get("cumulative_estimated_cu")
                if isinstance(w, (int, float)) and not isinstance(w, bool) and math.isfinite(w) and w >= 0.0:
                    prior_wall = max(prior_wall, float(w))
                    if ledger_snap is None and lease_snap is None and c is None:
                        prior_unrated = max(prior_unrated, float(w))
                if isinstance(c, (int, float)) and not isinstance(c, bool) and math.isfinite(c) and c >= 0.0:
                    prior_cu = float(c) if prior_cu is None else max(prior_cu, float(c))
        except Exception:
            pass
    return prior_wall, prior_cu, prior_unrated, inv_count


def persist_inflight_lease(
    ckpt_dir: Path,
    guard: BudgetGuard,
    invocation_number: int,
    stage: str,
    cum_wall: float | None = None,
    cum_cu: float | None = None,
    unrated_wall: float | None = None,
    hb_epoch: float | None = None,
) -> Path:
    lease_path = ckpt_dir / INFLIGHT_LEASE_FILENAME
    snap_w, snap_c, snap_u = guard.snapshot()
    w = snap_w if cum_wall is None else cum_wall
    c = snap_c if cum_cu is None else cum_cu
    u = snap_u if unrated_wall is None else unrated_wall
    record = {
        "schema_version": INFLIGHT_LEASE_SCHEMA,
        "updated_at_utc": utc_now_iso(),
        "invocation_count": invocation_number,
        "stage": stage,
        "last_heartbeat_epoch_sec": round(time.time(), 6) if hb_epoch is None else hb_epoch,
        "in_flight_max_wall_sec": guard.max_wall_sec,
        "in_flight_cu_per_hour": guard.cu_per_hour,
        "cumulative_wall_sec": w,
        "cumulative_estimated_cu": c,
        "unrated_wall_sec": u,
    }
    atomic_write_json(lease_path, record)
    return lease_path


def clear_inflight_lease(ckpt_dir: Path) -> None:
    lease_path = ckpt_dir / INFLIGHT_LEASE_FILENAME
    if lease_path.exists():
        lease_path.unlink()


def persist_committed_budget(
    ckpt_dir: Path, guard: BudgetGuard, invocation_number: int, receipt_sha256: str
) -> tuple[Path, dict[str, Any]]:
    """
    Persist post-receipt-commit cumulative usage so slow receipt/manifest/report writes
    always carry forward into subsequent invocations and are verified by Cell 4.
    """
    commit_path = ckpt_dir / COMMITTED_BUDGET_FILENAME
    cum_wall, cum_cu, unrated_wall = guard.snapshot()
    hb_epoch = round(time.time(), 6)
    record = {
        "schema_version": COMMITTED_BUDGET_SCHEMA,
        "committed_at_utc": utc_now_iso(),
        "invocation_count": invocation_number,
        "receipt_sha256": receipt_sha256,
        "last_heartbeat_epoch_sec": hb_epoch,
        "in_flight_max_wall_sec": guard.max_wall_sec,
        "in_flight_cu_per_hour": guard.cu_per_hour,
        "cumulative_wall_sec": cum_wall,
        "cumulative_estimated_cu": cum_cu,
        "unrated_wall_sec": unrated_wall,
    }
    atomic_write_json(commit_path, record)
    os.utime(commit_path, None)
    return commit_path, record


def persist_budget_ledger(
    ckpt_dir: Path, guard: BudgetGuard, invocation_number: int, status: str
) -> tuple[Path, dict[str, Any]]:
    ledger_path = ckpt_dir / "budget_ledger.json"
    cum_wall, cum_cu, unrated_wall = guard.snapshot()
    hb_epoch = round(time.time(), 6)
    record = {
        "schema_version": BUDGET_LEDGER_SCHEMA,
        "updated_at_utc": utc_now_iso(),
        "invocation_count": invocation_number,
        "last_status": status,
        "last_heartbeat_epoch_sec": hb_epoch,
        "in_flight_max_wall_sec": guard.max_wall_sec,
        "in_flight_cu_per_hour": guard.cu_per_hour,
        "cumulative_wall_sec": cum_wall,
        "cumulative_estimated_cu": cum_cu,
        "unrated_wall_sec": unrated_wall,
    }
    atomic_write_json(ledger_path, record)
    return ledger_path, record


def compute_shard_range(total_items: int, shard_id: int, num_shards: int) -> tuple[int, int]:
    """Deterministic contiguous partition of [0, total_items) into num_shards shards."""
    _require(_is_strict_int(total_items) and total_items >= 0, "total_items must be int >= 0")
    _require(_is_strict_int(num_shards) and num_shards >= 1, "num_shards must be int >= 1")
    _require(
        _is_strict_int(shard_id) and 0 <= shard_id < num_shards,
        f"shard_id {shard_id} out of range [0, {num_shards})",
    )
    base, rem = divmod(total_items, num_shards)
    start = shard_id * base + min(shard_id, rem)
    end = start + base + (1 if shard_id < rem else 0)
    return start, end


def run_cmd_capture(cmd: list[str], timeout_sec: float = 10.0) -> str | None:
    if not cmd or shutil.which(cmd[0]) is None:
        return None
    try:
        out = subprocess.check_output(
            cmd, stderr=subprocess.DEVNULL, text=True, timeout=max(0.05, float(timeout_sec))
        )
        return out.strip()
    except subprocess.TimeoutExpired:
        return None
    except Exception:
        return None


# ---------------------------------------------------------------------------
# 1. Hardware, SKU & Environment Telemetry
# ---------------------------------------------------------------------------

def collect_telemetry(
    seed: int, mode: str, shard_id: int, num_shards: int, guard: BudgetGuard
) -> dict[str, Any]:
    guard.check("telemetry_start")
    git_sha = run_cmd_capture(["git", "rev-parse", "HEAD"], timeout_sec=guard.remaining_sec(5.0))
    guard.check("telemetry_git_sha")
    git_branch = run_cmd_capture(
        ["git", "branch", "--show-current"], timeout_sec=guard.remaining_sec(5.0)
    )
    guard.check("telemetry_git_branch")
    nvcc_ver = run_cmd_capture(["nvcc", "--version"], timeout_sec=guard.remaining_sec(5.0))
    guard.check("telemetry_nvcc")
    nvidia_smi = run_cmd_capture(
        [
            "nvidia-smi",
            "--query-gpu=name,memory.total,driver_version,compute_cap",
            "--format=csv,noheader",
        ],
        timeout_sec=guard.remaining_sec(5.0),
    )
    guard.check("telemetry_nvidia_smi")

    pkg_versions: dict[str, str | None] = {}
    for mod_name in ("numpy", "torch", "cupy", "numba", "scipy"):
        guard.check(f"telemetry_import_{mod_name}")
        try:
            mod = __import__(mod_name)
            pkg_versions[mod_name] = str(getattr(mod, "__version__", "unknown"))
        except Exception:
            pkg_versions[mod_name] = None
        guard.check(f"telemetry_post_import_{mod_name}")

    gpu_info: dict[str, Any] = {
        "cuda_available": False,
        "backend": "cpu_only",
        "gpu_sku": None,
        "vram_gib": None,
        "sm_count": None,
        "compute_capability": None,
        "cuda_version": None,
        "driver_version": None,
        "nvidia_smi_raw": nvidia_smi,
        "nvcc_available": nvcc_ver is not None,
    }

    if nvidia_smi:
        first_line = nvidia_smi.splitlines()[0]
        parts = [p.strip() for p in first_line.split(",")]
        if len(parts) >= 4:
            gpu_info["gpu_sku"] = parts[0]
            gpu_info["driver_version"] = parts[2]
            gpu_info["compute_capability"] = parts[3]

    if pkg_versions["torch"] is not None:
        try:
            import torch  # type: ignore

            if torch.cuda.is_available():
                props = torch.cuda.get_device_properties(0)
                gpu_info["cuda_available"] = True
                gpu_info["backend"] = "torch_cuda"
                gpu_info["gpu_sku"] = props.name
                gpu_info["vram_gib"] = round(props.total_memory / (1024**3), 3)
                gpu_info["sm_count"] = int(props.multi_processor_count)
                gpu_info["compute_capability"] = f"{props.major}.{props.minor}"
                gpu_info["cuda_version"] = str(torch.version.cuda)
        except Exception:
            pass

    if not gpu_info["cuda_available"] and pkg_versions["cupy"] is not None:
        try:
            import cupy as cp  # type: ignore

            if cp.cuda.runtime.getDeviceCount() > 0:
                props = cp.cuda.runtime.getDeviceProperties(0)
                gpu_info["cuda_available"] = True
                gpu_info["backend"] = "cupy_cuda"
                gpu_info["gpu_sku"] = props["name"].decode("utf-8", errors="replace")
                gpu_info["vram_gib"] = round(props["totalGlobalMem"] / (1024**3), 3)
                gpu_info["sm_count"] = int(props["multiProcessorCount"])
                gpu_info["compute_capability"] = f"{props['major']}.{props['minor']}"
                gpu_info["cuda_version"] = str(cp.cuda.runtime.runtimeGetVersion())
        except Exception:
            pass

    return {
        "schema_version": SCHEMA_VERSION,
        "mode": mode,
        "seed": seed,
        "shard_spec": {"shard_id": shard_id, "num_shards": num_shards},
        "git_sha": git_sha,
        "git_branch": git_branch,
        "python_version": platform.python_version(),
        "os_platform": platform.system(),
        "machine_arch": platform.machine(),
        "cpu_logical_cores": os.cpu_count(),
        "packages": pkg_versions,
        "gpu": gpu_info,
    }


# ---------------------------------------------------------------------------
# 2. Benchmark 0: IEEE FP32 / FP64 Compute & Pinned PCIe Probe
# ---------------------------------------------------------------------------

def run_benchmark0_compute(
    telemetry: dict[str, Any], mode: str, guard: BudgetGuard
) -> dict[str, Any]:
    """
    Measures IEEE FP32 (TF32 disabled) & FP64 GEMM GFLOP/s, memory-bounded
    chunked pairwise squared-distance kernel latency, and serialized pinned
    H2D/D2H PCIe bandwidth (4 MiB and 16 MiB) when Torch CUDA is available.
    Directed-rounding (__dadd_rd) and 5x5 Gram kernels are deferred to Probe 0.4b.
    """
    guard.check("benchmark0_start")
    result: dict[str, Any] = {
        "gpu_benchmarked": False,
        "gpu_benchmark_skip_reason": None,
        "tf32_disabled": None,
        "matmul_precision": None,
        "gpu_fp32_gflops": None,
        "gpu_fp64_gflops": None,
        "gpu_fp64_to_fp32_ratio": None,
        "gpu_sku_fp64_class": None,
        "pcie_h2d_4mib_gbps": None,
        "pcie_d2h_4mib_gbps": None,
        "pcie_h2d_16mib_gbps": None,
        "pcie_d2h_16mib_gbps": None,
        "pcie_wave_ms": None,
        "gpu_pairwise_ms": None,
        "gpu_peak_memory_mib": None,
        "scope_note": (
            "Measures IEEE FP32 (TF32 off) vs FP64 GEMM, chunked all-pairs distance, "
            "and serialized pinned H2D/D2H transfers; directed-rounding CUDA and 5x5 "
            "Gram kernels belong to Probe 0.4b."
        ),
        "cpu_calibration": {},
    }

    t0 = time.perf_counter()
    if telemetry["packages"]["numpy"] is not None:
        import numpy as np  # type: ignore

        n_mat = 256 if mode == "smoke" else 512
        rng = np.random.default_rng(telemetry["seed"])
        a64 = rng.standard_normal((n_mat, n_mat), dtype=np.float64)
        b64 = rng.standard_normal((n_mat, n_mat), dtype=np.float64)
        _ = a64 @ b64
        t_s = time.perf_counter()
        reps = 3 if mode == "smoke" else 10
        for _ in range(reps):
            _ = a64 @ b64
        dt = max(1e-9, time.perf_counter() - t_s)
        gflops_cpu64 = (2.0 * (n_mat**3) * reps) / (dt * 1e9)
        result["cpu_calibration"] = {
            "backend": "numpy_fp64_matmul",
            "matrix_dim": n_mat,
            "repeats": reps,
            "elapsed_sec": round(dt, 6),
            "fp64_gflops": round(gflops_cpu64, 3),
        }
    else:
        n_ops = 200_000 if mode == "smoke" else 1_000_000
        acc = 1
        t_s = time.perf_counter()
        for k in range(1, n_ops + 1):
            acc = (acc * 1103515245 + k) & 0x7FFFFFFF
        dt = max(1e-9, time.perf_counter() - t_s)
        result["cpu_calibration"] = {
            "backend": "python_int_madd",
            "ops": n_ops,
            "elapsed_sec": round(dt, 6),
            "mops_per_sec": round(n_ops / (dt * 1e6), 3),
            "checksum": acc,
        }
    result["cpu_calibration"]["wall_sec"] = round(time.perf_counter() - t0, 6)

    if not telemetry["gpu"]["cuda_available"]:
        result["gpu_benchmark_skip_reason"] = "cuda_unavailable"
        return result

    if telemetry["gpu"]["backend"] != "torch_cuda":
        result["gpu_benchmark_skip_reason"] = (
            f"unsupported_gpu_benchmark_backend:{telemetry['gpu']['backend']}"
        )
        return result

    import torch  # type: ignore

    device = torch.device("cuda:0")
    torch.manual_seed(telemetry["seed"])
    # Pin genuine IEEE FP32 so Ampere/Hopper TF32 does not distort FP64/FP32 ratio.
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    if hasattr(torch, "set_float32_matmul_precision"):
        torch.set_float32_matmul_precision("highest")
    torch.cuda.reset_peak_memory_stats(device)

    n_gemm = 2048 if mode == "smoke" else 4096
    reps = 5 if mode == "smoke" else 15

    def bench_gemm(dtype: Any) -> float:
        guard.check(f"gpu_gemm_{dtype}")
        a = torch.randn((n_gemm, n_gemm), device=device, dtype=dtype)
        b = torch.randn((n_gemm, n_gemm), device=device, dtype=dtype)
        for _ in range(2):
            _ = a @ b
        torch.cuda.synchronize()
        ev_s = torch.cuda.Event(enable_timing=True)
        ev_e = torch.cuda.Event(enable_timing=True)
        ev_s.record()
        for _ in range(reps):
            _ = a @ b
        ev_e.record()
        torch.cuda.synchronize()
        ms = max(1e-6, ev_s.elapsed_time(ev_e))
        del a, b
        return (2.0 * (n_gemm**3) * reps) / ((ms / 1000.0) * 1e9)

    fp32_gf = bench_gemm(torch.float32)
    fp64_gf = bench_gemm(torch.float64)
    ratio = fp64_gf / max(fp32_gf, 1e-9)

    def bench_pcie(payload_mib: int) -> dict[str, float]:
        guard.check(f"gpu_pcie_{payload_mib}mib")
        n_bytes = payload_mib * 1024 * 1024
        n_f32 = n_bytes // 4
        host_pin = torch.empty(n_f32, dtype=torch.float32, pin_memory=True)
        host_pin.uniform_()
        dev_buf = torch.empty(n_f32, dtype=torch.float32, device=device)
        pcie_reps = 10 if mode == "smoke" else 30

        dev_buf.copy_(host_pin, non_blocking=False)
        torch.cuda.synchronize()
        t_h2d = time.perf_counter()
        for _ in range(pcie_reps):
            dev_buf.copy_(host_pin, non_blocking=False)
        torch.cuda.synchronize()
        dt_h2d = max(1e-9, time.perf_counter() - t_h2d)

        host_pin.copy_(dev_buf, non_blocking=False)
        torch.cuda.synchronize()
        t_d2h = time.perf_counter()
        for _ in range(pcie_reps):
            host_pin.copy_(dev_buf, non_blocking=False)
        torch.cuda.synchronize()
        dt_d2h = max(1e-9, time.perf_counter() - t_d2h)

        del host_pin, dev_buf
        return {
            "h2d_gbps": round((n_bytes * pcie_reps) / (dt_h2d * 1e9), 3),
            "d2h_gbps": round((n_bytes * pcie_reps) / (dt_d2h * 1e9), 3),
            "h2d_ms": round((dt_h2d / pcie_reps) * 1000.0, 4),
            "d2h_ms": round((dt_d2h / pcie_reps) * 1000.0, 4),
        }

    pcie_4 = bench_pcie(4)
    pcie_16 = bench_pcie(16)

    # Chunked pairwise squared-distance benchmark (keeps peak VRAM < ~50 MiB even at N=217)
    pw_ms: dict[str, dict[str, float]] = {}
    b_rep = 256 if mode == "smoke" else 1024
    chunk_sz = 64
    for n_pts in (30, 100, 217):
        pw_ms[str(n_pts)] = {}
        for dlabel, dt_t in (("fp32", torch.float32), ("fp64", torch.float64)):
            guard.check(f"gpu_pw_{n_pts}_{dlabel}")
            x = torch.randn((b_rep, n_pts, 2), device=device, dtype=dt_t)
            # Warmup with exact same chunked kernel
            xc0 = x[:chunk_sz]
            d0 = xc0.unsqueeze(2) - xc0.unsqueeze(1)
            _ = (d0 * d0).sum(dim=-1)
            torch.cuda.synchronize()
            ev_s = torch.cuda.Event(enable_timing=True)
            ev_e = torch.cuda.Event(enable_timing=True)
            ev_s.record()
            for _ in range(5):
                for off in range(0, b_rep, chunk_sz):
                    xc = x[off : off + chunk_sz]
                    diff = xc.unsqueeze(2) - xc.unsqueeze(1)
                    _ = (diff * diff).sum(dim=-1)
            ev_e.record()
            torch.cuda.synchronize()
            pw_ms[str(n_pts)][dlabel] = round(ev_s.elapsed_time(ev_e) / 5.0, 4)
            del x

    peak_mib = round(torch.cuda.max_memory_allocated(device) / (1024.0**2), 2)
    result.update(
        {
            "gpu_benchmarked": True,
            "gpu_benchmark_skip_reason": None,
            "tf32_disabled": True,
            "matmul_precision": "ieee_fp32_fp64",
            "gpu_fp32_gflops": round(fp32_gf, 2),
            "gpu_fp64_gflops": round(fp64_gf, 2),
            "gpu_fp64_to_fp32_ratio": round(ratio, 4),
            "gpu_sku_fp64_class": (
                "FP64_THROTTLED_SKU" if ratio < 0.15 else "FP64_FULL_RATE_SKU"
            ),
            "pcie_h2d_4mib_gbps": pcie_4["h2d_gbps"],
            "pcie_d2h_4mib_gbps": pcie_4["d2h_gbps"],
            "pcie_h2d_16mib_gbps": pcie_16["h2d_gbps"],
            "pcie_d2h_16mib_gbps": pcie_16["d2h_gbps"],
            "pcie_wave_ms": {
                "h2d_4mib_ms": pcie_4["h2d_ms"],
                "d2h_4mib_ms": pcie_4["d2h_ms"],
                "h2d_16mib_ms": pcie_16["h2d_ms"],
                "d2h_16mib_ms": pcie_16["d2h_ms"],
            },
            "gpu_pairwise_ms": {
                "replicas": b_rep,
                "chunk_size": chunk_sz,
                "per_eval_ms": pw_ms,
            },
            "gpu_peak_memory_mib": peak_mib,
        }
    )
    return result


# ---------------------------------------------------------------------------
# 3. Exact Integer Geometry & Grid B V_4 Calibration (Zero Floats!)
# ---------------------------------------------------------------------------

def gap_i(a: tuple[int, int], b: tuple[int, int]) -> int:
    return max(0, a[0] - b[1], b[0] - a[1])


def reach_i(a: tuple[int, int], b: tuple[int, int]) -> int:
    return max(a[1] - b[0], b[1] - a[0])


def possible_box(
    p: tuple[tuple[int, int], tuple[int, int]],
    q: tuple[tuple[int, int], tuple[int, int]],
    lo: int,
    hi: int,
) -> bool:
    nx = gap_i(p[0], q[0])
    ny = gap_i(p[1], q[1])
    if nx * nx + ny * ny > hi:
        return False
    fx = reach_i(p[0], q[0])
    fy = reach_i(p[1], q[1])
    return fx * fx + fy * fy >= lo


def ceil_isqrt(n: int) -> int:
    return 0 if n <= 0 else math.isqrt(n - 1) + 1


def narrow_axis_exact(
    interval: tuple[int, int],
    other: tuple[int, int],
    min_o: int,
    max_o: int,
    lo: int,
    hi: int,
) -> tuple[int, int]:
    a, b = interval
    c, d = other
    rem_hi = hi - min_o * min_o
    if rem_hi < 0:
        return 1, 0
    upper = ceil_isqrt(rem_hi)
    u = a if a >= c - upper else c - upper
    v = b if b <= d + upper else d + upper
    z = lo - max_o * max_o
    if z > 0:
        lower = math.isqrt(z)
        if b - c < lower and d - lower < v:
            v = d - lower
        if d - a < lower and c + lower > u:
            u = c + lower
    return u, v


def propagate_exact_int(
    boxes: list[tuple[tuple[int, int], tuple[int, int]]], lo: int, hi: int = U2
) -> list[tuple[tuple[int, int], tuple[int, int]]] | None:
    pts = list(boxes)
    n = len(pts)
    for _ in range(5):
        changed = False
        for i in range(1, n):
            for j in range(i):
                px, py = pts[i]
                qx, qy = pts[j]
                nx = max(0, px[0] - qx[1], qx[0] - px[1])
                ny = max(0, py[0] - qy[1], qy[0] - py[1])
                if nx * nx + ny * ny > hi:
                    return None
                fx = max(px[1] - qx[0], qx[1] - px[0])
                fy = max(py[1] - qy[0], qy[1] - px[0])
                if fx * fx + fy * fy < lo:
                    return None
                npx = narrow_axis_exact(px, qx, ny, fy, lo, hi)
                if npx[0] > npx[1]:
                    return None
                npy = narrow_axis_exact(py, qy, nx, fx, lo, hi)
                if npy[0] > npy[1]:
                    return None
                nqx = narrow_axis_exact(qx, px, ny, fy, lo, hi)
                if nqx[0] > nqx[1]:
                    return None
                nqy = narrow_axis_exact(qy, py, nx, fx, lo, hi)
                if nqy[0] > nqy[1]:
                    return None
                newp = (npx, npy)
                newq = (nqx, nqy)
                if newp != pts[i]:
                    pts[i] = newp
                    changed = True
                if newq != pts[j]:
                    pts[j] = newq
                    changed = True
        if not changed:
            break
    return pts


def verify_exact_L12() -> dict[str, Any]:
    """Pure integer proof that L_12 = floor(U^2 / (5 + 2*sqrt(3))) = 133,020,603,725,856."""
    U4 = U2 * U2
    s_lo = math.isqrt(12 * U4)
    _require(s_lo * s_lo < 12 * U4 < (s_lo + 1) * (s_lo + 1), "isqrt(12 U^4) bracket failed")
    lo_cand = (5 * U2 - (s_lo + 1)) // 13
    hi_cand = (5 * U2 - s_lo) // 13
    _require(lo_cand == hi_cand == EXPECTED_N12_L12, f"L_12 mismatch: {lo_cand} vs {hi_cand}")
    _require((5 * U2 - 13 * lo_cand) ** 2 > 12 * U4, "L_12 lower inequality failed")
    rhs_next = 5 * U2 - 13 * (lo_cand + 1)
    _require(rhs_next > 0 and rhs_next * rhs_next < 12 * U4, "L_12 upper inequality failed")
    return {"L_12": lo_cand, "exact_integer_verified": True}


def enumerate_grid_b_v4_exact(k_free: int, lo: int, collect_roots: bool = False) -> dict[str, Any]:
    """
    Exact Klein four-group V_4 = {e, r_x, r_y, r_{xy}} canonical root enumeration
    on Grid B (4x8, ymax = 7/8 U, U = 2^25). Also records legacy even-k tie
    overcount for regression verification against `experiments/cycle30_h2_killtest.py`.
    """
    t0 = time.perf_counter()
    nx, ny = 4, 8
    dx = U // nx
    dy = (2 * 7 * U) // (8 * ny)
    ymax_U = (7 * U) // 8
    diag2 = dx * dx + dy * dy
    _require(4 * ymax_U * ymax_U > 3 * U2, "Grid B must strictly cover Reuleaux lens height")
    _require(diag2 < lo, "Grid B cell diagonal squared must be strictly below L")

    ends = (((0, 0), (0, 0)), ((U, U), (0, 0)))
    cells = [
        ((ix * dx, (ix + 1) * dx), (-ymax_U + iy * dy, -ymax_U + (iy + 1) * dy))
        for ix in range(nx)
        for iy in range(ny)
    ]
    pool = [i for i, c in enumerate(cells) if all(possible_box(c, e, lo, U2) for e in ends)]
    m = len(pool)
    compat = [0] * m
    incompat_pairs = 0
    for a in range(m):
        for b in range(a + 1, m):
            if possible_box(cells[pool[a]], cells[pool[b]], lo, U2):
                compat[a] |= 1 << b
                compat[b] |= 1 << a
            else:
                incompat_pairs += 1

    half_y = ny // 2
    need_upper = (k_free + 1) // 2
    is_upper = [1 if (pool[a] % ny) >= half_y else 0 for a in range(m)]
    idx_to_pos = {pool[a]: a for a in range(m)}

    rx_pos = [idx_to_pos[ny * ((nx - 1) - (pool[a] // ny)) + (pool[a] % ny)] for a in range(m)]
    ry_pos = [idx_to_pos[ny * (pool[a] // ny) + ((ny - 1) - (pool[a] % ny))] for a in range(m)]
    rxy_pos = [rx_pos[ry_pos[a]] for a in range(m)]

    for a in range(m):
        _require(rx_pos[rx_pos[a]] == a, "r_x not an involution")
        _require(ry_pos[ry_pos[a]] == a, "r_y not an involution")
        _require(rx_pos[ry_pos[a]] == ry_pos[rx_pos[a]], "r_x and r_y do not commute")

    total_cliques = 0
    v4_canon = 0
    legacy_canon = 0
    orbit_hist = {1: 0, 2: 0, 4: 0}
    roots: list[tuple[int, ...]] = []
    chosen = [0] * k_free

    def dfs(depth: int, avail: int, ucnt: int) -> None:
        nonlocal total_cliques, v4_canon, legacy_canon
        need = k_free - depth
        if depth == k_free:
            total_cliques += 1
            ch = tuple(chosen)
            tx = tuple(sorted(rx_pos[x] for x in ch))
            ty = tuple(sorted(ry_pos[x] for x in ch))
            txy = tuple(sorted(rxy_pos[x] for x in ch))

            if ucnt >= need_upper and tx >= ch:
                legacy_canon += 1

            orb = {ch, tx, ty, txy}
            if ch == min(orb):
                v4_canon += 1
                orbit_hist[len(orb)] += 1
                if collect_roots:
                    roots.append(ch)
            return

        tmp = avail
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            tmp ^= lsb
            nxt = tmp & compat[v]
            if _bit_count(nxt) >= need - 1:
                chosen[depth] = v
                dfs(depth + 1, nxt, ucnt + is_upper[v])

    dfs(0, (1 << m) - 1, 0)
    burnside_sum = sum(sz * cnt for sz, cnt in orbit_hist.items())
    _require(burnside_sum == total_cliques, "Burnside orbit sum mismatch")

    out: dict[str, Any] = {
        "k_free": k_free,
        "valid_cells": m,
        "incompat_pairs": incompat_pairs,
        "total_cliques": total_cliques,
        "v4_canon_roots": v4_canon,
        "legacy_canon_roots": legacy_canon,
        "legacy_even_k_dupes": legacy_canon - v4_canon,
        "orbit_sizes": {str(k): v for k, v in orbit_hist.items()},
        "burnside_verified": burnside_sum == total_cliques,
        "elapsed_sec": round(time.perf_counter() - t0, 4),
    }
    if collect_roots:
        out["_roots"] = roots
        out["_cells"] = cells
        out["_pool"] = pool
        out["_ends"] = ends
    return out


def verify_n11_core_algebra_readonly(repo_root: Path) -> dict[str, Any]:
    """
    Read-only exact Q[z]/(P_11(z)) check of frozen `proofs/n11_exact/n11_certificate.json.gz`.
    Never modifies the file; gracefully marks `null` if running standalone outside repo.
    """
    cert_path = repo_root / "proofs" / "n11_exact" / "n11_certificate.json.gz"
    if not cert_path.exists():
        return {"present": False, "verified": None}

    gz_sha = sha256_file(cert_path)
    _require(gz_sha == EXPECTED_N11_CERT_GZ_SHA256, f"Frozen n=11 cert SHA mismatch: {gz_sha}")

    with gzip.open(cert_path, "rt", encoding="utf-8") as f:
        cert = json.load(f)

    ca = cert["core_algebra"]
    p11 = [Fraction(c) for c in ca["polynomial_lo_to_hi"]]
    _require(ca["polynomial_lo_to_hi"] == [19, -6, 132, -90, 9], "Unexpected P_11 coefficients")
    _require(ca["L_11"] == EXPECTED_N11_L11, "Unexpected L_11")
    z_lo = Fraction(ca["z_bracket"][0])
    z_hi = Fraction(ca["z_bracket"][1])
    _require(z_lo < z_hi, "Invalid z_bracket")
    _require(ca["L_11"] * z_hi <= U2 < (ca["L_11"] + 1) * z_lo, "L_11 bracket check failed")

    def p_trim(a: list[Fraction]) -> list[Fraction]:
        r = list(a)
        while r and r[-1] == 0:
            r.pop()
        return r

    def p_eval(a: list[Fraction], x: Fraction) -> Fraction:
        acc = Fraction(0)
        for c in reversed(a):
            acc = acc * x + c
        return acc

    def p_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
        if not a or not b:
            return []
        out = [Fraction(0)] * (len(a) + len(b) - 1)
        for i, ca_i in enumerate(a):
            if ca_i:
                for j, cb_j in enumerate(b):
                    if cb_j:
                        out[i + j] += ca_i * cb_j
        return p_trim(out)

    def p_rem(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
        r = p_trim(a)
        b = p_trim(b)
        db = len(b) - 1
        lb = b[-1]
        while len(r) - 1 >= db:
            q = r[-1] / lb
            shift = len(r) - 1 - db
            for i in range(db + 1):
                r[shift + i] -= q * b[i]
            r = p_trim(r)
        return r

    def p_sub(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
        m = max(len(a), len(b))
        out = [Fraction(0)] * m
        for i, v in enumerate(a):
            out[i] += v
        for i, v in enumerate(b):
            out[i] -= v
        return p_trim(out)

    _require(p_eval(p11, z_lo) * p_eval(p11, z_hi) < 0, "P_11 lacks sign change on z_bracket")

    polys = [
        ([Fraction(s) for s in pair[0]], [Fraction(s) for s in pair[1]])
        for pair in ca["core_eisenstein_polys"]
    ]
    _require(len(polys) == 10, "Expected 10 core vertices")

    for i, j in ca["unit_edges"]:
        du = p_sub(polys[i][0], polys[j][0])
        dv = p_sub(polys[i][1], polys[j][1])
        t1 = p_mul(du, du)
        t2 = p_mul(du, dv)
        t3 = p_mul(dv, dv)
        mlen = max(len(t1), len(t2), len(t3), 1)
        s = [Fraction(0)] * mlen
        for arr in (t1, t2, t3):
            for idx, v in enumerate(arr):
                s[idx] += v
        s[0] -= Fraction(1)
        _require(p_rem(s, p11) == [], f"Unit edge ({i},{j}) failed mod P_11")

    for i, j in ca["diam_edges"]:
        du = p_sub(polys[i][0], polys[j][0])
        dv = p_sub(polys[i][1], polys[j][1])
        t1 = p_mul(du, du)
        t2 = p_mul(du, dv)
        t3 = p_mul(dv, dv)
        mlen = max(len(t1), len(t2), len(t3), 2)
        s = [Fraction(0)] * mlen
        for arr in (t1, t2, t3):
            for idx, v in enumerate(arr):
                s[idx] += v
        s[1] -= Fraction(1)
        _require(p_rem(s, p11) == [], f"Diam edge ({i},{j}) failed mod P_11")

    return {
        "present": True,
        "frozen_cert_gz_sha256": gz_sha,
        "L_11": EXPECTED_N11_L11,
        "active_edges_exact_mod_P11": {
            "unit": len(ca["unit_edges"]),
            "diam": len(ca["diam_edges"]),
        },
        "verified": True,
    }


def run_benchmark1_grid_b_calibration(
    repo_root: Path, guard: BudgetGuard
) -> tuple[dict[str, Any], dict[str, Any]]:
    guard.check("benchmark1_start")
    l12_info = verify_exact_L12()
    # Grid B compatibility graph is sharp-invariant on 1/D^2 in (113/1024, 65/256]
    l_by_n = {
        9: 170565603220361,
        10: 145965706268154,
        11: EXPECTED_N11_L11,
        12: EXPECTED_N12_L12,
    }
    grid_results: dict[str, Any] = {}
    n12_bundle: dict[str, Any] = {}
    all_pass = True

    for n in (9, 10, 11, 12):
        guard.check(f"grid_b_n{n}")
        k_free = n - 2
        res = enumerate_grid_b_v4_exact(k_free, l_by_n[n], collect_roots=(n == 12))
        exp = EXPECTED_GRID_B_STATS[n]
        matched = (
            res["valid_cells"] == 28
            and res["incompat_pairs"] == 54
            and res["total_cliques"] == exp["total_cliques"]
            and res["v4_canon_roots"] == exp["v4_canon_roots"]
            and res["legacy_canon_roots"] == exp["legacy_canon_roots"]
            and res["legacy_even_k_dupes"] == exp["legacy_even_k_dupes"]
            and res["orbit_sizes"] == exp["orbit_sizes"]
            and res["burnside_verified"]
        )
        all_pass = all_pass and matched
        if n == 12:
            n12_bundle = {
                "roots": res.pop("_roots"),
                "cells": res.pop("_cells"),
                "pool": res.pop("_pool"),
                "ends": res.pop("_ends"),
                "L_12": EXPECTED_N12_L12,
            }
        res["matches_expected_c051"] = matched
        grid_results[f"n{n}"] = res

    n11_alg = verify_n11_core_algebra_readonly(repo_root)
    if n11_alg["present"] and not n11_alg["verified"]:
        all_pass = False

    summary = {
        "all_checks_pass": all_pass,
        "L_12_exact_check": l12_info,
        "grid_b_v4_enumeration": grid_results,
        "n11_frozen_core_algebra_readonly": n11_alg,
    }
    return summary, n12_bundle


# ---------------------------------------------------------------------------
# 4. Deterministic Shards & Hardened Atomic Checkpoint/Resume (Blocker 6 Fix)
# ---------------------------------------------------------------------------

def _hash_root_slice(roots: list[tuple[int, ...]], start_idx: int, end_idx: int, lo: int) -> str:
    h = hashlib.sha256()
    h.update(f"grid_b_4x8_ymax_7_8_n12|L={lo}|start={start_idx}|end={end_idx}\n".encode("utf-8"))
    for idx in range(start_idx, end_idx):
        h.update((",".join(str(v) for v in roots[idx]) + "\n").encode("utf-8"))
    return h.hexdigest()


def _init_rolling_digest(start_idx: int, end_idx: int, input_roots_sha: str) -> str:
    return sha256_bytes(f"init:{start_idx}:{end_idx}:{input_roots_sha}".encode("utf-8"))


def _build_checkpoint_record(
    start_idx: int,
    end_idx: int,
    next_idx: int,
    pruned: int,
    survived: int,
    rolling_digest: str,
    input_roots_sha: str,
    lo: int,
    cumulative_wall_sec: float = 0.0,
    cumulative_estimated_cu: float | None = None,
    unrated_wall_sec: float = 0.0,
) -> dict[str, Any]:
    payload = {
        "schema_version": CHECKPOINT_SCHEMA_VERSION,
        "grid_id": "grid_b_4x8_ymax_7_8_n12",
        "L_12": lo,
        "start_idx": start_idx,
        "end_idx": end_idx,
        "next_idx": next_idx,
        "pruned": pruned,
        "survived": survived,
        "input_roots_sha256": input_roots_sha,
        "rolling_digest_sha256": rolling_digest,
        "cumulative_wall_sec": round(float(cumulative_wall_sec), 6),
        "unrated_wall_sec": round(float(unrated_wall_sec), 6),
        "cumulative_estimated_cu": (
            round(float(cumulative_estimated_cu), 6)
            if cumulative_estimated_cu is not None
            else None
        ),
    }
    payload_sha = sha256_bytes(canonical_json_bytes(payload))
    record = dict(payload)
    record["checkpoint_payload_sha256"] = payload_sha
    return record


def load_and_validate_checkpoint(
    ckpt_path: Path,
    expected_start: int,
    expected_end: int,
    expected_input_roots_sha: str,
    expected_lo: int,
) -> dict[str, Any]:
    """Strictly validates checkpoint schema, input binding, invariants, and self-hash."""
    _require(ckpt_path.exists() and ckpt_path.stat().st_size > 0, f"Checkpoint missing or empty: {ckpt_path}")
    try:
        raw = json.loads(ckpt_path.read_text(encoding="utf-8"))
    except Exception as exc:
        raise VerificationError(f"Checkpoint JSON parse failed: {exc}") from exc
    _require(isinstance(raw, dict), "Checkpoint JSON must be an object")
    _require(
        raw.get("schema_version") == CHECKPOINT_SCHEMA_VERSION,
        f"Checkpoint schema mismatch: {raw.get('schema_version')}",
    )
    _require(raw.get("grid_id") == "grid_b_4x8_ymax_7_8_n12", "Checkpoint grid_id mismatch")
    _require(
        _is_strict_int(raw.get("L_12")) and raw["L_12"] == expected_lo,
        "Checkpoint L_12 mismatch",
    )
    for k in ("start_idx", "end_idx", "next_idx", "pruned", "survived"):
        _require(_is_strict_int(raw.get(k)), f"Checkpoint field {k} must be literal int")

    c_wall = raw.get("cumulative_wall_sec")
    _require(
        isinstance(c_wall, (int, float)) and not isinstance(c_wall, bool) and math.isfinite(c_wall) and c_wall >= 0.0,
        "Checkpoint cumulative_wall_sec must be finite >= 0",
    )
    c_unrated = raw.get("unrated_wall_sec")
    _require(
        isinstance(c_unrated, (int, float)) and not isinstance(c_unrated, bool) and math.isfinite(c_unrated) and 0.0 <= c_unrated <= float(c_wall) + 1e-6,
        "Checkpoint unrated_wall_sec must be finite in [0, cumulative_wall_sec]",
    )
    c_cu = raw.get("cumulative_estimated_cu")
    _require(
        c_cu is None
        or (isinstance(c_cu, (int, float)) and not isinstance(c_cu, bool) and math.isfinite(c_cu) and c_cu >= 0.0),
        "Checkpoint cumulative_estimated_cu must be null or finite >= 0",
    )

    start_idx = raw["start_idx"]
    end_idx = raw["end_idx"]
    next_idx = raw["next_idx"]
    pruned = raw["pruned"]
    survived = raw["survived"]

    _require(start_idx == expected_start and end_idx == expected_end, "Checkpoint range mismatch")
    _require(start_idx <= next_idx <= end_idx, "Checkpoint cursor out of bounds")
    _require(pruned >= 0 and survived >= 0, "Checkpoint negative counters")
    _require(
        pruned + survived == next_idx - start_idx,
        f"Checkpoint counter inconsistency: {pruned} + {survived} != {next_idx - start_idx}",
    )
    _require(
        raw.get("input_roots_sha256") == expected_input_roots_sha,
        "Checkpoint input_roots_sha256 mismatch (immutable input binding failed)",
    )
    rolling = raw.get("rolling_digest_sha256")
    _require(_is_hex64(rolling), "Checkpoint rolling_digest_sha256 must be 64-char hex")
    if next_idx == start_idx:
        _require(
            rolling == _init_rolling_digest(start_idx, end_idx, expected_input_roots_sha),
            "Checkpoint initial rolling digest mismatch",
        )

    recorded_sha = raw.get("checkpoint_payload_sha256")
    _require(_is_hex64(recorded_sha), "Checkpoint payload hash must be 64-char hex")
    payload = {k: v for k, v in raw.items() if k != "checkpoint_payload_sha256"}
    recomputed_sha = sha256_bytes(canonical_json_bytes(payload))
    _require(recorded_sha == recomputed_sha, "Checkpoint payload SHA-256 tamper detected")
    return raw


def run_exact_d0_shard(
    n12_bundle: dict[str, Any],
    start_idx: int,
    end_idx: int,
    guard: BudgetGuard,
    ckpt_path: Path | None = None,
    checkpoint_every: int = 250,
    stop_after: int | None = None,
    verify_prefix_on_resume: bool = False,
) -> dict[str, Any]:
    """
    Runs exact depth-0 integer interval propagation over n=12 Grid B V_4 roots
    in [start_idx, end_idx), supporting immutable-input-bound atomic checkpoints.
    """
    roots = n12_bundle["roots"]
    cells = n12_bundle["cells"]
    pool = n12_bundle["pool"]
    ends = n12_bundle["ends"]
    lo = n12_bundle["L_12"]

    input_roots_sha = _hash_root_slice(roots, start_idx, end_idx, lo)
    init_digest = _init_rolling_digest(start_idx, end_idx, input_roots_sha)

    cursor = start_idx
    pruned = 0
    survived = 0
    rolling_digest = init_digest
    resumed_from_idx: int | None = None
    prefix_verified = False

    def step_item(idx: int, cur_digest: str) -> tuple[bool, str]:
        rt = roots[idx]
        boxes = list(ends) + [cells[pool[v]] for v in rt]
        out = propagate_exact_int(boxes, lo, U2)
        if out is None:
            rec = f"{idx}:P"
            return True, sha256_bytes(f"{cur_digest}\n{rec}".encode("utf-8"))
        flat = ",".join(f"{b[0][0]}:{b[0][1]}:{b[1][0]}:{b[1][1]}" for b in out)
        rec = f"{idx}:S:{flat}"
        return False, sha256_bytes(f"{cur_digest}\n{rec}".encode("utf-8"))

    if ckpt_path is not None and ckpt_path.exists():
        state = load_and_validate_checkpoint(
            ckpt_path, start_idx, end_idx, input_roots_sha, lo
        )
        cursor = state["next_idx"]
        pruned = state["pruned"]
        survived = state["survived"]
        rolling_digest = state["rolling_digest_sha256"]
        resumed_from_idx = cursor
        # Prior usage was already loaded at process startup (before telemetry); never double-count!

        if verify_prefix_on_resume and cursor > start_idx:
            # Independent exact prefix replay catches even fully forged checkpoints!
            chk_pruned = 0
            chk_survived = 0
            chk_digest = init_digest
            for idx in range(start_idx, cursor):
                is_p, chk_digest = step_item(idx, chk_digest)
                if is_p:
                    chk_pruned += 1
                else:
                    chk_survived += 1
            _require(
                chk_pruned == pruned and chk_survived == survived and chk_digest == rolling_digest,
                "Checkpoint prefix replay verification failed (forged state detected)",
            )
            prefix_verified = True

    processed_now = 0
    while cursor < end_idx:
        if stop_after is not None and processed_now >= stop_after:
            break
        if processed_now % 50 == 0:
            guard.check("shard_d0_loop")
        is_p, rolling_digest = step_item(cursor, rolling_digest)
        if is_p:
            pruned += 1
        else:
            survived += 1
        cursor += 1
        processed_now += 1

        is_boundary = (
            (cursor == end_idx)
            or (processed_now % checkpoint_every == 0)
            or (stop_after is not None and processed_now == stop_after)
        )
        if is_boundary and ckpt_path is not None:
            guard.check("before_checkpoint_write")
            snap_w, snap_c, snap_u = guard.snapshot()
            atomic_write_json(
                ckpt_path,
                _build_checkpoint_record(
                    start_idx,
                    end_idx,
                    cursor,
                    pruned,
                    survived,
                    rolling_digest,
                    input_roots_sha,
                    lo,
                    cumulative_wall_sec=snap_w,
                    cumulative_estimated_cu=snap_c,
                    unrated_wall_sec=snap_u,
                ),
            )

    # Ensure even empty or already-complete runs persist a valid checkpoint record if absent
    if ckpt_path is not None and not ckpt_path.exists():
        guard.check("before_empty_checkpoint_write")
        snap_w, snap_c, snap_u = guard.snapshot()
        atomic_write_json(
            ckpt_path,
            _build_checkpoint_record(
                start_idx,
                end_idx,
                cursor,
                pruned,
                survived,
                rolling_digest,
                input_roots_sha,
                lo,
                cumulative_wall_sec=snap_w,
                cumulative_estimated_cu=snap_c,
                unrated_wall_sec=snap_u,
            ),
        )

    return {
        "start_idx": start_idx,
        "end_idx": end_idx,
        "next_idx": cursor,
        "completed": cursor == end_idx,
        "resumed_from_idx": resumed_from_idx,
        "prefix_verified_on_resume": prefix_verified,
        "processed_this_invocation": processed_now,
        "processed_total": cursor - start_idx,
        "d0_interval_pruned": pruned,
        "d0_survived": survived,
        "input_roots_sha256": input_roots_sha,
        "output_digest_sha256": rolling_digest,
    }


def run_shard_and_resume_test(
    n12_bundle: dict[str, Any],
    checkpoint_dir: Path,
    shard_id: int,
    num_shards: int,
    mode: str,
    test_resume: bool,
    fresh: bool,
    verify_checkpoint_prefix: bool,
    guard: BudgetGuard,
) -> tuple[dict[str, Any], list[Path]]:
    guard.check("shard_start")
    total_roots = len(n12_bundle["roots"])
    shard_start, shard_end = compute_shard_range(total_roots, shard_id, num_shards)

    # Bounded prefix in smoke/full benchmark0 mode (explicitly labeled as bounded prefix!)
    active_limit = 400 if mode == "smoke" else min(2000, shard_end - shard_start)
    run_end = min(shard_end, shard_start + active_limit)
    chunk_step = 100

    # Verify shard partition bijection over [0, total_roots)
    covered = 0
    prev_end = 0
    for sid in range(num_shards):
        s, e = compute_shard_range(total_roots, sid, num_shards)
        _require(s == prev_end, "Shard partition gap/overlap detected")
        covered += e - s
        prev_end = e
    _require(covered == total_roots, "Shard partition total mismatch")

    created_files: list[Path] = []
    ckpt_main = checkpoint_dir / f"shard_{shard_id}_of_{num_shards}.ckpt.json"
    if fresh and ckpt_main.exists():
        ckpt_main.unlink()

    t0 = time.perf_counter()
    main_run = run_exact_d0_shard(
        n12_bundle,
        shard_start,
        run_end,
        guard=guard,
        ckpt_path=ckpt_main,
        checkpoint_every=chunk_step,
        verify_prefix_on_resume=verify_checkpoint_prefix,
    )
    dt_main = time.perf_counter() - t0
    created_files.append(ckpt_main)

    resume_report: dict[str, Any] = {
        "tested": False,
        "skipped_reason": None,
        "parity_pass": None,
    }
    if test_resume:
        span = run_end - shard_start
        if span < 2:
            resume_report = {
                "tested": False,
                "skipped_reason": f"shard_span_lt_2 (span={span})",
                "parity_pass": None,
            }
        else:
            ckpt_res = checkpoint_dir / f"shard_{shard_id}_of_{num_shards}.resume_test.ckpt.json"
            if ckpt_res.exists():
                ckpt_res.unlink()
            # Intentionally unaligned to chunk_step to verify arbitrary-disconnect invariance.
            preempt_at = min(span - 1, max(1, (span // 2) + 17))
            if preempt_at % chunk_step == 0 and span > 2:
                preempt_at = preempt_at - 1 if preempt_at > 1 else preempt_at + 1

            part1 = run_exact_d0_shard(
                n12_bundle,
                shard_start,
                run_end,
                guard=guard,
                ckpt_path=ckpt_res,
                checkpoint_every=chunk_step,
                stop_after=preempt_at,
            )
            _require(not part1["completed"], "Preempted part1 unexpectedly completed")
            part2 = run_exact_d0_shard(
                n12_bundle,
                shard_start,
                run_end,
                guard=guard,
                ckpt_path=ckpt_res,
                checkpoint_every=chunk_step,
                stop_after=None,
                verify_prefix_on_resume=True,
            )
            _require(part2["completed"], "Resumed part2 did not complete")
            _require(part2["prefix_verified_on_resume"], "Resume prefix verification did not run")
            parity = (
                part2["d0_interval_pruned"] == main_run["d0_interval_pruned"]
                and part2["d0_survived"] == main_run["d0_survived"]
                and part2["output_digest_sha256"] == main_run["output_digest_sha256"]
            )
            _require(parity, "Atomic checkpoint/resume parity mismatch!")
            created_files.append(ckpt_res)
            resume_report = {
                "tested": True,
                "skipped_reason": None,
                "preempted_after_items": preempt_at,
                "unaligned_to_checkpoint_every": (preempt_at % chunk_step) != 0,
                "part1_next_idx": part1["next_idx"],
                "prefix_verified_on_resume": part2["prefix_verified_on_resume"],
                "resumed_digest_sha256": part2["output_digest_sha256"],
                "baseline_digest_sha256": main_run["output_digest_sha256"],
                "parity_pass": parity,
            }

    return (
        {
            "n12_total_v4_roots": total_roots,
            "full_shard_range": [shard_start, shard_end],
            "executed_bounded_prefix": [shard_start, run_end],
            "is_full_shard_coverage": run_end == shard_end,
            "partition_bijection_verified": True,
            "main_run": main_run,
            "elapsed_sec": round(dt_main, 4),
            "resume_self_test": resume_report,
        },
        created_files,
    )


# ---------------------------------------------------------------------------
# 5. Layer-0 -> Layer-1 Mini Primal Skeleton & Independently Replayable Witness
# ---------------------------------------------------------------------------

def verify_primal_witness_exact_int(int_coords: list[list[int]] | list[tuple[int, int]]) -> dict[str, Any]:
    """
    LAYER 1 EXACT CHECKER (ZERO FLOATS, SAFE UNDER -O):
    Validates strict literal `int` coordinates p_i = (X_i, Y_i) in Z^2 and computes
    exact min_d2 = min_{i < j} ||p_i - p_j||^2 and max_d2 = max_{i < j} ||p_i - p_j||^2.
    Certifies D(n)^2 <= max_d2 / min_d2 with zero floating-point trust.
    """
    _require(isinstance(int_coords, list) and len(int_coords) >= 2, "Need >= 2 coordinate pairs")
    n = len(int_coords)
    for idx, pair in enumerate(int_coords):
        _require(
            isinstance(pair, (list, tuple))
            and len(pair) == 2
            and _is_strict_int(pair[0])
            and _is_strict_int(pair[1]),
            f"Coordinate {idx} must be a pair of literal ints",
        )

    min_d2: int | None = None
    max_d2 = 0
    for i in range(n):
        xi, yi = int_coords[i][0], int_coords[i][1]
        for j in range(i + 1, n):
            dx = xi - int_coords[j][0]
            dy = yi - int_coords[j][1]
            d2 = dx * dx + dy * dy
            if min_d2 is None or d2 < min_d2:
                min_d2 = d2
            if d2 > max_d2:
                max_d2 = d2
    _require(min_d2 is not None and min_d2 > 0, "Degenerate coincident points (min_d2 == 0)")
    assert min_d2 is not None  # type narrowing after non-removable _require
    scale = 10**12
    ub_12 = (max_d2 * scale + min_d2 - 1) // min_d2
    ratio = Fraction(max_d2, min_d2)
    return {
        "n": n,
        "min_d2_int": str(min_d2),
        "max_d2_int": str(max_d2),
        "exact_D2_upper_bound_decimal_ceil_1e12": f"{ub_12 // scale}.{ub_12 % scale:012d}",
        "exact_D2_float_display": round(float(ratio), 8),
        "layer1_exact_int_verified": True,
    }


def verify_checkpoint_file(
    ckpt_path: Path,
    mode: str,
    shard_id: int,
    num_shards: int,
    replay_prefix: bool = True,
    require_completed: bool = False,
) -> dict[str, Any]:
    """Standalone Layer-1 validator for a persisted shard checkpoint file."""
    verify_exact_L12()
    res12 = enumerate_grid_b_v4_exact(10, EXPECTED_N12_L12, collect_roots=True)
    roots = res12["_roots"]
    cells = res12["_cells"]
    pool = res12["_pool"]
    ends = res12["_ends"]
    shard_start, shard_end = compute_shard_range(len(roots), shard_id, num_shards)
    active_limit = 400 if mode == "smoke" else min(2000, shard_end - shard_start)
    run_end = min(shard_end, shard_start + active_limit)
    expected_sha = _hash_root_slice(roots, shard_start, run_end, EXPECTED_N12_L12)
    state = load_and_validate_checkpoint(
        ckpt_path, shard_start, run_end, expected_sha, EXPECTED_N12_L12
    )
    is_completed = state["next_idx"] == state["end_idx"]
    if require_completed:
        _require(
            is_completed,
            f"Checkpoint is incomplete: next_idx={state['next_idx']} < end_idx={state['end_idx']}",
        )
    if replay_prefix and state["next_idx"] > shard_start:
        chk_p = 0
        chk_s = 0
        chk_d = _init_rolling_digest(shard_start, run_end, expected_sha)
        for idx in range(shard_start, state["next_idx"]):
            boxes = list(ends) + [cells[pool[v]] for v in roots[idx]]
            out = propagate_exact_int(boxes, EXPECTED_N12_L12, U2)
            if out is None:
                chk_p += 1
                rec = f"{idx}:P"
            else:
                chk_s += 1
                flat = ",".join(f"{b[0][0]}:{b[0][1]}:{b[1][0]}:{b[1][1]}" for b in out)
                rec = f"{idx}:S:{flat}"
            chk_d = sha256_bytes(f"{chk_d}\n{rec}".encode("utf-8"))
        _require(
            chk_p == state["pruned"]
            and chk_s == state["survived"]
            and chk_d == state["rolling_digest_sha256"],
            "Standalone checkpoint prefix replay failed",
        )
    return {
        "status": "PASS",
        "checkpoint": str(ckpt_path),
        "start_idx": state["start_idx"],
        "end_idx": state["end_idx"],
        "next_idx": state["next_idx"],
        "completed": is_completed,
        "rolling_digest_sha256": state["rolling_digest_sha256"],
        "cumulative_wall_sec": state["cumulative_wall_sec"],
        "unrated_wall_sec": state["unrated_wall_sec"],
        "cumulative_estimated_cu": state["cumulative_estimated_cu"],
        "prefix_replayed": replay_prefix,
    }


def verify_witness_file(witness_path: Path) -> dict[str, Any]:
    """Standalone Layer-1 verifier for exported `primal_witnesses.json`."""
    _require(witness_path.exists() and witness_path.stat().st_size > 0, "Witness file missing or empty")
    data = json.loads(witness_path.read_text(encoding="utf-8"))
    _require(
        isinstance(data, dict) and data.get("schema_version") == WITNESS_SCHEMA_VERSION,
        "Witness file schema mismatch",
    )
    witnesses = data.get("witnesses")
    _require(isinstance(witnesses, dict) and len(witnesses) > 0, "Witness map must be non-empty")
    replayed: dict[str, Any] = {}
    for key, rec in witnesses.items():
        _require(isinstance(rec, dict), f"Witness entry {key} must be an object")
        _require(_is_strict_int(rec.get("n")), f"{key}: stored n must be literal int")
        coords = rec.get("coords_int")
        checked = verify_primal_witness_exact_int(coords)
        _require(checked["n"] == rec["n"], f"{key}: stored n={rec['n']} != len(coords)={checked['n']}")
        _require(checked["min_d2_int"] == rec.get("min_d2_int"), f"{key}: min_d2_int mismatch")
        _require(checked["max_d2_int"] == rec.get("max_d2_int"), f"{key}: max_d2_int mismatch")
        _require(
            checked["exact_D2_upper_bound_decimal_ceil_1e12"]
            == rec.get("exact_D2_upper_bound_decimal_ceil_1e12"),
            f"{key}: exact ceiling mismatch",
        )
        replayed[key] = checked
    return {"status": "PASS", "verified_count": len(replayed), "replayed": replayed}


def run_primal_mini_skeleton(
    telemetry: dict[str, Any], mode: str, seed: int, guard: BudgetGuard
) -> tuple[dict[str, Any], dict[str, Any]]:
    """
    Demonstrates Layer-0 (untrusted float optimizer) -> Layer-1 (exact integer
    distance checker + full coordinate witness export). Explicitly tracks
    degenerate and non-finite replicas.
    """
    guard.check("primal_skeleton_start")
    sizes = [16] if mode == "smoke" else [16, 21, 22, 29]
    n_replicas = 16 if mode == "smoke" else (1024 if telemetry["gpu"]["backend"] == "torch_cuda" else 64)
    n_steps = 40 if mode == "smoke" else 120
    q_scale = 10**9
    per_n_summary: dict[str, Any] = {}
    per_n_witnesses: dict[str, Any] = {}

    if telemetry["gpu"]["backend"] == "torch_cuda":
        import torch  # type: ignore

        device = torch.device("cuda:0")
        torch.manual_seed(seed)
        backend_used = "torch_cuda_fp64"
        for n in sizes:
            guard.check(f"primal_cuda_n{n}")
            t0 = time.perf_counter()
            x = torch.randn((n_replicas, n, 2), device=device, dtype=torch.float64) * math.sqrt(n)
            lr = 0.04
            eye = torch.eye(n, device=device, dtype=torch.bool).unsqueeze(0)
            for step in range(n_steps):
                diff = x.unsqueeze(2) - x.unsqueeze(1)
                d2 = (diff * diff).sum(dim=-1)
                d2_safe = d2.masked_fill(eye, 1e9)
                viol = torch.clamp(1.0 - d2_safe, min=0.0)
                inv = torch.where(d2_safe < 1.0, -4.0 * viol, torch.zeros_like(d2_safe))
                max_d2_r = d2.view(n_replicas, -1).max(dim=-1).values.view(n_replicas, 1, 1)
                w_pull = torch.exp(12.0 * (d2 - max_d2_r)).masked_fill(eye, 0.0)
                w_pull = w_pull / (w_pull.sum(dim=(-1, -2), keepdim=True) + 1e-12)
                grad = ((inv + 0.5 * w_pull).unsqueeze(-1) * diff).sum(dim=2)
                x = x - (lr / (1.0 + 0.02 * step)) * grad
            torch.cuda.synchronize()
            finite_mask = torch.isfinite(x).view(n_replicas, -1).all(dim=-1)
            n_nonfinite = int((~finite_mask).sum().item())
            diff = x.unsqueeze(2) - x.unsqueeze(1)
            d2 = (diff * diff).sum(dim=-1)
            min_d2 = d2.masked_fill(eye, 1e18).view(n_replicas, -1).min(dim=-1).values
            max_d2 = d2.view(n_replicas, -1).max(dim=-1).values
            valid_mask = finite_mask & (min_d2 > 1e-12)
            n_degen = int((finite_mask & ~(min_d2 > 1e-12)).sum().item())
            _require(bool(valid_mask.any().item()), f"All {n_replicas} replicas degenerate/nonfinite at n={n}")
            ratios = torch.where(valid_mask, max_d2 / min_d2, torch.full_like(max_d2, float("inf")))
            best_idx = int(torch.argmin(ratios).item())
            best_pts = x[best_idx].detach().cpu().tolist()
            int_coords = [[int(round(px * q_scale)), int(round(py * q_scale))] for px, py in best_pts]
            cert = verify_primal_witness_exact_int(int_coords)
            cert.update(
                {
                    "elapsed_sec": round(time.perf_counter() - t0, 4),
                    "replicas": n_replicas,
                    "steps": n_steps,
                    "n_nonfinite_replicas": n_nonfinite,
                    "n_degenerate_replicas": n_degen,
                }
            )
            per_n_summary[f"n{n}"] = cert
            per_n_witnesses[f"n{n}"] = dict(cert, quantization_scale_Q=q_scale, coords_int=int_coords)
    else:
        rng = random.Random(seed)
        backend_used = "python_cpu_skeleton"
        for n in sizes:
            guard.check(f"primal_cpu_n{n}")
            t0 = time.perf_counter()
            best_ratio = float("inf")
            best_pts: list[tuple[float, float]] | None = None
            n_nonfinite = 0
            n_degen = 0
            for _ in range(n_replicas):
                pts = [
                    (
                        math.cos(2.0 * math.pi * k / n) * (1.2 + 0.1 * (k % 3)) + rng.uniform(-0.15, 0.15),
                        math.sin(2.0 * math.pi * k / n) * (1.2 + 0.1 * (k % 3)) + rng.uniform(-0.15, 0.15),
                    )
                    for k in range(n)
                ]
                for step in range(n_steps):
                    gx = [0.0] * n
                    gy = [0.0] * n
                    max_d2 = 0.0
                    far_pair = (0, 1)
                    for i in range(n):
                        xi, yi = pts[i]
                        for j in range(i + 1, n):
                            dx = xi - pts[j][0]
                            dy = yi - pts[j][1]
                            d2 = dx * dx + dy * dy
                            if d2 > max_d2:
                                max_d2 = d2
                                far_pair = (i, j)
                            if d2 < 1.0:
                                f = 1.5 * (1.0 - d2) / (math.sqrt(d2) + 1e-6)
                                gx[i] += f * dx
                                gy[i] += f * dy
                                gx[j] -= f * dx
                                gy[j] -= f * dy
                    fi, fj = far_pair
                    dx = pts[fi][0] - pts[fj][0]
                    dy = pts[fi][1] - pts[fj][1]
                    gx[fi] -= 0.12 * dx
                    gy[fi] -= 0.12 * dy
                    gx[fj] += 0.12 * dx
                    gy[fj] += 0.12 * dy
                    eta = 0.08 / (1.0 + 0.03 * step)
                    pts = [(pts[i][0] + eta * gx[i], pts[i][1] + eta * gy[i]) for i in range(n)]
                if not all(math.isfinite(px) and math.isfinite(py) for px, py in pts):
                    n_nonfinite += 1
                    continue
                min_d2 = min(
                    (pts[i][0] - pts[j][0]) ** 2 + (pts[i][1] - pts[j][1]) ** 2
                    for i in range(n)
                    for j in range(i + 1, n)
                )
                max_d2 = max(
                    (pts[i][0] - pts[j][0]) ** 2 + (pts[i][1] - pts[j][1]) ** 2
                    for i in range(n)
                    for j in range(i + 1, n)
                )
                if min_d2 <= 1e-12:
                    n_degen += 1
                    continue
                if (max_d2 / min_d2) < best_ratio:
                    best_ratio = max_d2 / min_d2
                    best_pts = pts
            _require(best_pts is not None, f"All {n_replicas} replicas degenerate/nonfinite at n={n}")
            assert best_pts is not None
            int_coords = [[int(round(px * q_scale)), int(round(py * q_scale))] for px, py in best_pts]
            cert = verify_primal_witness_exact_int(int_coords)
            cert.update(
                {
                    "elapsed_sec": round(time.perf_counter() - t0, 4),
                    "replicas": n_replicas,
                    "steps": n_steps,
                    "n_nonfinite_replicas": n_nonfinite,
                    "n_degenerate_replicas": n_degen,
                }
            )
            per_n_summary[f"n{n}"] = cert
            per_n_witnesses[f"n{n}"] = dict(cert, quantization_scale_Q=q_scale, coords_int=int_coords)

    summary = {
        "backend": backend_used,
        "quantization_scale_Q": q_scale,
        "witness_file": "primal_witnesses.json",
        "note": "Skeleton Layer-0->Layer-1 handoff verification only (NOT a competitive primal optimization run).",
        "results_by_n": per_n_summary,
    }
    witness_doc = {
        "schema_version": WITNESS_SCHEMA_VERSION,
        "backend": backend_used,
        "seed": seed,
        "quantization_scale_Q": q_scale,
        "witnesses": per_n_witnesses,
    }
    return summary, witness_doc


# ---------------------------------------------------------------------------
# Main CLI Entry Point
# ---------------------------------------------------------------------------

def _finite_nonneg_float(raw: str) -> float:
    try:
        v = float(raw)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(f"Invalid float: {raw}") from exc
    if not math.isfinite(v) or v < 0.0:
        raise argparse.ArgumentTypeError(f"Value must be finite and >= 0: {raw}")
    return v


def _finite_pos_float(raw: str) -> float:
    v = _finite_nonneg_float(raw)
    if v <= 0.0:
        raise argparse.ArgumentTypeError(f"Value must be > 0: {raw}")
    return v


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Project 103 Phase 0 / Benchmark 0 Colab & Local CPU Probe (v11)"
    )
    parser.add_argument("--mode", choices=["smoke", "full"], default="smoke")
    parser.add_argument("--checkpoint-dir", type=Path, default=None)
    parser.add_argument("--shard-id", type=int, default=0)
    parser.add_argument("--num-shards", type=int, default=1)
    parser.add_argument("--seed", type=int, default=103001)
    parser.add_argument("--test-resume", action="store_true")
    parser.add_argument(
        "--fresh",
        action="store_true",
        help="Explicitly discard existing shard checkpoint before running (default: resume).",
    )
    parser.add_argument(
        "--verify-checkpoint-prefix",
        action="store_true",
        help="Replay prefix [start_idx, next_idx) when resuming from an existing checkpoint.",
    )
    parser.add_argument(
        "--require-gpu",
        action="store_true",
        help="Fail closed (exit 1) if Torch CUDA GPU benchmarking does not execute.",
    )
    parser.add_argument(
        "--cu-per-hour",
        type=_finite_nonneg_float,
        default=None,
        help="Optional user-observed finite >=0 Colab CU rate/hr; omitted => null (no synthetic fill).",
    )
    parser.add_argument(
        "--max-wall-sec",
        type=_finite_pos_float,
        default=None,
        help="Hard wall-clock budget cap in seconds (fail closed if exceeded).",
    )
    parser.add_argument(
        "--max-cu",
        type=_finite_pos_float,
        default=None,
        help="Hard Compute-Unit cap (enforced when --cu-per-hour is supplied).",
    )
    parser.add_argument(
        "--verify-witnesses",
        type=Path,
        default=None,
        help="Standalone Layer-1 mode: independently replay a primal_witnesses.json file and exit.",
    )
    parser.add_argument(
        "--verify-checkpoint",
        type=Path,
        default=None,
        help="Standalone Layer-1 mode: validate and prefix-replay a shard checkpoint JSON and exit.",
    )
    parser.add_argument(
        "--require-completed",
        action="store_true",
        help="With --verify-checkpoint, fail closed unless next_idx == end_idx.",
    )
    args = parser.parse_args()

    if args.verify_witnesses is not None:
        try:
            res = verify_witness_file(args.verify_witnesses)
            print(json.dumps(res, indent=2, allow_nan=False))
            return 0
        except VerificationError as exc:
            print(json.dumps({"status": "VERIFICATION_FAILED", "error": str(exc)}, indent=2, allow_nan=False))
            return 1

    if args.verify_checkpoint is not None:
        try:
            res = verify_checkpoint_file(
                args.verify_checkpoint,
                args.mode,
                args.shard_id,
                args.num_shards,
                replay_prefix=True,
                require_completed=args.require_completed,
            )
            print(json.dumps(res, indent=2, allow_nan=False))
            return 0
        except VerificationError as exc:
            print(json.dumps({"status": "VERIFICATION_FAILED", "error": str(exc)}, indent=2, allow_nan=False))
            return 1

    if args.max_cu is not None and args.cu_per_hour is None:
        parser.error("--max-cu requires --cu-per-hour so CU limits are enforceable (without a rate, CU spend is [U])")

    if args.checkpoint_dir is None:
        parser.error("--checkpoint-dir is required unless --verify-witnesses or --verify-checkpoint is used")

    t_start = time.perf_counter()
    started_utc = utc_now_iso()
    guard = BudgetGuard(t_start, args.max_wall_sec, args.max_cu, args.cu_per_hour)
    repo_root = Path(__file__).resolve().parents[2]
    ckpt_dir = args.checkpoint_dir
    ckpt_dir.mkdir(parents=True, exist_ok=True)
    main_ckpt_path = ckpt_dir / f"shard_{args.shard_id}_of_{args.num_shards}.ckpt.json"

    invocation_number = 1
    ledger_loaded = False
    try:
        prior_wall, prior_cu, prior_unrated, prior_invocations = load_startup_budget_ledger(
            ckpt_dir, main_ckpt_path, args.fresh
        )
        ledger_loaded = True
        invocation_number = prior_invocations + 1
        guard.load_prior_usage(prior_wall, prior_cu, prior_unrated)
        # Two-phase crash-recovery lease + IN_FLIGHT ledger written BEFORE telemetry/compute
        # so SIGKILL at ANY point (early compute OR late receipt finalization) accrues usage!
        persist_inflight_lease(ckpt_dir, guard, invocation_number, "startup")
        persist_budget_ledger(ckpt_dir, guard, invocation_number, "IN_FLIGHT")
        guard.arm_os_timer()

        telemetry = collect_telemetry(args.seed, args.mode, args.shard_id, args.num_shards, guard)
        persist_inflight_lease(ckpt_dir, guard, invocation_number, "after_telemetry")
        persist_budget_ledger(ckpt_dir, guard, invocation_number, "IN_FLIGHT")
        bench0 = run_benchmark0_compute(telemetry, args.mode, guard)
        persist_inflight_lease(ckpt_dir, guard, invocation_number, "after_bench0")
        persist_budget_ledger(ckpt_dir, guard, invocation_number, "IN_FLIGHT")
        bench1, n12_bundle = run_benchmark1_grid_b_calibration(repo_root, guard)
        persist_inflight_lease(ckpt_dir, guard, invocation_number, "after_bench1")
        persist_budget_ledger(ckpt_dir, guard, invocation_number, "IN_FLIGHT")
        shard_res, shard_files = run_shard_and_resume_test(
            n12_bundle,
            ckpt_dir,
            args.shard_id,
            args.num_shards,
            args.mode,
            args.test_resume,
            args.fresh,
            args.verify_checkpoint_prefix,
            guard,
        )
        persist_inflight_lease(ckpt_dir, guard, invocation_number, "after_shard")
        persist_budget_ledger(ckpt_dir, guard, invocation_number, "IN_FLIGHT")
        primal_summary, witness_doc = run_primal_mini_skeleton(telemetry, args.mode, args.seed, guard)
        guard.check("before_write")
    except BudgetExceededError as exc:
        guard.disarm_os_timer()
        if ledger_loaded:
            persist_budget_ledger(ckpt_dir, guard, invocation_number, "BUDGET_EXCEEDED")
            clear_inflight_lease(ckpt_dir)
        print(json.dumps({"status": "BUDGET_EXCEEDED", "error": str(exc)}, indent=2, allow_nan=False))
        return 2
    except VerificationError as exc:
        guard.disarm_os_timer()
        if ledger_loaded:
            persist_budget_ledger(ckpt_dir, guard, invocation_number, "VERIFICATION_FAILED")
            clear_inflight_lease(ckpt_dir)
        print(json.dumps({"status": "VERIFICATION_FAILED", "error": str(exc)}, indent=2, allow_nan=False))
        return 1

    elapsed_total = time.perf_counter() - t_start
    finished_utc = utc_now_iso()
    estimated_cu = (
        round((elapsed_total / 3600.0) * args.cu_per_hour, 6)
        if args.cu_per_hour is not None
        else None
    )
    cumulative_cu_preview = (
        round(guard.cumulative_cu(), 6) if guard.cumulative_cu() is not None else None
    )

    # Complete, honest null/unknown enumeration across ALL telemetry, packages & benchmark metrics (I6.a, I6.c)
    unknown_fields: list[str] = []
    for fname, fval in (
        ("gpu_sku", telemetry["gpu"]["gpu_sku"]),
        ("vram_gib", telemetry["gpu"]["vram_gib"]),
        ("sm_count", telemetry["gpu"]["sm_count"]),
        ("compute_capability", telemetry["gpu"]["compute_capability"]),
        ("cuda_version", telemetry["gpu"]["cuda_version"]),
        ("driver_version", telemetry["gpu"]["driver_version"]),
        ("nvidia_smi_raw", telemetry["gpu"]["nvidia_smi_raw"]),
        ("tf32_disabled", bench0["tf32_disabled"]),
        ("matmul_precision", bench0["matmul_precision"]),
        ("gpu_fp32_gflops", bench0["gpu_fp32_gflops"]),
        ("gpu_fp64_gflops", bench0["gpu_fp64_gflops"]),
        ("gpu_fp64_to_fp32_ratio", bench0["gpu_fp64_to_fp32_ratio"]),
        ("gpu_sku_fp64_class", bench0["gpu_sku_fp64_class"]),
        ("pcie_h2d_4mib_gbps", bench0["pcie_h2d_4mib_gbps"]),
        ("pcie_d2h_4mib_gbps", bench0["pcie_d2h_4mib_gbps"]),
        ("pcie_h2d_16mib_gbps", bench0["pcie_h2d_16mib_gbps"]),
        ("pcie_d2h_16mib_gbps", bench0["pcie_d2h_16mib_gbps"]),
        ("pcie_wave_ms", bench0["pcie_wave_ms"]),
        ("gpu_pairwise_ms", bench0["gpu_pairwise_ms"]),
        ("gpu_peak_memory_mib", bench0["gpu_peak_memory_mib"]),
        ("estimated_cu", estimated_cu),
        ("cumulative_estimated_cu", cumulative_cu_preview),
    ):
        if fval is None:
            unknown_fields.append(fname)
    for mod_name, mod_ver in sorted(telemetry["packages"].items()):
        if mod_ver is None:
            unknown_fields.append(f"pkg_{mod_name}")
    if not bench1["n11_frozen_core_algebra_readonly"]["present"]:
        unknown_fields.append("n11_frozen_core_algebra_readonly")
    if args.test_resume and shard_res["resume_self_test"]["parity_pass"] is None:
        unknown_fields.append("resume_parity_pass")

    failure_reasons: list[str] = []
    if not bench1["all_checks_pass"]:
        failure_reasons.append("exact_geometry_check_failed")
    if args.require_gpu and not bench0["gpu_benchmarked"]:
        failure_reasons.append(
            f"gpu_required_but_not_benchmarked:{bench0['gpu_benchmark_skip_reason']}"
        )
    if args.test_resume and shard_res["resume_self_test"]["parity_pass"] is False:
        failure_reasons.append("resume_parity_failed")

    overall_pass = len(failure_reasons) == 0

    sealed_inputs: dict[str, str] = {
        "benchmark0_colab_probe.py": sha256_file(Path(__file__).resolve()),
    }
    for rel in (
        "research/seals/007-gpu-certified-geometry-phase0-v11.seal.json",
        "research/specs/007-gpu-certified-geometry-phase0.spec.md",
    ):
        cand = repo_root / rel
        if cand.exists():
            sealed_inputs[rel] = sha256_file(cand)

    try:
        guard.check("before_witness_write")
        witness_path = ckpt_dir / "primal_witnesses.json"
        witness_sha = atomic_write_json(witness_path, witness_doc)
        _ = verify_witness_file(witness_path)

        ledger_path, ledger_rec = persist_budget_ledger(
            ckpt_dir, guard, invocation_number, "PASS" if overall_pass else "FAIL"
        )
        # Keep two-phase crash lease active with the EXACT finalized ledger snapshot
        # until `run_receipt.sha256` commits on disk (covers SIGKILL during finalization)!
        invocation_final = ledger_rec["invocation_count"]
        cumulative_wall_final = ledger_rec["cumulative_wall_sec"]
        cumulative_cu_final = ledger_rec["cumulative_estimated_cu"]
        unrated_wall_final = ledger_rec["unrated_wall_sec"]
        if unrated_wall_final > 0.0 and "unrated_interval_cu" not in unknown_fields:
            unknown_fields.append("unrated_interval_cu")
        persist_inflight_lease(
            ckpt_dir,
            guard,
            invocation_final,
            "finalizing_bundle",
            cum_wall=cumulative_wall_final,
            cum_cu=cumulative_cu_final,
            unrated_wall=unrated_wall_final,
            hb_epoch=ledger_rec["last_heartbeat_epoch_sec"],
        )

        probe_report = {
            "schema_version": SCHEMA_VERSION,
            "status": "PASS" if overall_pass else "FAIL",
            "failure_reasons": failure_reasons,
            "require_gpu": args.require_gpu,
            "started_at_utc": started_utc,
            "finished_at_utc": finished_utc,
            "elapsed_total_sec": round(elapsed_total, 4),
            "cumulative_wall_sec": cumulative_wall_final,
            "unrated_wall_sec": unrated_wall_final,
            "invocation_count": invocation_final,
            "budget_caps": {
                "max_wall_sec": args.max_wall_sec,
                "max_cu": args.max_cu,
                "cu_per_hour": args.cu_per_hour,
            },
            "estimated_cu": estimated_cu,
            "cumulative_estimated_cu": cumulative_cu_final,
            "sealed_inputs_sha256": sealed_inputs,
            "telemetry": telemetry,
            "benchmark0_compute": bench0,
            "benchmark1_grid_b_calibration": bench1,
            "shard_and_checkpoint": shard_res,
            "primal_layer0_to_layer1_skeleton": primal_summary,
            "primal_witnesses_sha256": witness_sha,
            "n_unknown": len(unknown_fields),
            "unknown_fields": unknown_fields,
        }

        guard.check("before_report_write")
        report_path = ckpt_dir / "probe_report.json"
        report_sha = atomic_write_json(report_path, probe_report)

        run_artifact_paths = [report_path, witness_path, ledger_path, *shard_files]
        artifacts: dict[str, dict[str, Any]] = {}
        required_artifacts: list[str] = []
        for p in run_artifact_paths:
            artifacts[p.name] = {
                "bytes": p.stat().st_size,
                "sha256": sha256_file(p),
            }
            required_artifacts.append(p.name)

        manifest = {
            "schema_version": SCHEMA_VERSION,
            "status": "PASS" if overall_pass else "FAIL",
            "failure_reasons": failure_reasons,
            "created_at_utc": finished_utc,
            "git_sha": telemetry["git_sha"],
            "mode": args.mode,
            "require_gpu": args.require_gpu,
            "seed": args.seed,
            "shard_spec": telemetry["shard_spec"],
            "gpu_sku": telemetry["gpu"]["gpu_sku"],
            "gpu_benchmarked": bench0["gpu_benchmarked"],
            "invocation_count": invocation_final,
            "cumulative_wall_sec": cumulative_wall_final,
            "unrated_wall_sec": unrated_wall_final,
            "estimated_cu": estimated_cu,
            "cumulative_estimated_cu": cumulative_cu_final,
            "n_unknown": len(unknown_fields),
            "unknown_fields": unknown_fields,
            "all_exact_geometry_checks_pass": bench1["all_checks_pass"],
            "resume_parity_pass": shard_res["resume_self_test"]["parity_pass"],
            "sealed_inputs_sha256": sealed_inputs,
            "probe_report_sha256": report_sha,
            "primal_witnesses_sha256": witness_sha,
            "required_artifacts": required_artifacts,
            "artifacts": artifacts,
        }
        guard.check("before_manifest_write")
        manifest_path = ckpt_dir / "run_manifest.json"
        manifest_sha = atomic_write_json(manifest_path, manifest)

        receipt_lines = [
            f"{manifest_sha}  run_manifest.json",
            f"{report_sha}  probe_report.json",
            f"{witness_sha}  primal_witnesses.json",
            f"{artifacts[ledger_path.name]['sha256']}  {ledger_path.name}",
        ]
        for p in shard_files:
            receipt_lines.append(f"{artifacts[p.name]['sha256']}  {p.name}")
        guard.check("before_receipt_write")
        receipt_path = ckpt_dir / "run_receipt.sha256"
        receipt_sha = atomic_write_bytes(
            receipt_path, ("\n".join(receipt_lines) + "\n").encode("utf-8")
        )
        # Verify cap AFTER receipt commit & carry forward post-receipt + post-commit-write usage!
        guard.check("after_receipt_write")
        commit_path, _ = persist_committed_budget(ckpt_dir, guard, invocation_final, receipt_sha)
        guard.check("after_committed_budget")
        # Stamp kernel st_mtime strictly AFTER final budget check so write latency carries forward!
        os.utime(commit_path, None)
        # Commit point: disarm timer & clear crash lease strictly AFTER committed budget persists!
        guard.disarm_os_timer()
        clear_inflight_lease(ckpt_dir)
    except BudgetExceededError as exc:
        guard.disarm_os_timer()
        persist_budget_ledger(ckpt_dir, guard, invocation_number, "BUDGET_EXCEEDED")
        clear_inflight_lease(ckpt_dir)
        print(json.dumps({"status": "BUDGET_EXCEEDED", "error": str(exc)}, indent=2, allow_nan=False))
        return 2
    finally:
        guard.disarm_os_timer()

    print(
        json.dumps(
            {
                "status": "PASS" if overall_pass else "FAIL",
                "failure_reasons": failure_reasons,
                "mode": args.mode,
                "require_gpu": args.require_gpu,
                "gpu_benchmarked": bench0["gpu_benchmarked"],
                "gpu_sku": telemetry["gpu"]["gpu_sku"],
                "grid_b_v4_counts": {
                    k: v["v4_canon_roots"]
                    for k, v in bench1["grid_b_v4_enumeration"].items()
                },
                "resume_parity_pass": shard_res["resume_self_test"]["parity_pass"],
                "n_unknown": len(unknown_fields),
                "elapsed_total_sec": round(elapsed_total, 4),
                "manifest_sha256": manifest_sha,
                "receipt_sha256": receipt_sha,
            },
            indent=2,
            allow_nan=False,
        )
    )
    return 0 if overall_pass else 1


if __name__ == "__main__":
    raise SystemExit(main())
