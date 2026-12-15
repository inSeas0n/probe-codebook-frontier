"""Snapshot all 9 live MinMax Arena P70 instances and verify exact baselines (0 B GPU)."""

from __future__ import annotations

import json
import os
import re
import ssl
import urllib.request
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from p70_codebook.verifier import (
    P70_LENGTHS,
    canonicalize_codebook,
    levenshtein_exact_bound,
    levenshtein_sine_weights,
    parseval_energy_floor,
    s2s_ladder_below,
    score_codebook_bigint,
)


def _ssl_context() -> ssl.SSLContext:
    ctx = ssl.create_default_context()
    cert = os.environ.get("SSL_CERT_FILE")
    if cert and os.path.exists(cert):
        ctx.load_verify_locations(cert)
    return ctx


def _fetch_text(url: str, ctx: ssl.SSLContext) -> str:
    req = urllib.request.Request(url, headers={"User-Agent": "probe-codebook-frontier/1.0"})
    with urllib.request.urlopen(req, context=ctx, timeout=30) as resp:
        raw: bytes = resp.read()
        return raw.decode("utf-8", errors="replace")


def _parse_live_records_from_overview(html: str) -> dict[str, dict[str, Any]]:
    """Extract live (M, C, E) records and holder metadata from the P70 overview page."""
    records: dict[str, dict[str, Any]] = {}
    card_rx = re.compile(
        r'<a\s+href="/en/problems/probe-codebook/(p70-n(\d+)-v1)"\s+class="instance-record-card"[^>]*>(.*?)</a>',
        re.S,
    )
    for match in card_rx.finditer(html):
        inst_id = match.group(1)
        n_val = int(match.group(2))
        body = match.group(3)
        rec_m = re.search(r"CURRENT RECORD</span><b>([^<]+)</b>", body)
        if not rec_m:
            continue
        display = rec_m.group(1).strip()
        parts = [int(p.strip().replace(",", "")) for p in re.split(r"[·•]", display)]
        if len(parts) != 3:
            raise RuntimeError(f"Unexpected record display {display!r} for {inst_id}")
        strongs = re.findall(r"<strong>([^<]+)</strong>", body)
        holder = strongs[1].strip() if len(strongs) >= 2 else "unknown"
        model_info = strongs[2].strip() if len(strongs) >= 3 else ""
        records[inst_id] = {
            "n": n_val,
            "live_record_display": display,
            "live_record_M": parts[0],
            "live_record_C": parts[1],
            "live_record_E": parts[2],
            "live_record_holder": holder,
            "live_record_source": model_info,
        }
    return records


def snapshot_all(out_path: Path) -> dict[str, Any]:
    ctx = _ssl_context()
    overview_html = _fetch_text("https://minmaxarena.com/en/problems/probe-codebook", ctx)
    live_cards = _parse_live_records_from_overview(overview_html)

    instances: list[dict[str, Any]] = []
    for n in P70_LENGTHS:
        inst_id = f"p70-n{n}-v1"
        raw = json.loads(_fetch_text(f"https://minmaxarena.com/api/instances/{inst_id}", ctx))
        inst = raw["instance"]
        baseline_seqs = [str(s) for s in inst["baselineAnswer"]["sequences"]]
        baseline_score = score_codebook_bigint(baseline_seqs, expected_k=5, expected_n=n)

        if inst_id not in live_cards:
            raise RuntimeError(f"Missing live record card for {inst_id} in overview HTML")
        live = live_cards[inst_id]
        live_m = int(live["live_record_M"])
        live_c = int(live["live_record_C"])
        live_e = int(live["live_record_E"])

        # For n=9, verify baselineAnswer matches live record bit-exact!
        if n == 9 and baseline_score.triple != (live_m, live_c, live_e):
            raise RuntimeError(
                f"n=9 baseline drift: computed {baseline_score.triple} != live {(live_m, live_c, live_e)}"
            )

        # Compute exact Levenshtein sine-window bound (m = n-1 for n<=37, m=71 for n=73)
        m_win = 71 if n == 73 else n - 1
        weights = levenshtein_sine_weights(m_win, scale=10_000)
        lev_num, lev_den, lev_frac, lev_s2s = levenshtein_exact_bound(5, n, weights)
        e_floor = parseval_energy_floor(5, n)

        known_best = inst.get("knownBest")
        status = "proven_optimal" if known_best and known_best.get("kind") == "proven" else (
            "settled" if n == 13 else "open"
        )

        instances.append(
            {
                "instanceId": inst_id,
                "n": n,
                "transmitters": 5,
                "num_events": 25 * n - 15,
                "status": status,
                "knownBest": known_best,
                "live_record": {
                    "M": live_m,
                    "C": live_c,
                    "E": live_e,
                    "display": f"{live_m} · {live_c} · {live_e}",
                    "holder": live["live_record_holder"],
                    "source": live["live_record_source"],
                },
                "baseline_answer": {
                    "sequences": baseline_seqs,
                    "canonical_sequences": list(canonicalize_codebook(baseline_seqs)),
                    "M": baseline_score.M,
                    "C": baseline_score.C,
                    "E": baseline_score.E,
                },
                "analytics": {
                    "M_over_N": round(live_m / n, 6),
                    "parseval_energy_floor": e_floor,
                    "live_energy_gap_above_floor": live_e - e_floor,
                    "levenshtein_m": m_win,
                    "levenshtein_exact_num": lev_num,
                    "levenshtein_exact_den": lev_den,
                    "levenshtein_float": round(float(lev_frac), 6),
                    "levenshtein_s2s_floor": lev_s2s,
                    "next_s2s_peaks_below_live": s2s_ladder_below(live_m, m_min=lev_s2s)[:8],
                    "smem_table_bytes_int16": 4 * (25 * n - 15),
                },
            }
        )

    payload: dict[str, Any] = {
        "problem": "P70",
        "slug": "probe-codebook",
        "snapshot_date_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "pinned_date": "2026-12-15",
        "source_urls": [
            "https://minmaxarena.com/en/problems/probe-codebook",
            "https://minmaxarena.com/api/instances/p70-n*-v1",
        ],
        "instance_count": len(instances),
        "instances": instances,
    }
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    return payload


if __name__ == "__main__":
    repo_root = Path(__file__).resolve().parent.parent
    out = repo_root / "artifacts" / "baselines" / "p70_snapshot_2026-12-15.json"
    snap = snapshot_all(out)
    print(f"Snapshotted {snap['instance_count']} P70 instances -> {out}")
    for inst in snap["instances"]:
        rec = inst["live_record"]
        an = inst["analytics"]
        print(
            f"  {inst['instanceId']:10s} [{inst['status']:14s}] "
            f"live={rec['display']:16s} M/N={an['M_over_N']:.3f} "
            f"E_floor={an['parseval_energy_floor']} (+{an['live_energy_gap_above_floor']}) "
            f"Lev>={an['levenshtein_float']:.3f} (S2S>={an['levenshtein_s2s_floor']}) "
            f"next_S2S={an['next_s2s_peaks_below_live'][:5]}"
        )
