"""Render the schema-v2 Pareto manifest for all supported cutoffs."""

import argparse
import json
from pathlib import Path

from tracks import TRACKS

MANIFEST = Path(__file__).resolve().parent.parent / "benchmark.json"


def manifest_track(track):
    return {
        "name": track.name,
        "description": (
            f"Certify Hermite-SVP in every dimension from 1 through {track.dimension} with at least 99% success "
            "on every eligible basis. Minimize worst-case cycles, space in bits and "
            "the length multiplier relative to the dimension-normalized determinant."
        ),
        "category": "lean",
        "mode": "pareto",
        "objectives": [{"name": name, "direction": "-"} for name in ("W", "S", "gamma")],
        "paretoPolicies": {"scoring": {"n": track.dimension}, "validity": {"n": track.dimension}},
        "editablePaths": [track.source],
        "setupCommand": ["bash", ".yukon/setup.sh", "--track", track.name],
        "benchmarkCommand": ["bash", ".yukon/run.sh", "--track", track.name],
        "scorePath": track.score,
        "maxSubmissionBytes": 32 * 1024 * 1024,
        "runner": {
            "provider": "github-actions",
            "workflow": "benchmark.yml",
            "scoreArtifactName": "hermite-svp-riscv-score",
            "maxConcurrentWorkflows": 1,
        },
    }


def render():
    # One record per line keeps individual track changes visible in a Git diff.
    rows = [json.dumps(manifest_track(track), separators=(",", ":")) for track in TRACKS.values()]
    return ('{\n  "schemaVersion": 2,\n  "name": "hermite-svp-pareto",\n  "tracks": [\n    '
            + ",\n    ".join(rows) + "\n  ]\n}\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Check the committed manifest.")
    content = render()
    if parser.parse_args().check:
        if MANIFEST.read_text() != content:
            raise SystemExit("Regenerate benchmark.json with python3 .yukon/generate_manifest.py.")
    else:
        MANIFEST.write_text(content)
