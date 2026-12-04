#!/usr/bin/env python3
"""Generate the same immutable program module used by official verification."""

import argparse
import os
from pathlib import Path
import tempfile

from artifact import load_artifact, placeholder_artifact
from tracks import RISCV, TRACKS, get_track

ROOT = Path(__file__).resolve().parent.parent


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--track", choices=TRACKS, default=RISCV.name)
    parser.add_argument("--programs", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--placeholder", action="store_true",
                        help="Generate only the trusted Docker setup fixture.")
    args = parser.parse_args()
    track = get_track(args.track)
    args.programs = args.programs or ROOT / track.source / "programs.json"
    args.output = args.output or ROOT / track.generated / f"{track.artifact}.lean"
    artifact = placeholder_artifact(track.name) if args.placeholder else load_artifact(
        args.programs, track.name,
    )
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=args.output.parent,
                                     delete=False, prefix=".artifact-") as temporary:
        temporary.write(artifact.lean_source())
    os.replace(temporary.name, args.output)
    print(f"Generated {args.output} for {track.name}; sha256={artifact.digest}")


if __name__ == "__main__":
    main()
