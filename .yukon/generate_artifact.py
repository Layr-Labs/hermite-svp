#!/usr/bin/env python3
"""Generate the same immutable program module used by official verification."""

import argparse
import os
from pathlib import Path
import tempfile

from artifact import load_artifact, placeholder_artifact

ROOT = Path(__file__).resolve().parent.parent


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--programs", type=Path, default=ROOT / "submission/programs.json")
    parser.add_argument("--output", type=Path,
                        default=ROOT / ".yukon/generated/Artifact.lean")
    parser.add_argument("--placeholder", action="store_true",
                        help="Generate only the trusted Docker setup fixture.")
    args = parser.parse_args()
    artifact = placeholder_artifact() if args.placeholder else load_artifact(args.programs)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=args.output.parent,
                                     delete=False, prefix=".artifact-") as temporary:
        temporary.write(artifact.lean_source())
    os.replace(temporary.name, args.output)
    print(f"Generated {args.output} from {artifact.states} states; sha256={artifact.digest}")


if __name__ == "__main__":
    main()
