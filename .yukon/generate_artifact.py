#!/usr/bin/env python3
"""Generate the Lean module for the delivered RISC-V program."""

import argparse
import os
from pathlib import Path
import tempfile

from artifact import load_artifact, placeholder_artifact

ROOT = Path(__file__).resolve().parent.parent


def write_atomic(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as temporary:
        temporary.write(text)
    os.replace(temporary.name, path)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--programs", type=Path, default=ROOT / "submission/programs.json")
    parser.add_argument("--output", type=Path, default=ROOT / ".yukon/generated/RiscvArtifact.lean")
    parser.add_argument("--placeholder", action="store_true",
                        help="Generate only the trusted Docker setup fixture.")
    args = parser.parse_args()
    artifact = placeholder_artifact() if args.placeholder else load_artifact(args.programs)
    write_atomic(args.output, artifact.lean_source())
    print(f"Generated {args.output} (sha256={artifact.digest})")


if __name__ == "__main__":
    main()
