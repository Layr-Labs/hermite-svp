#!/usr/bin/env python3
"""Generate the delivered RISC-V image and select its source tree for a local Lake build."""

import argparse
import os
from pathlib import Path
import tempfile

from artifact import load_artifact, placeholder_artifact
from tracks import get_track

ROOT = Path(__file__).resolve().parent.parent


def local_lakefile(track, generated_dir):
    config = (ROOT / "lakefile.toml").read_text()
    config = config.replace('srcDir = "submission/dim-2"', f'srcDir = "{track.source}"')
    config = config.replace('srcDir = ".yukon/generated"', f'srcDir = "{generated_dir}"')
    if track.dimension != 2:
        config = config.replace('buildDir = ".lake/build"', f'buildDir = ".lake/build/{track.name}"')
    return config


def write_atomic(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as temporary:
        temporary.write(text)
    os.replace(temporary.name, path)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--track", default="dim-2", type=get_track, metavar="dim-N")
    parser.add_argument("--programs", type=Path)
    parser.add_argument("--output", type=Path, help="Write only the generated Lean module here.")
    parser.add_argument("--placeholder", action="store_true",
                        help="Generate only the trusted Docker setup fixture.")
    args = parser.parse_args()
    track = args.track
    programs = args.programs or ROOT / track.source / "programs.json"
    artifact = placeholder_artifact() if args.placeholder else load_artifact(programs)
    generated_dir = ".yukon/generated" if track.dimension == 2 else f"{track.state}/generated"
    output = args.output or ROOT / generated_dir / "RiscvArtifact.lean"
    write_atomic(output, artifact.lean_source())
    print(f"Generated {output} (sha256={artifact.digest})")
    if args.output is None:
        config = Path(track.state) / "lakefile.toml"
        write_atomic(ROOT / config, local_lakefile(track, generated_dir))
        print(f"Build with lake -f {config} build +RiscvMain:olean")


if __name__ == "__main__":
    main()
