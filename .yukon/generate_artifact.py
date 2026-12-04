#!/usr/bin/env python3
"""Prepare a selected track's delivered program module and local Lake configuration."""

import argparse
import os
from pathlib import Path
import tempfile

from artifact import load_artifact, placeholder_artifact
from tracks import DOCKER_TRACK, get_track

ROOT = Path(__file__).resolve().parent.parent


def local_lakefile(track):
    """The official container uses the static root config and private mounts.

    For a local build, Lake reads a TOML file under the selected track's state
    directory. It shares installed dependencies and isolates package outputs.
    """
    template = (ROOT / "lakefile.toml").read_text()
    config = template.replace(f'/{DOCKER_TRACK.name}"', f'/{track.name}"')
    if track != DOCKER_TRACK:
        config = config.replace('buildDir = ".lake/build"', f'buildDir = ".lake/build/{track.name}"')
    return config


def write_atomic(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent, delete=False) as temporary:
        temporary.write(text)
    os.replace(temporary.name, path)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--track", required=True, metavar="dim-N")
    parser.add_argument("--programs", type=Path)
    parser.add_argument("--output", type=Path, help="Write only the generated Lean module here.")
    parser.add_argument("--placeholder", action="store_true",
                        help="Generate only the trusted Docker setup fixture.")
    args = parser.parse_args()
    try:
        track = get_track(args.track)
    except ValueError as error:
        parser.error(str(error))
    programs = args.programs or ROOT / track.source / "programs.json"
    artifact = placeholder_artifact() if args.placeholder else load_artifact(programs)
    output = args.output or ROOT / track.generated / f"{track.artifact}.lean"
    write_atomic(output, artifact.lean_source(track.name))
    print(f"Generated {output} for {track.name}; sha256={artifact.digest}")
    if args.output is None:
        write_atomic(ROOT / track.state / "lakefile.toml", local_lakefile(track))
        print(f"Build with lake -f {track.state}/lakefile.toml build +{track.main}:olean")


if __name__ == "__main__":
    main()
