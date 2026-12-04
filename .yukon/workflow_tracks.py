"""Resolve the dimension(s) to verify from a GitHub Actions event and its checked-out commit."""

import argparse
import json
import os
import re
import subprocess
import sys

from tracks import TRACKS, get_track


SOURCE_TRACKS = {track.source.encode(): track.name for track in TRACKS.values()}
BASELINE_PREFIX = "refs/heads/yukon/baseline/"
SUBMISSION_PREFIX = "refs/heads/submissions/"
REPRESENTATIVE = "dim-8"
MAX_MATRIX_JOBS = 256


def git(*arguments):
    return subprocess.check_output(["git", *arguments])


def require_sha(value):
    if not re.fullmatch(r"[0-9a-f]{40}", value):
        raise ValueError("An exact GitHub commit SHA is required.")
    return value


def require_checkout(expected):
    if git("rev-parse", "HEAD").decode().strip() != require_sha(expected):
        raise ValueError("The checkout must match the event's head commit.")


def changed_tracks(base, head):
    changes = git("diff", "--no-ext-diff", "--no-textconv", "--no-renames",
                  "--name-only", "-z", base, head, "--")
    tracks = set()
    shared = False
    for path in changes.split(b"\0"):
        if not path:
            continue
        source = b"/".join(path.split(b"/", 2)[:2])
        if source in SOURCE_TRACKS:
            tracks.add(SOURCE_TRACKS[source])
        else:
            shared = True
    return tracks, shared


def dispatch(env):
    ref, head = env["GITHUB_REF"], env["GITHUB_SHA"]
    require_checkout(head)
    manual_track = env.get("INPUT_TRACK", "")
    if ref.startswith(BASELINE_PREFIX):
        parts = ref.removeprefix(BASELINE_PREFIX).split("/")
        if len(parts) != 2 or parts[0] != head or manual_track:
            raise ValueError("A Yukon baseline requires its pinned source SHA and track in the ref.")
        return get_track(parts[1]).name, True
    if ref.startswith(SUBMISSION_PREFIX):
        submission = ref.removeprefix(SUBMISSION_PREFIX)
        if not submission or "/" in submission or manual_track:
            raise ValueError("A Yukon submission requires its original ref and no track override.")
        ancestry = git("rev-list", "--parents", "-n", "1", head).decode().split()
        if len(ancestry) != 2:
            raise ValueError("A Yukon submission must have exactly one available parent.")
        tracks, shared = changed_tracks(ancestry[1], head)
        if len(tracks) != 1 or shared:
            raise ValueError("A Yukon submission must modify exactly one editable track.")
        return tracks.pop(), False
    if ref.startswith("refs/heads/yukon/") or not ref.startswith(("refs/heads/", "refs/tags/")):
        raise ValueError("Unexpected dispatch ref.")
    if not manual_track:
        raise ValueError("Select a dimension for manual benchmark dispatch.")
    return get_track(manual_track).name, False


def pr_tracks(env):
    if env["GITHUB_EVENT_NAME"] == "workflow_dispatch":
        require_checkout(env["GITHUB_SHA"])
        return [get_track(env.get("INPUT_TRACK") or REPRESENTATIVE).name]
    if env["GITHUB_EVENT_NAME"] != "pull_request":
        raise ValueError("Expected a pull_request or workflow_dispatch event.")
    base, head = require_sha(env["BASE_SHA"]), require_sha(env["HEAD_SHA"])
    require_checkout(head)
    # Only changes introduced by the PR belong to it, even if the target branch has moved.
    ancestor = git("merge-base", base, head).decode().strip()
    tracks, shared = changed_tracks(ancestor, head)
    if (not shared and len(tracks) == 1
            and env["HEAD_REPOSITORY"].casefold() == env["GITHUB_REPOSITORY"].casefold()
            and re.fullmatch(r"submissions/[^/]+", env["HEAD_REF"])):
        return []  # Yukon dispatches the official check for this single-track PR.
    if shared:
        tracks.add(REPRESENTATIVE)
    return sorted(tracks, key=lambda name: TRACKS[name].dimension)


def pr_batches(tracks):
    # GitHub limits a workflow matrix to 256 jobs. At 1,023 tracks each job checks at most four.
    size = max(1, (len(tracks) + MAX_MATRIX_JOBS - 1) // MAX_MATRIX_JOBS)
    return [{"tracks": ",".join(tracks[i:i + size])} for i in range(0, len(tracks), size)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("event", choices=("dispatch", "pr"))
    args = parser.parse_args()
    try:
        if args.event == "dispatch":
            track, baseline = dispatch(os.environ)
            outputs = {"track": track, "baseline": str(baseline).lower()}
        else:
            outputs = {"batches": json.dumps(pr_batches(pr_tracks(os.environ)), separators=(",", ":"))}
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as stream:
            for key, value in outputs.items():
                stream.write(f"{key}={value}\n")
    except (KeyError, ValueError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))


if __name__ == "__main__":
    main()
