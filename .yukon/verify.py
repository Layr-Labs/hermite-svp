"""Bind delivered machine artifacts and track-specific cost claims to Lean proofs.

Adapted from the Gaussian-heuristic Docker verifier and commit.golf's program
artifact binding. Turing scores are rational asymptotic exponents; RISC-V scores
are integer worst-case cycle bounds. Both require independent kernel comparison.
"""

import argparse
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import platform
import re
import shutil
import stat
import subprocess
import sys
import tempfile
import urllib.request
import uuid

from artifact import load_artifact, read_regular_file, reject_json_constant, unique_json_object
from tracks import TRACKS, get_track

ROOT = Path(__file__).resolve().parent.parent
JUDGE_VERSION = "4.36.0"
JUDGE_SHA256 = "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb"
JUDGE = ROOT / f".yukon/tools/lean-{JUDGE_VERSION}-linux"
FIXED_FILES = (
    ".yukon/Dockerfile", ".yukon/verify.py", ".yukon/export.py",
    ".yukon/artifact.py", ".yukon/generate_artifact.py", ".yukon/export-primitives.txt",
    ".yukon/tracks.py",
    "lean-toolchain", "lakefile.toml", "lake-manifest.json",
    "benchmark.json", "LICENSE", "THIRD_PARTY_NOTICES.md",
    ".yukon/setup.sh", ".yukon/run.sh",
) + tuple(path for track in TRACKS.values() for path in (track.template, track.comparator))
TIMEOUT = 900
MAX_BOUND_COMPONENT = 10**18
MAX_CYCLE_BOUND = 2**48
MAX_SUBMISSION_BYTES = 32 * 1024 * 1024
MAX_SOURCE_FILES = 1000
def read_claim(path, track="turing"):
    """Read data only: the exact integers become fixed Lean definitions."""
    content = read_regular_file(path, 4096)
    claim = json.loads(content, object_pairs_hook=unique_json_object,
                       parse_constant=reject_json_constant)
    selected = get_track(track)
    expected = {"numerator", "denominator"} if selected.name == "turing" else {"cycles"}
    if type(claim) is not dict or set(claim) != expected:
        raise ValueError(f"{selected.source}/claim.json must contain only {sorted(expected)}.")
    for name, value in claim.items():
        minimum = 0 if name == "numerator" else 1
        maximum = MAX_CYCLE_BOUND if name == "cycles" else MAX_BOUND_COMPONENT
        if type(value) is not int or not minimum <= value <= maximum:
            raise ValueError(f"{name} must be an integer from {minimum} through {maximum}.")
    return claim


def specialize_reference(template, claim, track="turing"):
    """Change only the marked numeric literals in the immutable trusted template."""
    for name, marker, key in get_track(track).markers:
        pattern = rf"(?m)^(def {name} : (?:Nat|ℕ) := )[0-9]+( -- yukon:{marker})$"
        template, count = re.subn(
            pattern, lambda match: f"{match[1]}{claim[key]}{match[2]}", template,
        )
        if count != 1:
            raise ValueError(f"The trusted template must contain exactly one {marker} marker.")
    return template


def bound_score(claim, track="turing"):
    """Keep cycles exact and round exponents upward, never improving a proved bound."""
    if get_track(track).name == "riscv":
        # Every admitted cycle bound is represented exactly by a JSON number.
        return claim["cycles"]
    exact = Fraction(claim["numerator"], claim["denominator"])
    score = float(exact)
    if Fraction.from_float(score) < exact:
        score = math.nextafter(score, math.inf)
    return score


def file_sha256(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def source_files(surface, require_main=False, track="turing"):
    """Snapshot regular Lean files, the two input manifests, and an optional README."""
    surface = Path(surface)
    if surface.is_symlink() or not surface.is_dir():
        raise ValueError(f"Expected a real source directory: {surface}")
    files = []
    total = entries = 0
    for directory, dirs, names in os.walk(surface, followlinks=False):
        for name in dirs + names:
            entries += 1
            if entries > MAX_SOURCE_FILES:
                raise ValueError(f"Submission exceeds {MAX_SOURCE_FILES} entries.")
            path = Path(directory) / name
            mode = path.lstat().st_mode
            if stat.S_ISLNK(mode) or not (stat.S_ISDIR(mode) or stat.S_ISREG(mode)):
                raise ValueError(f"Only regular files and directories are permitted: {path}")
            if any(ord(character) < 32 for character in str(path)):
                raise ValueError(f"Control character in source path: {path!r}")
            if stat.S_ISREG(mode):
                metadata = require_main and path.parent == surface and path.name in {
                    "claim.json", "programs.json", "README.md",
                }
                if path.suffix != ".lean" and not metadata:
                    raise ValueError(f"Unexpected submission file: {path}")
                total += path.stat().st_size
                if total > MAX_SUBMISSION_BYTES:
                    raise ValueError("Submission exceeds 32 MiB.")
                files.append(path)
    if require_main:
        for name in (get_track(track).main + ".lean", "claim.json", "programs.json"):
            if not (surface / name).is_file():
                raise ValueError(f"The submission must contain {surface.name}/{name}.")
    return sorted(files)


def fixed_files():
    return ([ROOT / name for name in FIXED_FILES]
            + source_files(ROOT / "theorem") + source_files(ROOT / "tests"))


def check_submission(track="turing"):
    """Validate the selected source tree and data before starting any sandbox."""
    selected = get_track(track)
    source = ROOT / selected.source
    source_files(source, require_main=True, track=track)
    read_claim(source / "claim.json", track)
    delivered = load_artifact(source / "programs.json", track)
    return {"track": track, "submission_valid": True, "program_sha256": delivered.digest}


def fingerprint():
    digest = hashlib.sha256()
    for path in fixed_files():
        digest.update(str(path.relative_to(ROOT)).encode() + b"\0")
        digest.update(hashlib.sha256(path.read_bytes()).digest())
    return digest.hexdigest()


def judge_environment():
    return {"PATH": f"{JUDGE / 'bin'}:/usr/local/bin:/usr/bin:/bin",
            "LEAN_ABORT_ON_PANIC": "1", "LANG": "C.UTF-8"}


def prerequisites():
    if platform.system() != "Linux" or platform.machine() != "x86_64":
        raise RuntimeError("Official verification requires Linux x86_64, Docker and bubblewrap.")
    if os.getuid() == 0:
        raise RuntimeError("Use an unprivileged runner account with Docker access.")
    for tool in ("docker", "bwrap", "git", "zstd"):
        if shutil.which(tool, path=judge_environment()["PATH"]) is None:
            raise RuntimeError(f"Required runner tool is missing: {tool}")
    subprocess.run(
        ["bwrap", "--ro-bind", "/", "/", "--unshare-all", "--die-with-parent",
         "--new-session", "--", "/bin/true"],
        check=True, env=judge_environment(), timeout=30,
    )


def install_judge():
    if (JUDGE / "bin/lake").is_file():
        return
    JUDGE.parent.mkdir(parents=True, exist_ok=True)
    archive_name = f"lean-{JUDGE_VERSION}-linux.tar.zst"
    with tempfile.TemporaryDirectory(dir=JUDGE.parent) as temporary:
        archive = Path(temporary) / archive_name
        url = f"https://github.com/leanprover/lean4/releases/download/v{JUDGE_VERSION}/{archive_name}"
        with urllib.request.urlopen(url, timeout=60) as response, archive.open("wb") as output:
            shutil.copyfileobj(response, output)
        if file_sha256(archive) != JUDGE_SHA256:
            raise RuntimeError("Comparator toolchain checksum mismatch.")
        subprocess.run(["tar", "--zstd", "-xf", str(archive), "-C", temporary], check=True)
        os.replace(Path(temporary) / JUDGE.name, JUDGE)


def container(image, command, source=None, reference=None, artifact=None, build=None,
              writable_build=False, stdout=None, track="turing"):
    selected = get_track(track)
    name = f"hermite-verifier-{uuid.uuid4().hex}"
    args = [
        "docker", "run", "--name", name, "--rm", "--platform=linux/amd64",
        "--network=none", "--read-only",
        f"--user={os.getuid()}:{os.getgid()}", "--cap-drop=ALL",
        "--security-opt=no-new-privileges", "--pids-limit=1024",
        "--tmpfs=/tmp:rw,nosuid,nodev,mode=1777,size=1g",
        "--env=LEAN_ABORT_ON_PANIC=1", "--env=XDG_CACHE_HOME=/tmp/cache",
    ]
    if source is not None:
        args += ["--mount", f"type=bind,src={source},dst=/workspace/{selected.source},readonly"]
    if reference is not None:
        args += ["--mount",
                 f"type=bind,src={reference},dst=/workspace/{selected.reference_generated},readonly"]
    if artifact is not None:
        args += ["--mount", f"type=bind,src={artifact},dst=/workspace/{selected.generated},readonly"]
    if build is not None:
        suffix = "" if writable_build else ",readonly"
        args += ["--mount", f"type=bind,src={build},dst=/workspace/.lake/build{suffix}"]
    try:
        return subprocess.run(args + [image] + command, check=True, stdout=stdout, timeout=TIMEOUT)
    finally:
        # Killing the Docker client on timeout does not kill its container.
        subprocess.run(["docker", "rm", "--force", name], check=False,
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=30)


def setup(track="turing"):
    selected = get_track(track)
    check_submission(track)
    prerequisites()
    state_path = ROOT / selected.state / "image.json"
    state_path.parent.mkdir(parents=True, exist_ok=True)
    state_path.unlink(missing_ok=True)
    install_judge()
    with tempfile.TemporaryDirectory(prefix="hermite-verifier-image-") as temporary:
        context = Path(temporary)
        for source in fixed_files():
            destination = context / source.relative_to(ROOT)
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, destination)
        iid = context / "image-id"
        subprocess.run(
            ["docker", "build", "--platform=linux/amd64", "--iidfile", str(iid),
             "-f", str(context / ".yukon/Dockerfile"), str(context)], check=True,
        )
        image = iid.read_text().strip()
        container(image, ["lake", "--no-build", "build",
                          "+Mathlib:olean", "+Challenge:olean",
                          "+ContractTests:olean", "+RiscvMachineTests:olean",
                          *[f"+{item.reference}:olean" for item in TRACKS.values()]], track=track)
        state_path.write_text(json.dumps({
            "track": track, "image": image, "fingerprint": fingerprint(),
        }) + "\n")


def write_json_atomic(path, value):
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent,
                                     delete=False, prefix=f"{path.stem}-") as output:
        json.dump(value, output, indent=2)
        output.write("\n")
    os.replace(output.name, path)


def verify(track="turing"):
    selected = get_track(track)
    # A failed new attempt must never leave a previous acceptance or score.
    success_path = ROOT / selected.state / "accepted.json"
    success_path.unlink(missing_ok=True)
    (ROOT / selected.state / "score.json").unlink(missing_ok=True)
    check_submission(track)
    prerequisites()
    state = json.loads((ROOT / selected.state / "image.json").read_text())
    if state.get("track") != track:
        raise RuntimeError("Setup receipt belongs to a different track; rerun setup.")
    if state.get("fingerprint") != fingerprint():
        raise RuntimeError("Trusted inputs changed; rerun .yukon/setup.sh.")
    image = state.get("image", "")
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", image):
        raise RuntimeError("Setup must record an immutable Docker image ID.")
    source_files(ROOT / selected.source, require_main=True, track=track)
    with tempfile.TemporaryDirectory(prefix="hermite-submission-") as temporary:
        directory = Path(temporary)
        directory.chmod(0o755)
        source = directory / selected.source
        shutil.copytree(ROOT / selected.source, source, symlinks=True)
        sources = source_files(source, require_main=True, track=track)
        source_digest = hashlib.sha256()
        for path in sources:
            source_digest.update(str(path.relative_to(source)).encode() + b"\0")
            source_digest.update(hashlib.sha256(path.read_bytes()).digest())
            path.chmod(0o644)
        for path, _, _ in os.walk(source):
            Path(path).chmod(0o755)
        claim = read_claim(source / "claim.json", track)
        delivered = load_artifact(source / "programs.json", track)
        artifact_source = delivered.lean_source()
        artifact = directory / "artifact"
        artifact.mkdir()
        (artifact / f"{selected.artifact}.lean").write_text(artifact_source, encoding="utf-8")
        (artifact / f"{selected.artifact}.lean").chmod(0o444)
        # Only the immutable image supplies trusted theorem text. The reference
        # sees the generated table but never candidate Lean or candidate oleans.
        template = container(
            image, ["cat", f"/opt/{selected.reference}.lean.in"], stdout=subprocess.PIPE,
            track=track,
        ).stdout.decode("utf-8")
        reference_text = specialize_reference(template, claim, track)
        reference = directory / "reference"
        reference.mkdir()
        (reference / f"{selected.reference}.lean").write_text(reference_text)
        reference_build = directory / "reference-build"
        reference_build.mkdir()
        build = directory / "build"
        build.mkdir()
        challenge_export = directory / "challenge.export"
        solution_export = directory / "solution.export"
        container(image, ["lake", "build", f"+{selected.reference}:olean"], reference=reference,
                  artifact=artifact, build=reference_build, writable_build=True, track=track)
        with challenge_export.open("wb") as output:
            container(image, ["python3", "/opt/export.py", track, selected.reference],
                      reference=reference, artifact=artifact, build=reference_build,
                      stdout=output, track=track)
        container(image, ["lake", "build", f"+{selected.main}:olean"],
                  source=source, artifact=artifact, build=build, writable_build=True, track=track)
        with solution_export.open("wb") as output:
            container(image, ["python3", "/opt/export.py", track, selected.main],
                      source=source, artifact=artifact, build=build, stdout=output, track=track)
        judge_workdir = directory / "judge"
        judge_workdir.mkdir()
        subprocess.run(
            [str(JUDGE / "bin/lake"), "comparator", "--config", str(ROOT / selected.comparator),
             "--challenge-from-export", str(challenge_export),
             "--solution-from-export", str(solution_export)],
            cwd=judge_workdir, env=judge_environment(), check=True, timeout=TIMEOUT,
        )
        result = {
            "accepted": True, "track": track, "bound": claim,
            "source_sha256": source_digest.hexdigest(),
            "program_sha256": delivered.digest,
            "artifact_source_sha256": hashlib.sha256(artifact_source.encode()).hexdigest(),
            "trusted_sha256": state["fingerprint"],
            "reference_source_sha256": hashlib.sha256(reference_text.encode()).hexdigest(),
            "challenge_export_sha256": file_sha256(challenge_export),
            "solution_export_sha256": file_sha256(solution_export),
            "comparator_version": JUDGE_VERSION,
        }
        result.update({"program_states": delivered.states} if track == "turing" else {
            "program_bytes": delivered.byte_size,
        })
        write_json_atomic(success_path, result)
        return result


def benchmark(track="turing"):
    """Score only a fresh verification, never a saved acceptance receipt."""
    selected = get_track(track)
    receipt = verify(track)
    payload = {
        "score": bound_score(receipt["bound"], track),
        "metrics": {
            "correct": True,
            "track": track,
            "program_sha256": receipt["program_sha256"],
            "artifact_source_sha256": receipt["artifact_source_sha256"],
            "source_sha256": receipt["source_sha256"],
            "trusted_sha256": receipt["trusted_sha256"],
            "reference_source_sha256": receipt["reference_source_sha256"],
            "comparatorVersion": receipt["comparator_version"],
            "verification": "Lean Comparator: track certificate and delivered-program equality",
        },
    }
    payload["metrics"].update({
        "exponentNumerator": str(receipt["bound"]["numerator"]),
        "exponentDenominator": str(receipt["bound"]["denominator"]),
        "programStates": receipt["program_states"],
    } if track == "turing" else {
        "certifiedCycles": receipt["bound"]["cycles"],
        "programBytes": receipt["program_bytes"],
    })
    write_json_atomic(ROOT / selected.state / "score.json", payload)
    return payload


if __name__ == "__main__":
    try:
        parser = argparse.ArgumentParser()
        parser.add_argument("action", choices=("setup", "verify", "benchmark", "check-submission"))
        parser.add_argument("--track", choices=TRACKS, required=True)
        args = parser.parse_args()
        action = {"setup": setup, "verify": verify, "benchmark": benchmark,
                  "check-submission": check_submission}[args.action]
        result = action(args.track)
        if result is not None:
            print(json.dumps(result, indent=2))
    except (OSError, ValueError, KeyError, IndexError, RuntimeError,
            subprocess.SubprocessError) as error:
        print(f"Verification failed: {error}", file=sys.stderr)
        sys.exit(1)
