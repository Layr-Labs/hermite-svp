"""Verify a RISC-V program's cycle, space and length guarantees through its dimension cutoff.

Adapted from the Gaussian-heuristic Docker verifier and commit.golf's program
artifact binding.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import errno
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
import uuid

from artifact import load_artifact, read_regular_file, reject_json_constant, unique_json_object
from tracks import get_track

ROOT = Path(__file__).resolve().parent.parent
JUDGE_VERSION = "4.36.0"
JUDGE_SHA256 = "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb"
JUDGE = ROOT / f".yukon/tools/lean-{JUDGE_VERSION}-linux"
TEMPLATE = ".yukon/RiscvReference.lean.in"
COMPARATOR = ".yukon/comparator-riscv.json"
IMAGE_PIN = ".yukon/verifier-image.json"
IMAGE_REPOSITORY = "ghcr.io/layr-labs/hermite-svp-verifier"
INPUT_LABEL = "org.yukon.hermite-svp.inputs"
FIXED_FILES = (
    ".yukon/Dockerfile", ".yukon/verify.py", ".yukon/tracks.py", ".yukon/export.py",
    ".yukon/artifact.py", ".yukon/generate_artifact.py", ".yukon/export-primitives.txt",
    "lean-toolchain", "lakefile.toml", "lake-manifest.json",
    "benchmark.json", "LICENSE", "THIRD_PARTY_NOTICES.md",
    ".yukon/setup.sh", ".yukon/run.sh", TEMPLATE, COMPARATOR,
)
TIMEOUT = 1800
MAX_CYCLE_BOUND = 2**256
MAX_SPACE_BOUND = 8 * 2**64 + 33 * 64 + 7
MAX_SUBMISSION_BYTES = 128 * 1024 * 1024
MAX_SOURCE_FILES = 5000
CANDIDATE_MOUNT = "submission/dim-2"
# Pinned Lean parser, elaborator and tactic diagnostics. I/O and toolchain
# errors can also carry a source position, so a position alone is insufficient.
LEAN_SOURCE_ERROR = re.compile(
    r"(?:unexpected (?:token|identifier|end of input|command)|unterminated (?:string|comment)|"
    r"(?:application )?type mismatch|function expected|invalid (?:field|argument|pattern|constructor)|"
    r"unknown (?:identifier|constant|namespace|tactic)|failed to synthesize|"
    r"unsolved goals|no goals to be solved|tactic(?: [`'][^`']+[`'])? failed|[`'][^`']+[`'] tactic failed|"
    r"omega could not prove the goal|linarith failed to find a contradiction|"
    r"(?:`d?simp`|simp_all) made no progress|failed to rewrite using equation theorems)\b",
    re.IGNORECASE,
)


class InvalidSubmission(ValueError):
    """A candidate rejection the judge can report as an invalid verdict."""


def read_claim(path):
    """Validate the five integers used as literals in the trusted Lean certificate."""
    content = read_regular_file(path, 4096)
    try:
        claim = json.loads(content, object_pairs_hook=unique_json_object,
                           parse_constant=reject_json_constant)
    except RecursionError as error:
        raise ValueError("claim.json nesting is too deep.") from error
    limits = {"n": (2, 1024), "W": (1, MAX_CYCLE_BOUND), "S": (1, MAX_SPACE_BOUND)}
    keys = [*limits, "gammaNumerator", "gammaDenominator"]
    if type(claim) is not dict or claim.keys() != set(keys):
        raise ValueError(f"claim.json must contain exactly {', '.join(keys)}.")
    for name, (low, high) in limits.items():
        if type(claim[name]) is not int or not low <= claim[name] <= high:
            raise ValueError(f"{name} must be an integer from {low} through {high}.")
    for name in ("gammaNumerator", "gammaDenominator"):
        if type(claim[name]) is not int or claim[name] < 1:
            raise ValueError(f"{name} must be a positive integer.")
    gamma_score(claim)  # Yukon requires a finite numeric Pareto coordinate.
    return claim


def specialize_reference(template, claim):
    """Bind the cutoff and every score coordinate to the trusted theorem."""
    for name, marker, key in (
        ("n", "dimension", "n"),
        ("cycleBound", "cycle-bound", "W"),
        ("spaceBound", "space-bound", "S"),
        ("gammaNumerator", "gamma-numerator", "gammaNumerator"),
        ("gammaDenominator", "gamma-denominator", "gammaDenominator"),
    ):
        pattern = rf"(?m)^(def {name} : Nat := )[0-9]+( -- yukon:{marker})$"
        template, count = re.subn(pattern, lambda m: f"{m[1]}{claim[key]}{m[2]}", template)
        if count != 1:
            raise ValueError(f"The trusted template must contain exactly one {marker} marker.")
    return template


def upper_binary64_score(exact, name):
    """Round a certified upper bound up to the nearest finite leaderboard value."""
    try:
        upper = float(exact)
    except OverflowError as error:
        raise ValueError(f"{name} exceeds Yukon's finite Pareto score range.") from error
    if upper < exact:
        upper = math.nextafter(upper, math.inf)
    if not math.isfinite(upper):
        raise ValueError(f"{name} exceeds Yukon's finite Pareto score range.")
    return upper


def gamma_score(claim):
    return upper_binary64_score(Fraction(claim["gammaNumerator"], claim["gammaDenominator"]), "gamma")


def pareto_scores(claim):
    cycles = int(upper_binary64_score(claim["W"], "W"))
    space = int(upper_binary64_score(claim["S"], "S"))
    return [cycles, space, gamma_score(claim)]


def evaluation_fields(track):
    """Both dispatched policies must select the same cutoff as the verifier."""
    raw = os.environ.get("YUKON_EVALUATION")
    if not raw:
        return {"scores": True, "validity": True}
    request = json.loads(raw, object_pairs_hook=unique_json_object,
                         parse_constant=reject_json_constant)
    if type(request) is not dict or request.get("admission") is not None or "retained_result" in request:
        raise ValueError("Unsupported Yukon evaluation policy or admission.")
    policies = request.get("policies")
    if (type(policies) is not dict or set(policies) != {"scoring", "validity"}
            or any(type(policy) is not dict or set(policy) != {"n"}
                   or type(policy["n"]) is not int or policy["n"] != track.dimension
                   for policy in policies.values())):
        raise ValueError(f"Yukon's scoring and validity policies must both select {track.name}.")
    fields = request.get("fields")
    if (type(fields) is not dict or set(fields) != {"scores", "validity"}
            or any(type(value) is not bool for value in fields.values()) or not any(fields.values())):
        raise ValueError("Yukon must request scores, validity or both.")
    return fields


def file_sha256(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def source_files(surface, require_main=False):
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
                    raise ValueError(f"Submission exceeds {MAX_SUBMISSION_BYTES // (1024 * 1024)} MiB.")
                files.append(path)
    if require_main:
        for name in ("RiscvMain.lean", "claim.json", "programs.json"):
            if not (surface / name).is_file():
                raise ValueError(f"The submission must contain {surface.name}/{name}.")
    return sorted(files)


def fixed_files():
    return ([ROOT / name for name in FIXED_FILES]
            + source_files(ROOT / "theorem") + source_files(ROOT / "tests"))


def read_submission(source, track):
    """Only malformed candidate sources or manifests establish invalidity here."""
    try:
        sources = source_files(source, require_main=True)
        claim = read_claim(source / "claim.json")
        if claim["n"] != track.dimension:
            raise ValueError(f"{track.name} requires n = {track.dimension}, but claim.json specifies {claim['n']}.")
        delivered = load_artifact(source / "programs.json")
    except ValueError as error:
        raise InvalidSubmission(str(error)) from error
    return sources, claim, delivered


def check_submission(track):
    _, claim, delivered = read_submission(ROOT / track.source, track)
    return {"claim": claim, "program_sha256": delivered.digest}


def fingerprint(*, include_pin=True):
    # The build cannot contain its own digest. The verification receipt binds both.
    digest = hashlib.sha256()
    files = fixed_files()
    if include_pin and (ROOT / IMAGE_PIN).exists():
        files.append(ROOT / IMAGE_PIN)
    for path in files:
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


def install_judge(image):
    if (JUDGE / "bin/lake").is_file():
        return
    JUDGE.parent.mkdir(parents=True, exist_ok=True)
    archive_name = f"lean-{JUDGE_VERSION}-linux.tar.zst"
    with tempfile.TemporaryDirectory(dir=JUDGE.parent) as temporary:
        archive = Path(temporary) / archive_name
        with archive.open("wb") as output:
            container(image, ["cat", "/opt/lean.tar.zst"], stdout=output)
        if file_sha256(archive) != JUDGE_SHA256:
            raise RuntimeError("Comparator toolchain checksum mismatch.")
        subprocess.run(["tar", "--zstd", "-xf", str(archive), "-C", temporary], check=True)
        try:
            os.replace(Path(temporary) / JUDGE.name, JUDGE)
        except OSError as error:
            # Another setup can finish installing the same pinned toolchain first.
            if error.errno not in (errno.EEXIST, errno.ENOTEMPTY) or not (JUDGE / "bin/lake").is_file():
                raise


def container(image, command, *, source=None, reference=None, artifact=None, build=None,
              writable_build=False, stdout=None):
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
        args += ["--mount", f"type=bind,src={source},dst=/workspace/{CANDIDATE_MOUNT},readonly"]
    if reference is not None:
        args += ["--mount",
                 f"type=bind,src={reference},dst=/workspace/.yukon/reference-generated,readonly"]
    if artifact is not None:
        args += ["--mount", f"type=bind,src={artifact},dst=/workspace/.yukon/generated,readonly"]
    if build is not None:
        suffix = "" if writable_build else ",readonly"
        args += ["--mount", f"type=bind,src={build},dst=/workspace/.lake/build{suffix}"]
        if writable_build:
            # Start each isolated build with a private copy of the trusted oleans.
            command = ["sh", "-ec", 'cp -R /opt/trusted-build/. /workspace/.lake/build/; exec "$@"',
                       "build", *command]
    try:
        return subprocess.run(args + [image] + command, check=True, stdout=stdout, timeout=TIMEOUT)
    finally:
        # Killing the Docker client on timeout does not kill its container.
        subprocess.run(["docker", "rm", "--force", name], check=False,
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=30)


def build_image(inputs):
    with tempfile.TemporaryDirectory(prefix="hermite-verifier-image-") as temporary:
        context = Path(temporary)
        for source in fixed_files():
            destination = context / source.relative_to(ROOT)
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, destination)
        iid = context / "image-id"
        subprocess.run(
            ["docker", "build", "--platform=linux/amd64", "--iidfile", str(iid),
             "--label", f"{INPUT_LABEL}={inputs}",
             "-f", str(context / ".yukon/Dockerfile"), str(context)], check=True,
        )
        return iid.read_text().strip()


def read_image_pin():
    lock = json.loads(read_regular_file(ROOT / IMAGE_PIN, 4096), object_pairs_hook=unique_json_object)
    if (not isinstance(lock, dict) or set(lock) != {"inputs", "digest"}
            or not all(isinstance(value, str) for value in lock.values())
            or not re.fullmatch(r"[0-9a-f]{64}", lock["inputs"])
            or not re.fullmatch(r"sha256:[0-9a-f]{64}", lock["digest"])):
        raise RuntimeError("Invalid verifier image pin.")
    return lock


def resolve_image(inputs, *, rebuild=False):
    if rebuild or not os.path.lexists(ROOT / IMAGE_PIN):
        return build_image(inputs), "built"
    lock = read_image_pin()
    if lock["inputs"] != inputs:
        # A change to a trusted source must be testable before a new pin exists.
        print("Verifier inputs changed. Building the current sources.", file=sys.stderr)
        return build_image(inputs), "built"

    # A registry manifest digest and a Docker image ID are different identifiers.
    ref = f"{IMAGE_REPOSITORY}@{lock['digest']}"
    subprocess.run(["docker", "pull", "--platform=linux/amd64", ref], check=True)
    info, = json.loads(subprocess.check_output(["docker", "image", "inspect", ref]))
    labels = info["Config"].get("Labels") or {}
    if (info["Os"], info["Architecture"], labels.get(INPUT_LABEL)) != ("linux", "amd64", inputs):
        raise RuntimeError("Pinned image does not match the trusted verifier inputs or platform.")
    return info["Id"], "pulled"


def setup(*, rebuild=False):
    prerequisites()
    inputs = fingerprint(include_pin=False)
    image, image_source = resolve_image(inputs, rebuild=rebuild)
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", image):
        raise RuntimeError("Expected an immutable Docker image ID.")
    install_judge(image)
    container(image, ["lake", "--no-build", "build",
                      "+Mathlib:olean", "+Challenge:olean",
                      "+ContractTests:olean", "+RiscvMachineTests:olean",
                      "+RiscvReference:olean"])
    write_json_atomic(ROOT / ".yukon/image.json", {
        "image": image, "image_source": image_source, "fingerprint": fingerprint(), "inputs": inputs,
    })


def write_json_atomic(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=path.parent,
                                     delete=False, prefix=f"{path.stem}-") as output:
        json.dump(value, output, indent=2)
        output.write("\n")
    os.replace(output.name, path)


def clear_results(track):
    (ROOT / track.receipt).unlink(missing_ok=True)
    (ROOT / track.score).unlink(missing_ok=True)


def candidate_build_reason(stream, track, files):
    """Read Lake 4.36's build log. Every failed target must have a submitted source diagnostic."""
    errors = {}
    failed = set()
    other_error = in_summary = False
    # Lean messages may contain arbitrarily long lines. Keep just the start for
    # classification and forward the full log to Actions in bounded chunks.
    while first := stream.readline(8192):
        chunk = first
        while chunk:
            sys.stdout.buffer.write(chunk)
            if chunk.endswith(b"\n"):
                break
            chunk = stream.readline(65536)
        line = first.decode("utf-8", errors="replace").rstrip("\r\n")
        if line == "Some required targets logged failures:":
            in_summary = True
        elif in_summary:
            if line.startswith("- ") and line[2:] in errors:
                failed.add(line[2:])
            else:
                other_error = True
        elif line.startswith("error: "):
            match = re.fullmatch(r"error: (.+\.lean):([0-9]+):([0-9]+): (.+)", line)
            if match is None or match[1] not in files or not LEAN_SOURCE_ERROR.match(match[4]):
                # Includes an unexpected Lean process exit or an infrastructure error.
                other_error = True
                continue
            relative = files[match[1]]
            module = ".".join(relative.with_suffix("").parts)
            reason = f"Lean compilation failed at {track.source}/{relative}:{match[2]}:{match[3]}: {match[4]}"
            errors.setdefault(module, reason[:4000])
    sys.stdout.buffer.flush()
    if failed and failed == errors.keys() and not other_error:
        return next(iter(errors.values()))
    return None


def build_candidate(image, track, source, sources, artifact, build):
    files = {f"{CANDIDATE_MOUNT}/{path.relative_to(source)}": path.relative_to(source)
             for path in sources if path.suffix == ".lean"}
    # Read stdout while Docker runs, including on timeout. Stderr stays in the
    # job log. Only an ordinary failed build with attributable errors is a verdict.
    read_fd, write_fd = os.pipe()
    with os.fdopen(read_fd, "rb") as output, ThreadPoolExecutor(max_workers=1) as reader:
        reason = reader.submit(candidate_build_reason, output, track, files)
        try:
            with os.fdopen(write_fd, "wb", buffering=0) as log:
                container(image, ["lake", "--quiet", "--no-ansi", "build", "+RiscvMain:olean"],
                          source=source, artifact=artifact, build=build, writable_build=True, stdout=log)
        except subprocess.CalledProcessError as error:
            diagnostic = reason.result()
            if error.returncode == 1 and diagnostic:
                raise InvalidSubmission(diagnostic) from error
            raise
        reason.result()


def verify(track):
    clear_results(track)
    try:
        source_files(ROOT / track.source, require_main=True)
    except ValueError as error:
        raise InvalidSubmission(str(error)) from error
    prerequisites()
    state = json.loads((ROOT / ".yukon/image.json").read_text())
    if state.get("fingerprint") != fingerprint():
        raise RuntimeError("Trusted inputs changed; rerun .yukon/setup.sh.")
    image = state.get("image", "")
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", image):
        raise RuntimeError("Setup must record an immutable Docker image ID.")
    image_source = state.get("image_source")
    if image_source not in ("pulled", "built"):
        raise RuntimeError("Missing or invalid Docker image source. Rerun .yukon/setup.sh.")
    with tempfile.TemporaryDirectory(prefix="hermite-submission-") as temporary:
        directory = Path(temporary)
        directory.chmod(0o755)
        source = directory / "candidate"
        shutil.copytree(ROOT / track.source, source, symlinks=True)
        sources, claim, delivered = read_submission(source, track)
        source_digest = hashlib.sha256()
        for path in sources:
            source_digest.update(str(path.relative_to(source)).encode() + b"\0")
            source_digest.update(hashlib.sha256(path.read_bytes()).digest())
            path.chmod(0o644)
        for path, _, _ in os.walk(source):
            Path(path).chmod(0o755)
        artifact_source = delivered.lean_source()
        artifact = directory / "artifact"
        artifact.mkdir()
        (artifact / "RiscvArtifact.lean").write_text(artifact_source, encoding="utf-8")
        (artifact / "RiscvArtifact.lean").chmod(0o444)
        # Only the immutable image supplies trusted theorem text. The reference
        # sees the generated image but never candidate Lean or candidate oleans.
        template = container(
            image, ["cat", "/opt/RiscvReference.lean.in"], stdout=subprocess.PIPE,
        ).stdout.decode("utf-8")
        reference_text = specialize_reference(template, claim)
        reference = directory / "reference"
        reference.mkdir()
        (reference / "RiscvReference.lean").write_text(reference_text)
        reference_build = directory / "reference-build"
        reference_build.mkdir()
        build = directory / "build"
        build.mkdir()
        challenge_export = directory / "challenge.export"
        solution_export = directory / "solution.export"
        container(image, ["lake", "build", "+RiscvReference:olean"], reference=reference,
                  artifact=artifact, build=reference_build, writable_build=True)
        with challenge_export.open("wb") as output:
            container(image, ["python3", "/opt/export.py", "RiscvReference"],
                      reference=reference, artifact=artifact, build=reference_build,
                      stdout=output)
        build_candidate(image, track, source, sources, artifact, build)
        with solution_export.open("wb") as output:
            container(image, ["python3", "/opt/export.py", "RiscvMain"],
                      source=source, artifact=artifact, build=build, stdout=output)
        judge_workdir = directory / "judge"
        judge_workdir.mkdir()
        try:
            subprocess.run(
                [str(JUDGE / "bin/lake"), "comparator", "--config", str(ROOT / COMPARATOR),
                 "--challenge-from-export", str(challenge_export),
                 "--solution-from-export", str(solution_export)],
                cwd=judge_workdir, env=judge_environment(), check=True, timeout=TIMEOUT,
                stderr=subprocess.PIPE, text=True,
            )
        except subprocess.CalledProcessError as error:
            diagnostic = (error.stderr or "").strip()
            # Comparator also exits 1 on runner failures. Only explicit comparisons
            # against the protected export can establish a proof rejection.
            rejection_prefixes = (
                "error: Const does not match between challenge and target ",
                "error: Challenge and solution theorem statement do not match:",
                "error: Challenge and solution constant kind don't match:",
                "error: Const not found in solution",
                "error: Illegal axiom detected:",
            )
            if error.returncode == 1 and diagnostic.startswith(rejection_prefixes):
                raise InvalidSubmission(diagnostic[:4000]) from error
            if diagnostic:
                print(diagnostic, file=sys.stderr)
            raise
        result = {
            "accepted": True, "claim": claim,
            "routing": {"n": track.dimension},
            "cyclesExact": str(claim["W"]),
            "spaceBitsExact": str(claim["S"]),
            "gamma": {"numerator": str(claim["gammaNumerator"]),
                      "denominator": str(claim["gammaDenominator"])},
            "source_sha256": source_digest.hexdigest(),
            "program_sha256": delivered.digest,
            "program_bytes": delivered.byte_size,
            "artifact_source_sha256": hashlib.sha256(artifact_source.encode()).hexdigest(),
            "trusted_sha256": state["fingerprint"],
            "docker_image_id": image,
            "docker_image_source": image_source,
            "reference_source_sha256": hashlib.sha256(reference_text.encode()).hexdigest(),
            "challenge_export_sha256": file_sha256(challenge_export),
            "solution_export_sha256": file_sha256(solution_export),
            "comparator_version": JUDGE_VERSION,
        }
        write_json_atomic(ROOT / track.receipt, result)
        return result


def benchmark(track):
    """Recheck the proof even when Yukon asks only for its Pareto coordinates."""
    clear_results(track)
    fields = evaluation_fields(track)
    try:
        receipt = verify(track)
    except InvalidSubmission as error:
        if not fields["validity"]:
            raise
        payload = {"valid": False, "reason": str(error)[:4000]}
        if fields["scores"]:
            payload["scores"] = None
    else:
        claim = receipt["claim"]
        payload = {"metrics": {
            "n": receipt["routing"]["n"],
            "W": claim["W"],
            "cyclesExact": receipt["cyclesExact"],
            "S": claim["S"],
            "spaceBitsExact": receipt["spaceBitsExact"],
            "gammaNumerator": receipt["gamma"]["numerator"],
            "gammaDenominator": receipt["gamma"]["denominator"],
            "programBytes": receipt["program_bytes"],
            "program_sha256": receipt["program_sha256"],
            "artifact_source_sha256": receipt["artifact_source_sha256"],
            "source_sha256": receipt["source_sha256"],
            "trusted_sha256": receipt["trusted_sha256"],
            "docker_image_id": receipt["docker_image_id"],
            "docker_image_source": receipt["docker_image_source"],
            "reference_source_sha256": receipt["reference_source_sha256"],
            "comparatorVersion": receipt["comparator_version"],
        }}
        if fields["validity"]:
            payload["valid"] = True
        if fields["scores"]:
            payload["scores"] = pareto_scores(claim)
    write_json_atomic(ROOT / track.score, payload)
    return payload


if __name__ == "__main__":
    try:
        parser = argparse.ArgumentParser()
        parser.add_argument("action", choices=("setup", "verify", "benchmark", "check-submission"))
        parser.add_argument("--track", metavar="dim-N", help="Dimension track from dim-2 through dim-1024")
        parser.add_argument("--rebuild", action="store_true", help="Build the verifier locally during setup")
        args = parser.parse_args()
        if args.rebuild and args.action != "setup":
            parser.error("--rebuild requires setup")
        if args.action != "setup" and args.track is None:
            parser.error(f"{args.action} requires --track dim-N")
        track = get_track(args.track) if args.track is not None else None
        if args.action == "setup":
            result = setup(rebuild=args.rebuild)
        else:
            action = {"verify": verify, "benchmark": benchmark, "check-submission": check_submission}[args.action]
            result = action(track)
        if result is not None:
            print(json.dumps(result, indent=2))
    except (OSError, ValueError, KeyError, IndexError, RuntimeError,
            subprocess.SubprocessError) as error:
        print(f"Verification failed: {error}", file=sys.stderr)
        sys.exit(1)
