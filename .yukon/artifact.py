"""Bind delivered RISC-V images to exact Lean values.

Adapted from Layr-Labs/commit.golf's artifact binding (Apache-2.0).
Modified for RISC-V Hermite-SVP programs.
"""

from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import stat

from tracks import get_track

MAX_MANIFEST_BYTES = 16 * 1024 * 1024
MAX_PROGRAM_BYTES = 2**20


def unique_json_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def reject_json_constant(value):
    raise ValueError(f"Invalid JSON constant: {value}")


def read_regular_file(path, limit):
    """Reject symlinks and FIFOs without following or blocking on them."""
    flags = os.O_RDONLY | os.O_NONBLOCK | getattr(os, "O_NOFOLLOW", 0)
    with os.fdopen(os.open(path, flags), "rb") as source:
        if not stat.S_ISREG(os.fstat(source.fileno()).st_mode):
            raise ValueError(f"{path} must be a regular file.")
        raw = source.read(limit + 1)
    if len(raw) > limit:
        raise ValueError(f"{path} exceeds {limit} bytes.")
    return raw


def exact_object(value, keys, label):
    if type(value) is not dict or set(value) != set(keys):
        raise ValueError(f"{label} must contain exactly {', '.join(keys)}.")


def packed_declarations(values, prefix):
    """Bound each list literal and use balanced joins to avoid deep elaboration."""
    lines = []
    names = []
    if not values:
        return [f"def {prefix}_empty : List Nat := []"], f"{prefix}_empty"
    for index in range(0, len(values), 32):
        name = f"{prefix}_{index // 32}"
        lines.append(f"def {name} : List Nat := [{', '.join(map(str, values[index:index + 32]))}]")
        names.append(name)
    level = 0
    while len(names) > 1:
        next_names = []
        for index in range(0, len(names), 2):
            if index + 1 == len(names):
                next_names.append(names[index])
                continue
            name = f"{prefix}_join_{level}_{index // 2}"
            lines.append(f"def {name} : List Nat := {names[index]} ++ {names[index + 1]}")
            next_names.append(name)
        names = next_names
        level += 1
    return lines, names[0]


@dataclass(frozen=True)
class RiscvArtifact:
    raw: bytes
    code: tuple[int, ...]
    data: tuple[int, ...]

    @property
    def digest(self):
        return hashlib.sha256(self.raw).hexdigest()

    @property
    def byte_size(self):
        return 4 * len(self.code) + len(self.data)

    def lean_source(self, track):
        dimension = get_track(track).dimension
        code_lines, code_root = packed_declarations(self.code, "code")
        data_lines, data_root = packed_declarations(self.data, "data")
        return "\n".join([
            "import Challenge", "",
            "/-! Generated from the selected track and validated programs.json.",
            "Code entries are exact 32-bit instruction words; data entries are bytes. -/",
            "namespace HermiteSVP.RiscvArtifact", "",
            f"def dimension : Nat := {dimension}", "",
            *code_lines, *data_lines, "",
            "def image : HermiteSVP.Riscv.Image where",
            f"  code := {code_root}.map (BitVec.ofNat 32)",
            f"  data := {data_root}.map (BitVec.ofNat 8)",
            "", "end HermiteSVP.RiscvArtifact", "",
        ])


def parse_riscv_artifact(raw):
    if len(raw) > MAX_MANIFEST_BYTES:
        raise ValueError("programs.json exceeds 16 MiB.")
    try:
        value = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_json_object,
                           parse_constant=reject_json_constant)
    except RecursionError as error:
        raise ValueError("programs.json nesting is too deep.") from error
    exact_object(value, ("code", "data"), "programs.json")
    code, data = value["code"], value["data"]
    if type(code) is not list or not code or type(data) is not list:
        raise ValueError("code must be a nonempty array; data must be an array.")
    if 4 * len(code) + len(data) >= MAX_PROGRAM_BYTES:
        raise ValueError("RISC-V code and data together must be strictly smaller than 1 MiB.")
    for label, words, limit in (("code", code, 2**32), ("data", data, 256)):
        if any(type(word) is not int or not 0 <= word < limit for word in words):
            raise ValueError(f"{label} entries must be integers from 0 through {limit - 1}.")
    return RiscvArtifact(raw, tuple(code), tuple(data))


def load_artifact(path):
    return parse_riscv_artifact(read_regular_file(Path(path), MAX_MANIFEST_BYTES))


def placeholder_artifact():
    """Trusted setup fixture only; no editable submission enters the Docker image."""
    return parse_riscv_artifact(b'{"code":[115],"data":[]}')
