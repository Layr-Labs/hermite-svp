"""Bind a delivered finite transition table to its exact Lean program.

Adapted from Layr-Labs/commit.golf's artifact binding (Apache-2.0).
Modified for a deterministic three-tape machine and a single program.
"""

from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import stat

MAX_STATES = 4096
RULES_PER_STATE = 27
MAX_MANIFEST_BYTES = 16 * 1024 * 1024
NEXT_RADIX = MAX_STATES + 1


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


def triple(value, label):
    if (type(value) is not list or len(value) != 3
            or any(type(digit) is not int or not 0 <= digit <= 2 for digit in value)):
        raise ValueError(f"{label} must contain three integers from 0 through 2.")
    return value[0] + 3 * value[1] + 9 * value[2]


DECODER_SOURCE = """import HermiteSVP

/-! Generated from validated submission/programs.json by the trusted verifier.
Symbol codes: 0 blank, 1 zero, 2 one. Move codes: 0 left, 1 stay, 2 right.
Rows are flattened in state order, then read-triple order 9*s0 + 3*s1 + s2.
The small natural literals encode only the declared transition-table fields. -/

namespace HermiteSVP.Artifact

def decodeSymbol : Nat → Symbol
  | 0 => .blank
  | 1 => .zero
  | _ => .one

def decodeMove : Nat → Move
  | 0 => .left
  | 1 => .stay
  | _ => .right

def decodeRule (packed : Nat) : Rule where
  next := if packed % 4097 = 0 then none else some (packed % 4097 - 1)
  write := fun index => decodeSymbol ((packed / 4097 / 3 ^ index.val) % 3)
  move := fun index => decodeMove ((packed / (4097 * 27) / 3 ^ index.val) % 3)

"""


def packed_declarations(rules):
    """Bound each list literal and use balanced joins to avoid deep elaboration."""
    lines = []
    names = []
    for index in range(0, len(rules), 32):
        name = f"rules_{index // 32}"
        lines.append(f"def {name} : List Nat := [{', '.join(map(str, rules[index:index + 32]))}]")
        names.append(name)
    level = 0
    while len(names) > 1:
        next_names = []
        for index in range(0, len(names), 2):
            if index + 1 == len(names):
                next_names.append(names[index])
                continue
            name = f"rules_join_{level}_{index // 2}"
            lines.append(f"def {name} : List Nat := {names[index]} ++ {names[index + 1]}")
            next_names.append(name)
        names = next_names
        level += 1
    return lines, names[0]


@dataclass(frozen=True)
class Artifact:
    raw: bytes
    states: int
    packed_rules: tuple[int, ...]

    @property
    def digest(self):
        return hashlib.sha256(self.raw).hexdigest()

    def lean_source(self):
        lines, root = packed_declarations(self.packed_rules)
        return DECODER_SOURCE + "\n".join([
            *lines, "",
            f"def program : HermiteSVP.Program := {root}.map decodeRule",
            "", "end HermiteSVP.Artifact", "",
        ])


def parse_artifact(raw):
    if len(raw) > MAX_MANIFEST_BYTES:
        raise ValueError("submission/programs.json exceeds 16 MiB.")
    try:
        value = json.loads(raw.decode("utf-8"), object_pairs_hook=unique_json_object,
                           parse_constant=reject_json_constant)
    except RecursionError as error:
        raise ValueError("programs.json nesting is too deep.") from error
    exact_object(value, ("states",), "programs.json")
    states = value["states"]
    if type(states) is not list or not 1 <= len(states) <= MAX_STATES:
        raise ValueError("states must be an array containing 1 through 4096 states.")
    packed = []
    for state_index, rows in enumerate(states):
        if type(rows) is not list or len(rows) != RULES_PER_STATE:
            raise ValueError(f"State {state_index} must contain exactly 27 transition rules.")
        for row_index, rule in enumerate(rows):
            label = f"states[{state_index}][{row_index}]"
            exact_object(rule, ("next", "write", "move"), label)
            next_state = rule["next"]
            if next_state is not None and (
                type(next_state) is not int or not 0 <= next_state < len(states)
            ):
                raise ValueError(f"{label}.next must be null or a valid state index.")
            writes = triple(rule["write"], f"{label}.write")
            moves = triple(rule["move"], f"{label}.move")
            next_code = 0 if next_state is None else next_state + 1
            packed.append(next_code + NEXT_RADIX * (writes + 27 * moves))
    return Artifact(raw, len(states), tuple(packed))


def load_artifact(path):
    return parse_artifact(read_regular_file(Path(path), MAX_MANIFEST_BYTES))


def placeholder_artifact():
    """Trusted setup fixture only; no editable submission enters the Docker image."""
    rule = {"next": None, "write": [0, 0, 0], "move": [1, 1, 1]}
    return parse_artifact(json.dumps({"states": [[rule] * RULES_PER_STATE]}).encode())
