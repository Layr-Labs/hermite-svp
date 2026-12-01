"""Regressions for exact delivered-program binding and bounded source generation."""

import copy
import json
from pathlib import Path
import tempfile
import unittest

from artifact import (
    MAX_MANIFEST_BYTES, MAX_PROGRAM_BYTES, MAX_STATES, load_artifact,
    parse_artifact, parse_riscv_artifact,
)


def program(states=1):
    rule = {"next": None, "write": [0, 1, 2], "move": [2, 1, 0]}
    return {"states": [[copy.deepcopy(rule) for _ in range(27)] for _ in range(states)]}


def encoded(value):
    return json.dumps(value).encode()


class ArtifactTests(unittest.TestCase):
    def test_exact_program_is_generated(self):
        value = program(2)
        value["states"][1][26]["next"] = 1
        artifact = parse_artifact(encoded(value))
        self.assertEqual(artifact.states, 2)
        self.assertEqual(len(artifact.packed_rules), 54)
        self.assertEqual(artifact.packed_rules[0] % 4097, 0)
        self.assertEqual(artifact.packed_rules[-1] % 4097, 2)
        self.assertIn("def program : HermiteSVP.Program", artifact.lean_source())
        self.assertIn("import Challenge", artifact.lean_source())

    def test_every_delivered_field_is_bound(self):
        original = program()
        artifact = parse_artifact(encoded(original))
        variants = []
        for field in ("write", "move"):
            for index in range(3):
                value = copy.deepcopy(original)
                value["states"][0][0][field][index] = (
                    value["states"][0][0][field][index] + 1
                ) % 3
                variants.append(value)
        value = copy.deepcopy(original)
        value["states"][0][0]["next"] = 0
        variants.append(value)
        for value in variants:
            other = parse_artifact(encoded(value))
            self.assertNotEqual(artifact.digest, other.digest)
            self.assertNotEqual(artifact.lean_source(), other.lean_source())

    def test_manifest_format_is_receipted_but_not_executable(self):
        raw = encoded(program())
        first, second = parse_artifact(raw), parse_artifact(raw + b"\n")
        self.assertNotEqual(first.digest, second.digest)
        self.assertEqual(first.lean_source(), second.lean_source())

    def test_strict_root_and_state_shape(self):
        bad = [
            b'{"states":[],"states":[]}', b'{"states":NaN}', b'null', b'[]',
            encoded({"states": []}),
            encoded({"states": [[]]}),
            encoded({"states": [[{}] * 28]}),
            encoded({"states": [None]}),
            encoded({"states": program()["states"], "extra": 0}),
            b" " * (MAX_MANIFEST_BYTES + 1),
        ]
        for raw in bad:
            with self.subTest(raw=raw[:60]), self.assertRaises(ValueError):
                parse_artifact(raw)

    def test_strict_rule_fields(self):
        bad_rules = [
            {},
            {"next": None, "write": [0, 0, 0], "move": [1, 1, 1], "cost": 0},
        ]
        for next_state in (-1, 1, True, 0.0, "0", [], {}):
            bad_rules.append({"next": next_state, "write": [0, 0, 0], "move": [1, 1, 1]})
        for field in ("write", "move"):
            for bad in (None, [], [0, 0], [0, 0, 0, 0], [True, 0, 0],
                        [0.0, 0, 0], [3, 0, 0], [-1, 0, 0], ["0", 0, 0]):
                rule = {"next": None, "write": [0, 0, 0], "move": [1, 1, 1]}
                rule[field] = bad
                bad_rules.append(rule)
        for rule in bad_rules:
            value = program()
            value["states"][0][0] = rule
            with self.subTest(rule=rule), self.assertRaises(ValueError):
                parse_artifact(encoded(value))
        raw = encoded(program()).replace(b'"next": null', b'"next": null, "next": 0', 1)
        with self.assertRaises(ValueError):
            parse_artifact(raw)

    def test_state_limit_and_balanced_maximum_artifact(self):
        value = program(MAX_STATES)
        value["states"][-1][-1]["next"] = MAX_STATES - 1
        artifact = parse_artifact(encoded(value))
        self.assertEqual(len(artifact.packed_rules), 27 * MAX_STATES)
        self.assertEqual(artifact.packed_rules[-1] % 4097, MAX_STATES)
        source = artifact.lean_source()
        self.assertIn("rules_join_", source)
        self.assertLess(max(map(len, source.splitlines())), 1000)
        self.assertLess(len(source), 2 * 1024 * 1024)
        value["states"].append(value["states"][0])
        with self.assertRaises(ValueError):
            parse_artifact(encoded(value))

    def test_symlink_and_fifo_are_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "real.json").write_bytes(encoded(program()))
            (root / "link.json").symlink_to(root / "real.json")
            with self.assertRaises((OSError, ValueError)):
                load_artifact(root / "link.json")
            import os
            os.mkfifo(root / "fifo.json")
            with self.assertRaises(ValueError):
                load_artifact(root / "fifo.json")


class RiscvArtifactTests(unittest.TestCase):
    def test_exact_instruction_words_and_data_bytes_are_bound(self):
        raw = encoded({"code": [0, 2**32 - 1, 0x12345678], "data": [0, 255, 128]})
        artifact = parse_riscv_artifact(raw)
        self.assertEqual(artifact.code, (0, 2**32 - 1, 0x12345678))
        self.assertEqual(artifact.data, (0, 255, 128))
        self.assertEqual(artifact.byte_size, 15)
        self.assertIn("namespace HermiteSVP.RiscvArtifact", artifact.lean_source())
        self.assertIn("BitVec.ofNat 32", artifact.lean_source())
        self.assertIn("BitVec.ofNat 8", artifact.lean_source())
        for field in ("code", "data"):
            value = json.loads(raw)
            value[field][0] = 1
            changed = parse_riscv_artifact(encoded(value))
            self.assertNotEqual(changed.digest, artifact.digest)
            self.assertNotEqual(changed.lean_source(), artifact.lean_source())
        reformatted = parse_riscv_artifact(raw + b"\n")
        self.assertEqual(reformatted.lean_source(), artifact.lean_source())
        self.assertNotEqual(reformatted.digest, artifact.digest)

    def test_strict_program_format_rejects_coercions_and_wrong_track(self):
        invalid = [
            b'{"code":[1],"code":[2],"data":[]}', b'{"code":[NaN],"data":[]}',
            encoded({"code": [], "data": []}),
            encoded({"code": [1], "data": [], "cycles": 1}),
            encoded(program()),
        ]
        for field, bad_values in (
            ("code", [None, True, 1.0, "1", -1, 2**32]),
            ("data", [None, True, 1.0, "1", -1, 256]),
        ):
            for bad in bad_values:
                value = {"code": [1], "data": []}
                value[field] = [bad]
                invalid.append(encoded(value))
        for raw in invalid:
            with self.subTest(raw=raw[:60]), self.assertRaises(ValueError):
                parse_riscv_artifact(raw)
        with self.assertRaises(ValueError):
            parse_artifact(b'{"code":[1],"data":[]}')

    def test_program_size_is_strictly_less_than_one_mebibyte(self):
        value = {"code": [2**32 - 1] * (MAX_PROGRAM_BYTES // 4 - 1), "data": [0, 255, 1]}
        artifact = parse_riscv_artifact(encoded(value))
        self.assertEqual(artifact.byte_size, MAX_PROGRAM_BYTES - 1)
        source = artifact.lean_source()
        self.assertIn("code_join_", source)
        self.assertLess(max(map(len, source.splitlines())), 1000)
        value["data"].append(0)
        with self.assertRaises(ValueError):
            parse_riscv_artifact(encoded(value))

    def test_empty_data_has_a_well_formed_generated_list(self):
        artifact = parse_riscv_artifact(b'{"code":[115],"data":[]}')
        self.assertIn("def data_empty : List Nat := []", artifact.lean_source())
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "programs.json"
            path.write_bytes(artifact.raw)
            self.assertEqual(load_artifact(path, "riscv"), artifact)
            with self.assertRaises(ValueError):
                load_artifact(path, "turing")


if __name__ == "__main__":
    unittest.main()
