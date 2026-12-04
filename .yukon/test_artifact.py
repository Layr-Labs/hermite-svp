"""Regressions for exact delivered-program binding and bounded source generation."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from artifact import MAX_MANIFEST_BYTES, MAX_PROGRAM_BYTES, load_artifact, parse_riscv_artifact, placeholder_artifact


def encoded(value):
    return json.dumps(value).encode()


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

    def test_strict_program_format_rejects_invalid_shapes_and_coercions(self):
        invalid = [
            b'{"code":[1],"code":[2],"data":[]}', b'{"code":[NaN],"data":[]}',
            encoded({"code": [], "data": []}),
            encoded({"code": [1], "data": [], "cycles": 1}),
            b'null', b'[]', encoded({"states": []}), b" " * (MAX_MANIFEST_BYTES + 1),
            encoded({"code": [1], "data": None}), encoded({"code": "1", "data": []}),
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

    def test_symlink_and_fifo_are_rejected(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "real.json").write_bytes(encoded({"code": [115], "data": []}))
            (root / "link.json").symlink_to(root / "real.json")
            with self.assertRaises((OSError, ValueError)):
                load_artifact(root / "link.json")
            os.mkfifo(root / "fifo.json")
            with self.assertRaises(ValueError):
                load_artifact(root / "fifo.json")

    def test_generator_defaults_to_riscv_for_delivered_and_placeholder_images(self):
        generator = Path(__file__).with_name("generate_artifact.py")
        with tempfile.TemporaryDirectory() as temporary:
            programs = Path(temporary) / "programs.json"
            programs.write_bytes(encoded({"code": [123], "data": [42]}))
            output = Path(temporary) / "RiscvArtifact.lean"
            for options, expected in ((["--programs", programs], load_artifact(programs)),
                                      (["--placeholder"], placeholder_artifact())):
                for selector in ([], ["--track", "riscv"]):
                    with self.subTest(options=options, selector=selector):
                        subprocess.run([sys.executable, generator, "--output", output, *options, *selector],
                                       check=True, capture_output=True)
                        self.assertEqual(output.read_text(), expected.lean_source())

    def test_empty_data_has_a_well_formed_generated_list(self):
        artifact = parse_riscv_artifact(b'{"code":[115],"data":[]}')
        self.assertIn("def data_empty : List Nat := []", artifact.lean_source())
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "programs.json"
            path.write_bytes(artifact.raw)
            self.assertEqual(load_artifact(path, "riscv"), artifact)
            with self.assertRaises(ValueError):
                load_artifact(path, "unknown")


if __name__ == "__main__":
    unittest.main()
