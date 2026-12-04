"""Regressions for exact delivered-program binding and bounded source generation."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from generate_artifact import local_lakefile
from tracks import get_track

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
        self.assertIn("namespace HermiteSVP.RiscvArtifact", artifact.lean_source("dim-2"))
        self.assertIn("BitVec.ofNat 32", artifact.lean_source("dim-2"))
        self.assertIn("BitVec.ofNat 8", artifact.lean_source("dim-2"))
        for field in ("code", "data"):
            value = json.loads(raw)
            value[field][0] = 1
            changed = parse_riscv_artifact(encoded(value))
            self.assertNotEqual(changed.digest, artifact.digest)
            self.assertNotEqual(changed.lean_source("dim-2"), artifact.lean_source("dim-2"))
        reformatted = parse_riscv_artifact(raw + b"\n")
        self.assertEqual(reformatted.lean_source("dim-2"), artifact.lean_source("dim-2"))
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
        source = artifact.lean_source("dim-2")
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

    def test_generator_binds_the_selected_dimension_for_delivered_and_placeholder_images(self):
        generator = Path(__file__).with_name("generate_artifact.py")
        with tempfile.TemporaryDirectory() as temporary:
            programs = Path(temporary) / "programs.json"
            programs.write_bytes(encoded({"code": [123], "data": [42]}))
            output = Path(temporary) / "RiscvArtifact.lean"
            for options, expected in ((["--programs", programs], load_artifact(programs)),
                                      (["--placeholder"], placeholder_artifact())):
                for track in ("dim-2", "dim-1024"):
                    with self.subTest(options=options, track=track):
                        subprocess.run([sys.executable, generator, "--track", track, "--output", output,
                                        *options], check=True, capture_output=True)
                        self.assertEqual(output.read_text(), expected.lean_source(track))
                        self.assertIn("def dimension : Nat := " + track.removeprefix("dim-"),
                                      output.read_text())
            self.assertNotEqual(expected.lean_source("dim-2"), expected.lean_source("dim-1024"))
            invalid = subprocess.run([sys.executable, generator, "--track", "dim-1025", "--placeholder",
                                      "--output", output], capture_output=True)
            self.assertNotEqual(invalid.returncode, 0)

    def test_local_lake_config_selects_only_that_tracks_inputs_and_build_outputs(self):
        for name in ("dim-2", "dim-8", "dim-1024"):
            track = get_track(name)
            config = local_lakefile(track)
            for path in (track.generated, track.reference_generated, track.source, "incumbent"):
                self.assertIn(f'srcDir = "{path}"', config)
            if name != "dim-2":
                self.assertNotIn('/dim-2"', config)
                self.assertIn(f'buildDir = ".lake/build/{name}"', config)

    def test_empty_data_has_a_well_formed_generated_list(self):
        artifact = parse_riscv_artifact(b'{"code":[115],"data":[]}')
        self.assertIn("def data_empty : List Nat := []", artifact.lean_source("dim-2"))
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "programs.json"
            path.write_bytes(artifact.raw)
            self.assertEqual(load_artifact(path), artifact)
            with self.assertRaises(ValueError):
                artifact.lean_source("dim-01")


if __name__ == "__main__":
    unittest.main()
