"""Offline regressions for the trusted image and host Comparator installation."""

import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import verify
from pr_scope import pr_tracks


INPUTS = "a" * 64
DIGEST = "sha256:" + "b" * 64
IMAGE = "sha256:" + "c" * 64


class ImageTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.pin = self.root / verify.IMAGE_PIN
        self.pin.parent.mkdir()
        root = patch.object(verify, "ROOT", self.root)
        root.start()
        self.addCleanup(root.stop)

    def pin_image(self, inputs=INPUTS, digest=DIGEST):
        self.pin.write_text(json.dumps({"inputs": inputs, "digest": digest}))

    def test_input_hash_excludes_pin_but_receipt_includes_it(self):
        source = self.root / "proof.lean"
        source.write_text("initial")
        with patch.object(verify, "fixed_files", side_effect=lambda: [source]):
            inputs = verify.fingerprint(include_pin=False)
            self.pin_image(inputs)
            pinned = verify.fingerprint()
            self.pin_image(inputs, IMAGE)
            self.assertNotEqual(verify.fingerprint(), pinned)
            self.assertEqual(verify.fingerprint(include_pin=False), inputs)
            source.write_text("updated")
            self.assertNotEqual(verify.fingerprint(include_pin=False), inputs)

    def test_bootstrap_source_change_and_explicit_rebuild_use_fixed_context(self):
        with patch.object(verify, "build_image", return_value=IMAGE) as build:
            self.assertEqual(verify.resolve_image(INPUTS), (IMAGE, "built"))
            self.pin_image("d" * 64)
            self.assertEqual(verify.resolve_image(INPUTS), (IMAGE, "built"))
            self.pin_image()
            self.assertEqual(verify.resolve_image(INPUTS, rebuild=True), (IMAGE, "built"))
            self.assertEqual(build.call_count, 3)
            build.assert_called_with(INPUTS)

    def test_pin_update_pr_requires_matching_inputs_before_running_starters(self):
        event = {"pull_request": {"base": {"sha": "a" * 40}, "head": {"sha": "b" * 40}}}
        source = self.root / "trusted.lean"
        source.write_text("original")
        with patch.object(verify, "fixed_files", side_effect=lambda: [source]), \
             patch.object(subprocess, "check_output") as diff:
            self.pin_image(verify.fingerprint(include_pin=False))
            diff.return_value = b".yukon/verifier-image.json\0"
            self.assertEqual(pr_tracks(event), ["dim-2", "dim-4"])
            source.write_text("changed")
            with self.assertRaisesRegex(ValueError, "Stale verifier-image.json"):
                pr_tracks(event)
            # The same stale pin is allowed when only a trusted source changed.
            diff.return_value = b"theorem/Challenge.lean\0"
            self.assertEqual(pr_tracks(event), ["dim-2", "dim-4"])
            diff.return_value += b".yukon/verifier-image.json\0"
            with self.assertRaisesRegex(ValueError, "Stale verifier-image.json"):
                pr_tracks(event)

    def test_matching_pin_pulls_by_digest_and_records_local_id(self):
        self.pin_image()
        ref = f"{verify.IMAGE_REPOSITORY}@{DIGEST}"
        info = {"Id": IMAGE, "Os": "linux", "Architecture": "amd64",
                "Config": {"Labels": {verify.INPUT_LABEL: INPUTS}}}
        with patch.object(verify, "prerequisites"), patch.object(verify, "install_judge") as judge, \
             patch.object(verify, "fingerprint", side_effect=[INPUTS, "with-pin"]), \
             patch.object(verify, "container") as container, \
             patch.object(subprocess, "run") as run, \
             patch.object(subprocess, "check_output", return_value=json.dumps([info])) as inspect:
            verify.setup()
            run.assert_called_once_with(["docker", "pull", "--platform=linux/amd64", ref], check=True)
            inspect.assert_called_once_with(["docker", "image", "inspect", ref])
            judge.assert_called_once_with(IMAGE)
            self.assertIn("--no-build", container.call_args.args[1])
        state = json.loads((self.pin.parent / "image.json").read_text())
        self.assertEqual(state, {"image": IMAGE, "image_source": "pulled",
                                 "inputs": INPUTS, "fingerprint": "with-pin"})

    def test_never_accept_a_tag_bad_label_wrong_platform_or_failed_pull(self):
        with patch.object(verify, "build_image") as build, patch.object(subprocess, "run") as run, \
             patch.object(subprocess, "check_output") as inspect:
            for bad in ("latest", DIGEST + "/other", DIGEST[:-1]):
                self.pin_image(digest=bad)
                with self.assertRaises(RuntimeError):
                    verify.resolve_image(INPUTS)
            run.assert_not_called()
            self.pin_image()
            for arch, labels in (("arm64", {verify.INPUT_LABEL: INPUTS}),
                                 ("amd64", None), ("amd64", {verify.INPUT_LABEL: "old"})):
                inspect.return_value = json.dumps([{"Id": IMAGE, "Os": "linux", "Architecture": arch,
                                                     "Config": {"Labels": labels}}])
                with self.assertRaises(RuntimeError):
                    verify.resolve_image(INPUTS)
            run.side_effect = subprocess.CalledProcessError(1, ["docker", "pull"])
            with self.assertRaises(subprocess.CalledProcessError):
                verify.resolve_image(INPUTS)
            build.assert_not_called()

    def test_host_rechecks_archive_before_extracting_and_reuses_install(self):
        def copy(image, command, stdout):
            self.assertEqual((image, command), (IMAGE, ["cat", "/opt/lean.tar.zst"]))
            stdout.write(b"test archive")

        def unpack(command, check):
            self.assertTrue(check)
            self.assertEqual(command[:3], ["tar", "--zstd", "-xf"])
            lake = Path(command[-1]) / verify.JUDGE.name / "bin/lake"
            lake.parent.mkdir(parents=True)
            lake.touch()

        with patch.object(verify, "JUDGE", self.root / "tools/lean"), \
             patch.object(verify, "container", side_effect=copy) as cat, \
             patch.object(subprocess, "run", side_effect=unpack) as tar:
            with self.assertRaisesRegex(RuntimeError, "checksum mismatch"):
                verify.install_judge(IMAGE)
            tar.assert_not_called()
            with patch.object(verify, "JUDGE_SHA256", hashlib.sha256(b"test archive").hexdigest()):
                verify.install_judge(IMAGE)
                verify.install_judge(IMAGE)
            self.assertEqual(cat.call_count, 2)
            tar.assert_called_once()


class BuildIsolationTests(unittest.TestCase):
    def test_snapshot_precedes_placeholder_and_only_seeds_writable_builds(self):
        dockerfile = (verify.ROOT / ".yukon/Dockerfile").read_text()
        snapshot = dockerfile.index("cp -R .lake/build /opt/trusted-build")
        self.assertLess(dockerfile.index("lake build +Mathlib:olean +Challenge:olean"), snapshot)
        self.assertLess(snapshot, dockerfile.index("--placeholder"))
        self.assertIn(verify.JUDGE_SHA256, dockerfile)
        for writable in (True, False):
            with patch.object(subprocess, "run") as run:
                command = ["lake", "build", "+RiscvMain:olean"]
                verify.container(IMAGE, command, build="/private-build", writable_build=writable)
                args = run.call_args_list[0].args[0]
                self.assertEqual(args[-len(command):], command)
                self.assertEqual("/opt/trusted-build/" in " ".join(args), writable)

    def test_only_trusted_workflow_publishes(self):
        workflows = verify.ROOT / ".github/workflows"
        publisher = (workflows / "prebuild-verifier.yml").read_text()
        self.assertIn("github.ref == 'refs/heads/master'", publisher)
        self.assertNotIn("pull_request", publisher)
        self.assertIn("packages: write", publisher)
        self.assertIn(verify.IMAGE_REPOSITORY, publisher)
        self.assertIn("bash .yukon/setup.sh --rebuild", publisher)
        for entry in ("benchmark.yml", "test-pr.yml"):
            workflow = (workflows / entry).read_text()
            self.assertIn("packages: read", workflow)
            self.assertNotIn("packages: write", workflow)
            self.assertNotIn("docker push", workflow)
