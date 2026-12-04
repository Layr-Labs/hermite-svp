"""Exercise dimension routing against the git histories used for Yukon and PR runs."""

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import workflow_tracks


SCRIPT = Path(workflow_tracks.__file__).resolve()


class WorkflowRoutingTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.git("init", "-q", "-b", "main")
        self.git("config", "user.name", "Test Author")
        self.git("config", "user.email", "test@example.invalid")
        self.write("README.md")
        self.write("submissions/dim-2/RiscvMain.lean")
        self.base = self.commit()

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, text=True).strip()

    def write(self, path, content="initial"):
        file = self.root / path
        file.parent.mkdir(parents=True, exist_ok=True)
        file.write_text(content)

    def commit(self):
        self.git("add", "-A")
        self.git("commit", "-qm", "Test changes", "--no-gpg-sign")
        return self.git("rev-parse", "HEAD")

    def route(self, command, environment, expected_error=None):
        # The output file sits outside the checkout, so it cannot become part of a later diff.
        with tempfile.NamedTemporaryFile() as output:
            env = {**os.environ, "INPUT_TRACK": "", "GITHUB_OUTPUT": output.name, **environment}
            result = subprocess.run([sys.executable, str(SCRIPT), command], cwd=self.root, env=env,
                                    capture_output=True, text=True)
            if expected_error:
                self.assertNotEqual(result.returncode, 0)
                self.assertIn(expected_error, result.stderr)
                self.assertEqual(output.read(), b"")
                return
            self.assertEqual(result.returncode, 0, result.stderr)
            return dict(line.split("=", 1) for line in output.read().decode().splitlines())

    def pull_request_batches(self, base, head, **kwargs):
        env = {"GITHUB_EVENT_NAME": "pull_request", "GITHUB_REPOSITORY": "owner/challenge",
               "HEAD_REPOSITORY": "owner/challenge", "HEAD_REF": "candidate",
               "BASE_SHA": base, "HEAD_SHA": head, **kwargs}
        return json.loads(self.route("pr", env)["batches"])

    def pull_request(self, base, head, **kwargs):
        batches = self.pull_request_batches(base, head, **kwargs)
        return [track for batch in batches for track in batch["tracks"].split(",")]

    def test_baseline_binds_source_and_dimension(self):
        env = {"GITHUB_REF": f"refs/heads/yukon/baseline/{self.base}/dim-1024", "GITHUB_SHA": self.base}
        self.assertEqual(self.route("dispatch", env), {"track": "dim-1024", "baseline": "true"})
        self.route("dispatch", {**env, "INPUT_TRACK": "dim-1024"}, "pinned source")
        self.route("dispatch", {**env, "GITHUB_REF": env["GITHUB_REF"].replace(self.base, "0" * 40)},
                   "pinned source")
        self.route("dispatch", {**env, "GITHUB_SHA": "0" * 40}, "match the event")

    def test_dispatch_uses_the_single_candidate_parent_and_refuses_overrides(self):
        self.write("submissions/dim-1024/programs.json")
        self.write("submissions/dim-1024/\nodd path")
        head = self.commit()
        env = {"GITHUB_REF": "refs/heads/submissions/id", "GITHUB_SHA": head}
        self.assertEqual(self.route("dispatch", env), {"track": "dim-1024", "baseline": "false"})
        self.route("dispatch", {**env, "INPUT_TRACK": "dim-2"}, "no track override")
        self.write("submissions/dim-17/programs.json")
        self.write("submissions/dim-2/RiscvMain.lean", "changed")
        self.route("dispatch", {**env, "GITHUB_SHA": self.commit()}, "exactly one editable track")

    def test_shared_or_empty_candidate_and_merge_commit_rejected(self):
        env = {"GITHUB_REF": "refs/heads/submissions/id"}
        self.git("commit", "--allow-empty", "--no-gpg-sign", "-qm", "Empty")
        self.route("dispatch", {**env, "GITHUB_SHA": self.git("rev-parse", "HEAD")}, "exactly one editable track")
        self.git("checkout", "-qb", "changes")
        self.write(".yukon/verify.py")
        self.write("submissions/dim-6/claim.json")
        self.route("dispatch", {**env, "GITHUB_SHA": self.commit()}, "exactly one editable track")
        self.git("checkout", "-q", "main")
        self.git("merge", "--no-ff", "--no-gpg-sign", "-qm", "Merge", "changes")
        self.route("dispatch", {**env, "GITHUB_SHA": self.git("rev-parse", "HEAD")}, "exactly one available parent")

    def test_pr_changes_use_the_merge_base_and_preserve_deletions_and_new_tracks(self):
        self.git("checkout", "-qb", "candidate")
        (self.root / "submissions/dim-2/RiscvMain.lean").unlink()
        self.write("submissions/dim-1024/RiscvMain.lean")
        head = self.commit()
        self.git("checkout", "-q", "main")
        self.write("theorem/Challenge.lean")
        target_tip = self.commit()
        self.git("checkout", "-q", "candidate")
        self.assertEqual(self.pull_request(target_tip, head), ["dim-2", "dim-1024"])

    def test_pr_delegation_applies_to_single_track_yukon_branches_only(self):
        (self.root / "submissions/dim-2/RiscvMain.lean").unlink()
        head = self.commit()
        self.assertEqual(self.pull_request(self.base, head, HEAD_REF="submissions/id"), [])
        self.assertEqual(self.pull_request(self.base, head, HEAD_REF="submissions/id",
                                           HEAD_REPOSITORY="fork/challenge"), ["dim-2"])
        self.write("submissions/dim-3/claim.json")
        self.write("README.md", "changed")
        head = self.commit()
        self.assertEqual(self.pull_request(self.base, head, HEAD_REF="submissions/id"),
                         ["dim-2", "dim-3", "dim-8"])

    def test_manual_benchmark_and_manual_pr_selection(self):
        env = {"GITHUB_SHA": self.base, "GITHUB_REF": "refs/heads/main"}
        self.route("dispatch", env, "Select a dimension")
        self.assertEqual(self.route("dispatch", {**env, "INPUT_TRACK": "dim-2"}),
                         {"track": "dim-2", "baseline": "false"})
        self.route("dispatch", {**env, "INPUT_TRACK": "dim-02"}, "Unknown track")
        manual = {**env, "GITHUB_EVENT_NAME": "workflow_dispatch"}
        self.assertEqual(self.route("pr", manual), {"batches": '[{"tracks":"dim-8"}]'})
        self.assertEqual(self.route("pr", {**manual, "INPUT_TRACK": "dim-1024"}),
                         {"batches": '[{"tracks":"dim-1024"}]'})

    def test_pr_plan_retains_every_dimension_beyond_the_github_matrix_limit(self):
        tracks = [f"dim-{n}" for n in range(2, 1025)]
        for track in tracks:
            self.write(f"submissions/{track}/claim.json")
        batches = self.pull_request_batches(self.base, self.commit())
        groups = [batch["tracks"].split(",") for batch in batches]
        self.assertEqual(len(batches), 256)
        self.assertEqual(list(map(len, groups)), [4] * 255 + [3])
        self.assertEqual([track for group in groups for track in group], tracks)


if __name__ == "__main__":
    unittest.main()
