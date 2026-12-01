"""Onboarding through the CLI, shell, package, plugin and release entry points."""

import contextlib
import io
import json
import os
import pty
import re
import select
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time
import unittest
from pathlib import Path
from unittest.mock import Mock, patch

from helpers import ROOT, cli_json, require_tool
from qed import __version__, cli, doctor, paths, runtime, setup_cmd, shell_rc

LIGHT = ["--skip", "lean,python,latex,doctor"]
SKILLS = {"qed-paper", "qed-research", "qed-setup"}


class Onboarding(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.home = self.root / "home"
        self.home.mkdir()
        self.rc = self.home / ".zshrc"
        self.node = shutil.which("node")
        env = patch.dict(os.environ, dict(HOME=str(self.home), PATH="/usr/bin:/bin",
                                          SHELL="/bin/zsh", QED_PYTHON=sys.executable), clear=True)
        env.start()
        self.addCleanup(env.stop)

    def setup_cli(self, *options):
        code, report = cli_json("setup", *LIGHT, *options)
        self.assertEqual(code, 0, report)
        return report

    def files(self):
        return {p.relative_to(self.home): (p.read_bytes() if p.is_file() else None)
                for p in self.home.rglob("*")}

    def wizard(self, answers, *options):
        output = io.StringIO()
        seam = setup_cmd.run_wizard
        read = Mock(side_effect=answers)
        with patch.object(setup_cmd, "is_interactive", return_value=True), \
             patch.object(setup_cmd, "run_wizard", side_effect=lambda *a: seam(*a, input_fn=read)), \
             contextlib.redirect_stdout(output), contextlib.redirect_stderr(output):
            rc = cli.main(["setup", *options])
        return rc, output.getvalue(), [call.args[0] for call in read.call_args_list]

    def test_noninteractive_guards(self):
        for stdin, stdout, flag, env in [
            (False, True, [], {}), (True, False, [], {}),
            (True, True, ["--json"], {}), (True, True, ["--dry-run"], {}), (True, True, ["--yes"], {}),
            (True, True, [], {"CI": "1"}), (True, True, [], {"TERM": "dumb"}),
            (True, True, [], {"QED_NONINTERACTIVE": "1"}),
        ]:
            with self.subTest(flag=flag, env=env, tty=(stdin, stdout)), patch.dict(os.environ, env), \
                 patch.object(sys, "stdin", new=Mock(isatty=lambda: stdin, fileno=lambda: 0)), \
                 patch.object(sys, "stdout", new=Mock(isatty=lambda: stdout, fileno=lambda: 1)), \
                 patch.object(setup_cmd, "run_wizard") as wizard:
                self.assertEqual(cli.main(["setup", *LIGHT, *flag]), 0)
                wizard.assert_not_called()

    def test_explicit_auto_and_omitted_agents(self):
        (self.home / ".claude").mkdir()
        rc, _, prompts = self.wizard(["n"], *LIGHT, "--no-add-path", "--agents", "auto")
        self.assertEqual(rc, 0)
        self.assertEqual(len(prompts), 1)
        rc, output, prompts = self.wizard(["bad-agent", "", "n"], *LIGHT, "--no-add-path")
        self.assertEqual(rc, 0)
        self.assertIn("unknown agent", output)
        self.assertIn("agents=claude", output)
        self.assertEqual(len(prompts), 3)

    def test_decline_preserves_home(self):
        self.rc.write_bytes(b"original\xff")
        before = self.files()
        code, _, prompts = self.wizard(["all", "2", "y", "n"])
        self.assertEqual(code, 0)
        self.assertEqual(len(prompts), 4)
        self.assertEqual(before, self.files())

    def test_interrupt_at_each_prompt(self):
        self.rc.write_bytes(b"original")
        before = self.files()
        for error in (EOFError, KeyboardInterrupt):
            for index in range(4):
                with self.subTest(error=error, index=index):
                    rc, out, prompts = self.wizard([""] * index + [error()])
                    self.assertEqual(rc, 130, out)
                    self.assertEqual(len(prompts), index + 1)
                    self.assertNotIn("Traceback", out)
                    self.assertEqual(before, self.files())

    def test_node_tty_sigint(self):
        if not self.node:
            if require_tool("QED_REQUIRE_NPM"):
                self.fail("node required")
            self.skipTest("node unavailable")
        master, slave = pty.openpty()
        self.addCleanup(os.close, master)
        self.addCleanup(os.close, slave)
        with subprocess.Popen([self.node, ROOT / "bin/qed.js", "setup"], stdin=slave, stdout=slave, stderr=slave,
                              start_new_session=True) as proc:
            try:
                output = b""
                deadline = time.monotonic() + 8
                while b"Agents (Enter" not in output:
                    self.assertTrue(select.select([master], [], [], max(0, deadline - time.monotonic()))[0], output)
                    output += os.read(master, 4096)
                # A signal sent only to the wrapper must not interrupt the prompt.
                proc.send_signal(signal.SIGINT)
                with self.assertRaises(subprocess.TimeoutExpired):
                    proc.wait(timeout=0.25)
                os.killpg(proc.pid, signal.SIGINT)
                self.assertEqual(proc.wait(timeout=5), 130)
                while select.select([master], [], [], 0)[0]:
                    output += os.read(master, 4096)
                self.assertNotIn(b"Traceback", output)
                self.assertEqual({}, self.files())
            finally:
                if proc.poll() is None:
                    os.killpg(proc.pid, signal.SIGKILL)

    def test_partial_doctor_and_strict_standalone(self):
        py = paths.venv_python()
        py.parent.mkdir(parents=True)
        py.write_text("#!/bin/sh\necho 'test SymPy and NumPy environment'\n")
        py.chmod(0o755)
        rc, output, _ = self.wizard(["none", "3", "n", "y"])
        self.assertEqual(rc, 0, output)
        self.assertIn("Partial install:", output)
        self.assertIn("Next steps", output)
        with contextlib.redirect_stdout(io.StringIO()) as output:
            self.assertEqual(cli.main(["setup", "--skip", "lean,latex", "--yes"]), 0)
        self.assertIn("Partial install:", output.getvalue())
        rc, report = cli_json("setup", "--skip", "lean,latex,python")
        self.assertEqual(rc, 0, report)
        for check in report["doctor"]["checks"]:
            if check["id"].split(":")[0] in ("lean", "latex", "python"):
                self.assertFalse(check["required"])
                if not check["ok"]:
                    self.assertEqual(check["detail"], "deferred (skipped by you)")
        self.assertNotIn("deferred", runtime.read_manifest())
        rc, strict = cli_json("doctor")
        self.assertEqual(rc, 1, strict)
        self.assertTrue(next(c for c in strict["checks"] if c["id"] == "lean:project")["required"])

    def test_profile_bytes_roundtrip(self):
        for original in (b"", b"plain\n", b"\xff\xfe\n", b"# a\r\n# b\r\n", b"unterminated", b"\xff\xfe"):
            with self.subTest(data=original):
                self.rc.write_bytes(original)
                status, _ = shell_rc.upsert_path_block("zsh", self.rc, self.home / "bin")
                self.assertEqual(status, "done")
                expected = original + (b"\n" if original and not original.endswith(b"\n") else b"")
                self.assertTrue(self.rc.read_bytes().startswith(expected + shell_rc.START_MARKER))
                if b"\r\n" in original:
                    for shell in ("bash", "zsh"):
                        if shutil.which(shell):
                            out = subprocess.check_output([shell, "-c", '. "$1"; echo "$PATH"', shell, self.rc], text=True)
                            self.assertEqual(out.strip().split(":")[0], str(self.home / "bin"))
                self.assertEqual(shell_rc.remove_path_block(self.rc)[0], "done")
                self.assertEqual(self.rc.read_bytes(), expected)

    def test_repeated_setup_and_source_dedupe_path(self):
        directory = self.home / 'bin with "$`\\*'
        os.environ["QED_BIN_DIR"] = str(directory)
        self.setup_cli("--add-path")
        before = self.rc.read_bytes()
        self.setup_cli("--add-path")
        self.assertEqual(before, self.rc.read_bytes())
        self.assertEqual(before.count(shell_rc.START_MARKER), 1)
        self.assertEqual(runtime.read_manifest()["shell_profiles"], [str(self.rc)])
        path = subprocess.check_output(["bash", "-c", '. "$1"; . "$1"; echo "$PATH"', "bash", self.rc], text=True)
        self.assertEqual(path.strip().split(":"), [str(directory), "/usr/bin", "/bin"])

    def test_symlink_and_mode(self):
        target = self.home / "dotfiles/zsh"
        target.parent.mkdir()
        target.write_bytes(b"original\n")
        target.chmod(0o640)
        self.rc.symlink_to(target)
        self.setup_cli("--add-path")
        self.assertIn(shell_rc.START_MARKER, target.read_bytes())
        for action in ("setup", "uninstall"):
            if action == "uninstall":
                self.assertEqual(cli_json(action)[0], 0)
                self.assertEqual(target.read_bytes(), b"original\n")
            self.assertTrue(self.rc.is_symlink())
            self.assertEqual(stat.S_IMODE(target.stat().st_mode), 0o640)

    def test_unsafe_targets_are_unclaimed(self):
        outside = self.root / "outside"
        self.rc.write_text("keep")
        self.rc.chmod(0o444)
        for scenario in ("read-only", "dangling outside", "outside"):
            with self.subTest(scenario=scenario):
                if scenario == "dangling outside":
                    self.rc.unlink()
                    self.rc.symlink_to(outside)
                if scenario == "outside":
                    outside.write_text("keep")
                report = self.setup_cli("--add-path")
                step = next(s for s in report["steps"] if s["action"] == "shell PATH")
                self.assertEqual(step["status"], "skipped")
                self.assertIn("directly", step["detail"])
                self.assertFalse(runtime.read_manifest().get("shell_profiles"))
                if self.rc.exists():
                    self.assertEqual(self.rc.read_text(), "keep")
                else:
                    self.assertFalse(outside.exists())

    def test_bad_markers(self):
        start, end = shell_rc.START_MARKER, shell_rc.END_MARKER
        for markers in ((start,), (end,), (end, start), (start, end, start, end), (start, start, end)):
            original = b"\n".join(markers)
            self.rc.write_bytes(original)
            for outcome in (shell_rc.upsert_path_block("zsh", self.rc, paths.bin_dir()),
                            shell_rc.remove_path_block(self.rc)):
                self.assertEqual(outcome[0], "skipped")
                self.assertIn("unbalanced or duplicated", outcome[1])
                self.assertEqual(self.rc.read_bytes(), original)

    def test_fish_conf_d_only(self):
        os.environ["SHELL"] = "/bin/fish"
        config = self.home / ".config/fish/config.fish"
        config.parent.mkdir(parents=True)
        config.write_text("# keep")
        self.setup_cli("--add-path")
        snippet = config.parent / "conf.d/qed.fish"
        self.assertIn(b"contains --", snippet.read_bytes())
        self.assertEqual(cli_json("uninstall")[0], 0)
        self.assertFalse(snippet.exists())
        self.assertEqual(config.read_text(), "# keep")
        existing = self.home / "dotfile.fish"
        existing.write_bytes(b"# personal config\n")
        snippet.symlink_to(existing)
        self.setup_cli("--add-path")
        self.assertIn(shell_rc.START_MARKER, existing.read_bytes())
        self.assertEqual(cli_json("uninstall")[0], 0)
        self.assertTrue(snippet.is_symlink())
        self.assertEqual(existing.read_bytes(), b"# personal config\n")
        snippet.unlink()
        snippet.parent.rmdir()
        snippet.parent.symlink_to(self.root)
        self.setup_cli("--add-path")
        self.assertFalse((self.root / "qed.fish").exists())

    def test_shell_detection_and_explicit_opt_in(self):
        for value in ("", "/bin/nu", "/bin/tcsh", "/bin/csh"):
            self.assertIsNone(shell_rc.detect_shell_target(value))
            os.environ["SHELL"] = value
            self.setup_cli("--add-path")
            self.assertFalse(runtime.read_manifest().get("shell_profiles"))
        os.environ["SHELL"] = "/bin/zsh"
        self.setup_cli()
        self.assertFalse(self.rc.exists())
        self.assertEqual(shell_rc.detect_shell_target(zdotdir=str(self.root))[1], self.root / ".zshrc")
        self.assertEqual(shell_rc.detect_shell_target("bash", "Linux")[1], self.home / ".bashrc")
        for existing, expected in [(None, ".bash_profile"), (".profile", ".profile"), (".bash_login", ".bash_login"),
                                   (".bash_profile", ".bash_profile")]:
            if existing:
                (self.home / existing).touch()
            self.assertEqual(shell_rc.detect_shell_target("bash", "Darwin")[1], self.home / expected)

    def test_foreign_qed_uses_fallback(self):
        foreign = paths.bin_dir() / "qed"
        foreign.parent.mkdir(parents=True)
        foreign.write_text("foreign")
        rc, out, prompts = self.wizard(["y", "y"], *LIGHT, "--agents", "none")
        self.assertEqual(rc, 0, out)
        self.assertIn(str(paths.tools_bin()), prompts[0])
        self.assertIn("$HOME/.qed/bin", self.rc.read_text())
        self.assertNotIn(".local/bin", self.rc.read_text())
        self.assertEqual(foreign.read_text(), "foreign")

    def test_selective_uninstall_and_retry_failed_cleanup(self):
        self.rc.write_text("# keep\n")
        self.setup_cli("--add-path", "--agents", "claude")
        installed = self.rc.read_bytes()
        for flags in ([], ["--purge"]):
            self.assertEqual(cli_json("uninstall", "--agents", "claude", *flags)[0], 0)
            self.assertEqual(self.rc.read_bytes(), installed)
            self.assertEqual(runtime.read_manifest()["shell_profiles"], [str(self.rc)])
        self.rc.write_bytes(installed + shell_rc.END_MARKER)
        self.assertEqual(cli_json("uninstall", "--purge")[0], 0)
        self.assertEqual(runtime.read_manifest()["shell_profiles"], [str(self.rc)])
        self.rc.write_bytes(installed)
        self.assertEqual(cli_json("uninstall")[0], 0)
        self.assertEqual(self.rc.read_text(), "# keep\n")
        self.assertFalse(paths.install_manifest().exists())

    def test_retry_uninstall_preserves_external_skill_ownership(self):
        dest = self.home / ".claude/skills/qed-paper"
        shutil.copytree(ROOT / "skills/qed-paper", dest)
        self.setup_cli("--skip", "agents,lean,latex,python,doctor", "--add-path")
        self.rc.write_bytes(self.rc.read_bytes() + shell_rc.END_MARKER)
        self.assertEqual(cli_json("uninstall")[0], 0)
        manifest = runtime.read_manifest()
        self.assertTrue(manifest.get("skills_managed_externally"))
        self.assertEqual(manifest.get("shell_profiles"), [str(self.rc)])
        self.rc.write_bytes(self.rc.read_bytes().removesuffix(shell_rc.END_MARKER))
        rc, dry = cli_json("uninstall", "--dry-run")
        self.assertEqual(rc, 0, dry)
        self.assertFalse(any(s["action"] == "remove" and str(dest) in s["detail"] for s in dry["steps"]))
        self.assertEqual(cli_json("uninstall")[0], 0)
        self.assertTrue((dest / "SKILL.md").is_file())
        # A subsequent uninstall after install.json is gone must still not touch the external skill.
        rc, dry2 = cli_json("uninstall", "--dry-run")
        self.assertEqual(rc, 0, dry2)
        self.assertFalse(any(s["action"] == "remove" and str(dest) in s["detail"] for s in dry2["steps"]))
        self.assertEqual(cli_json("uninstall")[0], 0)
        self.assertTrue((dest / "SKILL.md").is_file())

    def test_foreign_qed_fallback_wins_and_doctor_accepts_it(self):
        foreign = paths.bin_dir() / "qed"
        foreign.parent.mkdir(parents=True)
        foreign.write_text("#!/bin/sh\necho foreign\n")
        foreign.chmod(0o755)
        os.environ["PATH"] = f"{paths.bin_dir()}:{paths.tools_bin()}:/usr/bin:/bin"
        self.setup_cli("--skip", "agents,lean,latex,python,doctor", "--add-path")
        for shell in ("bash", "zsh"):
            if not shutil.which(shell):
                continue
            out = subprocess.check_output(
                [shell, "-c", '. "$1"; . "$1"; command -v qed; qed --version; echo "$PATH"', shell, self.rc],
                env=os.environ, text=True,
            ).splitlines()
            self.assertEqual(out[0], str(paths.tools_bin() / "qed"))
            self.assertEqual(out[1], f"qed {__version__}")
            self.assertEqual(out[2].split(":").count(str(paths.tools_bin())), 1, (shell, out[2]))
        # Doctor accepts ~/.qed/bin when it actually wins on user PATH, and preserves --skip agents in cli fix when shadowed.
        os.environ["PATH"] = f"{paths.tools_bin()}:{paths.bin_dir()}:/usr/bin:/bin"
        checks = {c["id"]: c for c in doctor.collect(quick=True)["checks"]}
        self.assertTrue(checks["cli:on_path"]["ok"])
        os.environ["PATH"] = f"{paths.bin_dir()}:/usr/bin:/bin"
        checks = {c["id"]: c for c in doctor.collect(quick=True)["checks"]}
        self.assertFalse(checks["cli:on_path"]["ok"])
        self.assertIn("--skip agents,", checks["cli:on_path"]["fix"])

    def test_deferred_lean_skips_running_lake(self):
        base = paths.lean_base()
        base.mkdir(parents=True)
        (base / "lakefile.toml").write_text('name = "research"\n')
        marker = self.root / "lake-called"
        tools = self.root / "fake-tools"
        tools.mkdir()
        lake = tools / "lake"
        lake.write_text(f"#!/bin/sh\ntouch {marker}\nexit 0\n")
        lake.chmod(0o755)
        os.environ["PATH"] = f"{tools}:/usr/bin:/bin"
        rc, report = cli_json("setup", "--yes", "--skip", "agents,cli,lean,latex,python")
        self.assertEqual(rc, 0, report)
        self.assertFalse(marker.exists())
        tc = next(c for c in report["doctor"]["checks"] if c["id"] == "lean:toolchain")
        self.assertFalse(tc["required"])
        self.assertEqual(tc["detail"], "deferred (skipped by you)")

    def test_external_skills_and_single_manifest_save(self):
        agent = self.home / ".claude"
        agent.mkdir()
        with patch.object(setup_cmd, "_save_manifest", wraps=setup_cmd._save_manifest) as save:
            self.setup_cli("--yes", "--skip", "agents,lean,latex,python,doctor", "--add-path")
            save.assert_called_once()
        self.assertTrue(runtime.read_manifest()["skills_managed_externally"])
        self.assertEqual(list(agent.iterdir()), [])
        check = next(c for c in doctor.collect(quick=True)["checks"] if c["id"] == "agent:claude")
        self.assertTrue(check["ok"])
        self.assertIn("managed externally", check["detail"])
        self.setup_cli("--agents", "claude")
        self.assertFalse(runtime.read_manifest().get("skills_managed_externally"))
        self.assertTrue((agent / "skills/qed-setup/SKILL.md").exists())

    def test_skip_preserves_symlinked_skills(self):
        link = self.home / ".claude/skills/qed-paper"
        link.parent.mkdir(parents=True)
        link.symlink_to(ROOT / "skills/qed-paper")
        self.setup_cli("--skip", "agents,lean,latex,python,doctor")
        self.assertEqual(runtime.read_manifest()["skills"], {})
        self.assertTrue(link.is_symlink())
        self.assertEqual(list(link.parent.iterdir()), [link])
        self.assertEqual(cli_json("uninstall")[0], 0)
        self.assertTrue(link.is_symlink())

    def test_manifest_field_types_and_plugin_cache_path_filter(self):
        paths.qed_home().mkdir()
        for profiles, expected in [("string", []), (["", 5, "/valid"], ["/valid"])]:
            paths.install_manifest().write_text(json.dumps(dict(shell_profiles=profiles, skills_managed_externally="yes")))
            self.assertEqual(runtime.read_manifest()["shell_profiles"], expected)
            self.assertFalse(runtime.read_manifest().get("skills_managed_externally"))
        for location in (".claude/plugins/example/bin", "custom/plugins/cache/example/bin"):
            directory = self.home / location
            directory.mkdir(parents=True)
            (directory / "qed").symlink_to(ROOT / "bin/qed")
            with patch.dict(os.environ, PATH=f"{directory}:/usr/bin:/bin"):
                self.assertIsNone(setup_cmd.find_external_qed())
                self.assertNotIn(directory, dict(paths.user_path_dirs(persistent=True)))


class Distribution(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.temp = Path(tmp.name)
        home = self.temp / "home"
        home.mkdir()
        self.env = dict(os.environ, HOME=str(home), QED_HOME=str(home / ".qed"), QED_BIN_DIR=str(home / ".local/bin"),
                        CLAUDE_CONFIG_DIR=str(home / ".claude"), CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC="1",
                        npm_config_cache=str(self.temp / "npm-cache"), QED_PYTHON=sys.executable)

    def command(self, *argv, cwd=ROOT):
        result = subprocess.run(argv, cwd=cwd, env=self.env, text=True, capture_output=True, timeout=120)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        return result.stdout

    def require_npm(self):
        if not shutil.which("npm"):
            if require_tool("QED_REQUIRE_NPM"):
                self.fail("npm required")
            self.skipTest("npm unavailable")

    def test_plugin_manifests(self):
        plugin = json.loads((ROOT / ".claude-plugin/plugin.json").read_text())
        marketplace = json.loads((ROOT / ".claude-plugin/marketplace.json").read_text())
        entry, = marketplace["plugins"]
        self.assertNotIn("version", marketplace)
        self.assertEqual(entry["source"], "./")
        self.assertEqual(entry["description"], plugin["description"])
        self.assertEqual(entry["name"], plugin["name"])
        self.assertEqual(plugin["version"], __version__)
        self.assertEqual(plugin["version"], json.loads((ROOT / "package.json").read_text())["version"])
        self.assertEqual({p.parent.name for p in (ROOT / "skills").glob("*/SKILL.md")}, SKILLS)

    def test_pack_excludes_plugin_and_matches_runtime(self):
        self.require_npm()
        files = json.loads((ROOT / "package.json").read_text())["files"]
        self.assertEqual({f for f in files if not f.startswith("!")}, set(runtime.BUNDLE))
        package, = json.loads(self.command("npm", "pack", "--json", "--pack-destination", self.temp))
        self.assertFalse(any(".claude-plugin" in Path(f["path"]).parts for f in package["files"]))

    @unittest.skipUnless(shutil.which("claude"), "Claude CLI unavailable")
    def test_live_plugin_install(self):
        self.command("claude", "plugin", "validate", ".")
        source = self.temp / "marketplace"
        source.mkdir()
        for name in (".claude-plugin", *runtime.BUNDLE):
            path = ROOT / name
            (shutil.copytree if path.is_dir() else shutil.copy2)(path, source / name)
        self.command("claude", "plugin", "marketplace", "add", "./", cwd=source)
        self.command("claude", "plugin", "install", "qed@qed", cwd=source)
        plugins = json.loads(self.command("claude", "plugin", "list", "--json", cwd=source))
        installed = next(p for p in plugins if p["id"] == "qed@qed")
        self.assertTrue(installed["enabled"])
        self.assertEqual(installed["version"], __version__)
        location = Path(installed["installPath"]).resolve()
        self.assertTrue(location.is_relative_to(Path(self.env["CLAUDE_CONFIG_DIR"]).resolve()))
        self.assertEqual({p.parent.name for p in location.glob("skills/*/SKILL.md")}, SKILLS)

    def test_skill_version_and_setup_commands(self):
        skills = list((ROOT / "skills").glob("*/SKILL.md"))
        for path in [*skills, ROOT / "src/qed/doctor.py"]:
            text = path.read_text()
            if path in skills:
                minimum = re.search(r"Requires QED CLI >= (\d+\.\d+\.\d+)", text)
                self.assertIsNotNone(minimum, path)
                self.assertLessEqual(tuple(map(int, minimum[1].split("."))), tuple(map(int, __version__.split("."))))
                self.assertIn("~/.qed/bin/qed", text)
            for command in re.findall(r'(?:\bqed|qed-agents(?:@latest)?|\bqed") setup\b[^\n`"]*', text):
                self.assertRegex(command, r"--(?:yes|dry-run)\b", path)
        bootstrap = (ROOT / "skills/qed-setup/SKILL.md").read_text()
        self.assertIn("npx -y qed-agents@latest setup --yes --skip agents", bootstrap)
        self.assertIn(f"refs/tags/v{__version__}.tar.gz", bootstrap)
        self.assertNotIn("git clone", bootstrap)

    def test_offline_npx_persistence(self):
        self.require_npm()
        self.assertIn("offline persistence checks", self.command("./scripts/verify-npm-package.sh"))

    def test_tarball_bootstrap_survives_extraction_cleanup(self):
        source = self.temp / "release"
        source.mkdir()
        archive = self.temp / "source.tar"
        self.command("git", "archive", "--format=tar", "-o", archive, "HEAD", "--", *runtime.BUNDLE)
        self.command("tar", "xf", archive, "-C", source)
        # Exercise the code under test even when running from an uncommitted checkout.
        changed = self.command("git", "diff", "--name-only", "-z", "HEAD", "--", *runtime.BUNDLE)
        added = self.command("git", "ls-files", "--others", "--exclude-standard", "-z", "--", *runtime.BUNDLE)
        for name in filter(None, (changed + added).split("\0")):
            if (ROOT / name).is_file():
                (source / name).parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(ROOT / name, source / name)
            else:
                (source / name).unlink(missing_ok=True)
        self.env["PATH"] = "/usr/bin:/bin"
        self.command(source / "bin/qed", "setup", "--yes", "--skip", "agents,lean,python,latex,doctor")
        shutil.rmtree(source)
        archive.unlink()
        app = Path(self.env["QED_HOME"]) / "app"
        manifest = json.loads((app.parent / "install.json").read_text())
        self.assertEqual(manifest["runtime_mode"], "app")
        for directory in (app.parent / "bin", Path(self.env["QED_BIN_DIR"])):
            self.assertEqual((directory / "qed").resolve(strict=True), (app / "bin/qed").resolve(strict=True))
            self.assertEqual(self.command(directory / "qed", "--version").strip(), f"qed {__version__}")


class ReleaseWorkflow(unittest.TestCase):
    @staticmethod
    def workflow(name):
        path = ROOT / ".github/workflows" / name
        try:
            import yaml
        except ImportError:
            # macOS system Python lacks PyYAML. Ruby ships a YAML parser.
            return json.loads(subprocess.check_output(["ruby", "-ryaml", "-rjson", "-e",
                              "puts JSON.generate(YAML.safe_load(File.read(ARGV.first)))", path], text=True))
        return yaml.safe_load(path.read_text())

    def test_tag_and_ancestry_gate(self):
        publish = self.workflow("publish.yml")
        tag, = publish["on"]["push"]["tags"]
        self.assertEqual(tag, "v[0-9]+.[0-9]+.[0-9]+")
        for name, matches in [("v0.1.2", True), ("v1.12.30", True), ("vfoo", False), ("v0.2.0-rc1", False)]:
            self.assertEqual(bool(re.fullmatch(tag.replace(".", r"\."), name)), matches)
        jobs = publish["jobs"]
        steps = jobs["tag-check"]["steps"]
        script = "\n".join(s.get("run", "") for s in steps)
        for token in ("GITHUB_REF_NAME", 'f"v{version}"', "package.json", "src/qed/__init__.py",
                      ".claude-plugin/plugin.json", "git merge-base --is-ancestor HEAD origin/main"):
            self.assertIn(token, script)
        self.assertEqual(steps[0]["with"]["fetch-depth"], 0)
        self.assertEqual(jobs["verify"]["uses"], "./.github/workflows/release-verify.yml")
        self.assertEqual(jobs["verify"]["needs"], ["tag-check"])

    def test_release_job_permissions(self):
        pub = self.workflow("publish.yml")
        self.assertEqual(set(pub["on"]), {"push"})
        self.assertEqual(set(pub["on"]["push"]), {"tags"})
        self.assertEqual(set(self.workflow("release-verify.yml")["on"]), {"workflow_dispatch", "schedule", "workflow_call"})
        self.assertEqual(pub["permissions"], {"contents": "read"})
        jobs = pub["jobs"]
        self.assertEqual([name for name, j in jobs.items() if j.get("permissions", {}).get("id-token") == "write"],
                         ["publish-npm"])
        npm = jobs["publish-npm"]
        self.assertEqual(npm["environment"], "npm")
        self.assertEqual(set(npm["needs"]), {"tag-check", "verify"})
        self.assertEqual(npm["permissions"], {"contents": "read", "id-token": "write"})
        actions = [s["uses"] for s in npm["steps"] if "uses" in s]
        self.assertTrue(actions)
        for action in actions:
            self.assertRegex(action, r"^actions/(checkout|setup-node)@[0-9a-f]{40}$")
        self.assertEqual(next(s["with"]["node-version"] for s in npm["steps"] if "setup-node@" in s.get("uses", "")), "24")
        release = jobs["github-release"]
        self.assertEqual(release["needs"], ["publish-npm"])
        self.assertEqual(release["permissions"], {"contents": "write"})
        self.assertIn("--generate-notes", str(release["steps"]))

    def test_publish_registry_guard(self):
        steps = self.workflow("publish.yml")["jobs"]["publish-npm"]["steps"]
        shell = "\n".join(s.get("run", "") for s in steps)
        check = shell.index('npm view "qed-agents@${VERSION}" version')
        publish = shell.index("npm publish --provenance --access public --ignore-scripts")
        self.assertLess(check, publish)
        self.assertIn("exit 1", shell[check:publish])
        self.assertIn("E404", shell[check:publish])
        self.assertIn("11.5.1", shell[:publish])
