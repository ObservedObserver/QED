"""Check the documentation against the files, host registry and CLI it describes."""

import contextlib
import io
import json
import os
import re
import subprocess
import unittest
from pathlib import Path
from urllib.parse import unquote, urlsplit

from helpers import ROOT
from qed import cli
from qed.harnesses import HARNESSES


README = ROOT / "README.md"
DOCS = ROOT / "docs"
SKILLS = ROOT / "skills"
FENCE = re.compile(r"^ {0,3}(`{3,}|~{3,})(.*)$")
CODE = re.compile(r"(?<!`)(`+)(?!`)(.+?)(?<!`)\1(?!`)", re.S)
ENV_ASSIGN = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*=")
REDIR_OP = re.compile(r"^(?:\d+)?(?:>>?|<|>&|&>)$")
LOCAL_NOTE_PREFIX = b"> **Local Note (do not commit this line):**"


def blocks(path):
    """Yield prose and fenced blocks, retaining their language."""
    fence = language = ""
    lines = []
    for line in path.read_text(encoding="utf-8").splitlines():
        boundary = FENCE.match(line)
        if boundary and not fence:
            yield "", "\n".join(lines)
            fence, info = boundary.groups()
            language = info.strip().split(maxsplit=1)[0] if info.strip() else "text"
            lines = []
        elif boundary and boundary[1].startswith(fence) and not boundary[2].strip():
            yield language, "\n".join(lines)
            fence = language = ""
            lines = []
        else:
            lines.append(line)
    yield language, "\n".join(lines)


def prose(path):
    return "\n".join(body for language, body in blocks(path) if not language)


def links(body):
    """Extract Markdown link destinations, supporting balanced nested parentheses."""
    text = CODE.sub("code", body)
    out = []
    pos = 0
    while True:
        marker = text.find("](", pos)
        if marker < 0:
            break
        # Confirm a matching '[' precedes ']' on the same paragraph (no unescaped newline break).
        open_b = text.rfind("[", 0, marker)
        if open_b < 0 or "\n\n" in text[open_b:marker]:
            pos = marker + 2
            continue
        i = marker + 2
        while i < len(text) and text[i] in " \t\r\n":
            i += 1
        if "\n\n" in text[marker + 2:i]:
            pos = marker + 2
            continue
        if i >= len(text):
            break
        if text[i] == "<":
            end = text.find(">", i + 1)
            if end < 0 or "\n" in text[i:end]:
                pos = marker + 2
                continue
            out.append(text[i + 1:end])
            pos = end + 1
            continue
        start = i
        depth = 0
        while i < len(text):
            ch = text[i]
            if ch == "\\" and i + 1 < len(text):
                i += 2
                continue
            if ch == "(":
                depth += 1
            elif ch == ")":
                if depth == 0:
                    break
                depth -= 1
            elif ch in " \t\r\n" and depth == 0:
                break
            i += 1
        if i > start:
            out.append(text[start:i])
        pos = i + 1
    return out


def strip_markdown_emphasis(text):
    """Strip inline Markdown emphasis outside code spans while keeping identifier underscores."""
    parts = []
    last = 0
    for m in CODE.finditer(text):
        parts.append((False, text[last:m.start()]))
        parts.append((True, m[2]))
        last = m.end()
    parts.append((False, text[last:]))

    cleaned = []
    for is_code, chunk in parts:
        if is_code:
            cleaned.append(chunk)
            continue
        s = re.sub(r"\[([^\]]*)\]\([^)]+\)", r"\1", chunk)
        for _ in range(3):
            s = re.sub(r"\*\*(.+?)\*\*", r"\1", s)
            s = re.sub(r"__(.+?)__", r"\1", s)
            s = re.sub(r"~~(.+?)~~", r"\1", s)
            s = re.sub(r"(?<!\*)\*([^*]+?)\*(?!\*)", r"\1", s)
            s = re.sub(r"(?<!\w)_([^_]+?)_(?!\w)", r"\1", s)
        cleaned.append(s)
    return "".join(cleaned)


def heading_slugs(path):
    """GitHub ATX heading IDs, including duplicate suffixes. Flag math as ambiguous."""
    return heading_slugs_from_text(prose(path))


def heading_slugs_from_text(text):
    headings = {}
    for title in re.findall(r"^ {0,3}#{1,6}[ \t]+(.+)$", text, re.M):
        title = re.sub(r"\s+#+\s*$", "", title.strip())
        label = strip_markdown_emphasis(title)
        base = re.sub(r"[^\w -]", "", label.lower()).replace(" ", "-")
        slug = base
        suffix = 0
        while slug in headings:
            suffix += 1
            slug = f"{base}-{suffix}"
        headings[slug] = "$" in title
    return headings


def shell_examples(path):
    for language, body in blocks(path):
        if language in ("sh", "bash"):
            yield from body.replace("\\\n", " ").splitlines()
        elif not language:
            yield from (span[2] for span in CODE.finditer(body))


def tokenize_shell(line):
    """Tokenize a POSIX shell line into (value, is_unquoted_operator) tuples."""
    tokens = []
    buf = []
    has_word = False
    quote = None
    i = 0
    n = len(line)
    while i < n:
        ch = line[i]
        if quote:
            if quote == '"' and ch == "\\" and i + 1 < n and line[i + 1] in '"\\$`\n':
                buf.append(line[i + 1])
                i += 2
            elif ch == quote:
                quote = None
                i += 1
            else:
                buf.append(ch)
                i += 1
            continue
        if ch == "#" and not has_word:
            break
        if ch in " \t\r\n":
            if has_word:
                tokens.append(("".join(buf), False))
                buf = []
                has_word = False
            i += 1
            continue
        if ch in "'\"":
            quote = ch
            has_word = True
            i += 1
            continue
        if ch == "\\" and i + 1 < n:
            buf.append(line[i + 1])
            has_word = True
            i += 2
            continue
        # Detect unquoted shell operators and fd-prefixed redirections (e.g. 2>, 2>&1, >>, &&, ||).
        if ch in ";&|<>":
            # Attach a preceding bare digits token directly to '>' or '<' (e.g. 2>/dev/null).
            if has_word and ch in "<>" and "".join(buf).isdigit():
                op = "".join(buf)
                buf = []
                has_word = False
            else:
                if has_word:
                    tokens.append(("".join(buf), False))
                    buf = []
                    has_word = False
                op = ""
            j = i
            while j < n and line[j] in ";&|<>":
                j += 1
            op += line[i:j]
            # Handle >&N / <&N without consuming the following word as a filename.
            if op.endswith((">&", "<&")):
                k = j
                while k < n and (line[k].isdigit() or line[k] == "-"):
                    k += 1
                if k > j:
                    op += line[j:k]
                    j = k
            tokens.append((op, True))
            i = j
            continue
        buf.append(ch)
        has_word = True
        i += 1
    if has_word:
        tokens.append(("".join(buf), False))
    return tokens


def cli_arguments(example):
    """Extract QED calls in command position, handling env assignments and shell redirections."""
    if "qed" not in example:
        return
    tokens = tokenize_shell(example)
    cmd = []
    skip_next = False
    for value, is_op in [*tokens, (";", True)]:
        if is_op and re.fullmatch(r"[;&|]+", value):
            yield from _extract_qed_args(cmd)
            cmd = []
            skip_next = False
            continue
        if skip_next:
            skip_next = False
            continue
        if is_op:
            if REDIR_OP.match(value):
                skip_next = True
            continue
        cmd.append(value)


def _extract_qed_args(words):
    i = 0
    while i < len(words) and (ENV_ASSIGN.match(words[i]) or words[i] == "env"):
        i += 1
    words = words[i:]
    if not words:
        return
    if Path(words[0]).name == "qed" and len(words) > 1:
        yield words[1:]
    elif words[0] == "npx":
        for idx, arg in enumerate(words[1:], 1):
            if re.fullmatch(r"qed-agents(?:@\S+)?", arg) or arg == "qed":
                yield words[idx + 1:]
                break


class Documentation(unittest.TestCase):
    def test_markdown_links_anchors_and_skill_containment(self):
        for path in [README, ROOT / "examples/README.md", *DOCS.glob("*.md"), *SKILLS.rglob("*.md")]:
            body = prose(path)
            skill = SKILLS / path.relative_to(SKILLS).parts[0] if path.is_relative_to(SKILLS) else None
            for target in links(body):
                with self.subTest(source=path.relative_to(ROOT), target=target):
                    url = urlsplit(target)
                    if url.scheme in {"http", "https", "mailto"} or (not url.scheme and url.netloc):
                        continue
                    self.assertFalse(url.scheme, "unexpected local link scheme")
                    dest = (path.parent / unquote(url.path)).resolve() if url.path else path
                    self.assertTrue(dest.exists(), dest)
                    if skill:
                        self.assertTrue(dest.is_relative_to(skill), "link leaves installed skill")
                    if url.fragment and dest.suffix == ".md":
                        headings = heading_slugs(dest)
                        anchor = unquote(url.fragment)
                        self.assertIn(anchor, headings, f"unknown heading in {dest.name}")
                        self.assertFalse(headings[anchor], "use a heading without math as the link target")
            if skill:
                full_text = path.read_text(encoding="utf-8")
                for span in CODE.finditer(body):
                    for ref in re.findall(r"(?:[\w./-]+/)?references/[\w./-]+\.md\b", span[2]):
                        with self.subTest(source=path.name, reference=ref):
                            dest = (skill / ref).resolve()
                            self.assertTrue(dest.is_relative_to(skill), "reference leaves installed skill")
                            self.assertTrue(dest.is_file(), dest)
                for rel in re.findall(r"""(?:^|[\s"'(\[`])((?:[\w.-]+/)*\.\./[\w./-]+)""", full_text):
                    with self.subTest(source=path.relative_to(ROOT), rel=rel):
                        self.assertTrue((path.parent / rel).resolve().is_relative_to(skill), rel)

    def test_hosts_doc_covers_all_harnesses_and_legacy_paths(self):
        hosts_text = prose(DOCS / "hosts.md")
        rows = [line.split("|")[1:-1] for line in hosts_text.splitlines() if line.startswith("|")]
        for host in HARNESSES.values():
            with self.subTest(host=host.id):
                selector = rf"(?:--agents {re.escape(host.id)}(?![\w,-])|`{re.escape(host.id)}`)"
                matches = [cells for cells in rows if cells and re.search(selector, cells[0])]
                self.assertEqual(len(matches), 1, "expected a matrix row for this selector")
                locations = [m[2] for m in CODE.finditer(matches[0][1])]
                for directory in [host.skills_dir, *(d for _, d in host.legacy_skills_dirs)]:
                    self.assertIn(directory, locations)
        index = links(prose(DOCS / "README.md"))
        for target in ["hosts.md", "architecture.md", "audit.md", "../README.md", "../examples/README.md",
                       *("../" + p.relative_to(ROOT).as_posix() for p in SKILLS.glob("*/SKILL.md"))]:
            self.assertIn(target, index)

    def test_documented_cli_commands_parse_and_cover_all_commands(self):
        parser = cli.build_parser()
        for path in [README, DOCS / "hosts.md"]:
            for example in shell_examples(path):
                with self.subTest(source=path.name, example=example):
                    for args in cli_arguments(example):
                        self.assertTrue(args, "missing QED command")
                        if not args[0].startswith("-"):
                            self.assertIn(args[0], cli.COMMANDS)
                        stderr = io.StringIO()
                        with contextlib.redirect_stderr(stderr), contextlib.redirect_stdout(io.StringIO()):
                            try:
                                parser.parse_args(args)
                            except SystemExit as error:
                                self.assertEqual(error.code, 0, stderr.getvalue())
        section = prose(README).split("## Commands at a glance\n", 1)[1].split("\n## ", 1)[0]
        seen = {args[0] for row in section.splitlines() if row.startswith("|")
                for span in CODE.finditer(row) for args in cli_arguments(span[2])}
        self.assertEqual(seen, set(cli.COMMANDS))

    def test_version_parity_and_tracked_leak_scan(self):
        version = json.loads((ROOT / "package.json").read_text())["version"]
        minor = ".".join(version.split(".")[:2])
        readme_text = README.read_text(encoding="utf-8")
        readme_versions = re.findall(r"\bv(\d+\.\d+)(?![\d.])", readme_text)
        self.assertEqual(set(readme_versions), {minor})
        # Reject stale QED patch versions like v0.1.9 in README.
        for match in re.findall(r"\bv(0\.\d+(?:\.\d+)?)\b", readme_text):
            self.assertTrue(match == minor or match.startswith(minor + "."), f"stale QED version v{match}")
        # Verify archive tag and every live-verified host matrix row in docs/hosts.md match package version.
        hosts_text = (DOCS / "hosts.md").read_text(encoding="utf-8")
        self.assertEqual(set(re.findall(r"refs/tags/v(\d+\.\d+\.\d+)\.tar\.gz", hosts_text)), {version})
        matrix_rows = [line.split("|")[1:-1] for line in prose(DOCS / "hosts.md").splitlines()
                       if line.startswith("|") and "--agents " in line]
        self.assertEqual(len(matrix_rows), len(HARNESSES))
        stamped_rows = 0
        for row in matrix_rows:
            live_cell = row[3].strip()
            if live_cell.startswith(("Not live-tested", "N/A")):
                continue
            stamped_rows += 1
            self.assertEqual(set(re.findall(r"QED (\d+\.\d+\.\d+)\b", live_cell)), {version},
                             f"live-verified row must stamp QED {version}: {row[0].strip()}")
        self.assertGreaterEqual(stamped_rows, 2)

        # Include files awaiting their first commit as well as tracked working copies.
        listing = subprocess.check_output(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"],
                                          cwd=ROOT)
        names = set(filter(None, listing.split(b"\0")))
        for pattern in ("README.md", "docs/*.md", "skills/**/*.md", "src/**/*.py", "bin/*"):
            names.update(os.fsencode(p.relative_to(ROOT)) for p in ROOT.glob(pattern))
        private_dir = b"internal" + b"-docs"
        private_path = re.compile(rb"/(?:Users/|home/[\w.-]+)")
        for name in sorted(names):
            path = ROOT / os.fsdecode(name)
            if not (path.is_symlink() or path.is_file()):
                continue
            with self.subTest(file=os.fsdecode(name)):
                data = os.fsencode(os.readlink(path)) if path.is_symlink() else path.read_bytes()
                if name == b".gitignore":
                    # The literal exclusion is the reason local notes stay out of git.
                    data = b"\n".join(line for line in data.splitlines() if line != private_dir + b"/")
                elif name == b"AGENTS.md":
                    # Exempt ONLY the private-dir tokens on the single local-note line; still scan it for home paths.
                    lines = []
                    exempted = False
                    for idx, line in enumerate(data.splitlines()):
                        if idx <= 5 and not exempted and line.startswith(LOCAL_NOTE_PREFIX):
                            exempted = True
                            line = line.replace(private_dir, b"")
                        lines.append(line)
                    data = b"\n".join(lines)
                self.assertNotIn(private_dir, name)
                self.assertNotRegex(name, private_path)
                self.assertFalse(private_dir in data, "private documentation reference")
                self.assertIsNone(private_path.search(data), "absolute home directory")

    def test_doc_parsers_handle_adversarial_edge_cases(self):
        # Env prefixes, quoted --opt=value, quoted angle brackets, and fd redirections.
        self.assertEqual(list(cli_arguments("CI=1 qed ghost")), [["ghost"]])
        self.assertEqual(list(cli_arguments('qed init --problem "<" --ghost')),
                         [["init", "--problem", "<", "--ghost"]])
        self.assertEqual(list(cli_arguments('qed init --problem="two words" --ghost')),
                         [["init", "--problem=two words", "--ghost"]])
        self.assertEqual(list(cli_arguments("qed doctor --quick > doctor.json")),
                         [["doctor", "--quick"]])
        self.assertEqual(list(cli_arguments("qed doctor --quick 2>/dev/null")),
                         [["doctor", "--quick"]])
        # Emphasis in headings strips cleanly while keeping code-span underscores.
        slugs = heading_slugs_from_text("## Use _Lean_\n\n## `source_scan`")
        self.assertIn("use-lean", slugs)
        self.assertIn("source_scan", slugs)
        # Nested parentheses and line-wrapped link destinations are extracted completely.
        self.assertEqual(links("[broken](dir/file(a(b)).md)"), ["dir/file(a(b)).md"])
        self.assertEqual(links("[bad](\nmissing-round2.md)"), ["missing-round2.md"])
