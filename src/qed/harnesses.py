"""Agent skill locations and detection rules for user-level installs."""

from __future__ import annotations

import re
from dataclasses import dataclass
from pathlib import Path

from . import paths


@dataclass(frozen=True)
class Harness:
    id: str
    label: str
    bins: tuple[str, ...]
    detect_paths: tuple[str, ...]
    skills_dir: str
    doc_url: str
    legacy_skills_dirs: tuple[tuple[str, str], ...] = ()


HARNESSES = {h.id: h for h in (
    Harness("claude", "Claude Code", ("claude",), ("~/.claude",), "~/.claude/skills",
            "https://code.claude.com/docs/en/skills"),
    Harness("codex", "Codex", ("codex",), ("~/.codex",), "~/.codex/skills",
            "https://developers.openai.com/codex/skills"),
    Harness("antigravity", "Antigravity", ("agy", "antigravity"),
            ("~/.gemini/config", "~/.gemini/antigravity", "~/.antigravity"), "~/.gemini/config/skills",
            "https://antigravity.google/docs/skills", (("~/.gemini/antigravity", "~/.gemini/antigravity/skills"),)),
    Harness("cursor", "Cursor", ("cursor", "cursor-agent"), ("~/.cursor",), "~/.cursor/skills",
            "https://cursor.com/docs/skills"),
    Harness("gemini", "Gemini CLI", ("gemini",), ("~/.gemini/settings.json", "~/.gemini/extensions", "~/.gemini/skills"),
            "~/.gemini/skills", "https://geminicli.com/docs/cli/skills/"),
    Harness("opencode", "OpenCode", ("opencode",), ("~/.config/opencode", "~/.opencode"), "~/.config/opencode/skills",
            "https://opencode.ai/docs/skills/"),
    Harness("copilot", "GitHub Copilot CLI", ("copilot", "github-copilot-cli"), ("~/.copilot",), "~/.copilot/skills",
            "https://docs.github.com/en/copilot/concepts/agents/about-agent-skills"),
    Harness("agents", "Shared ~/.agents skills", (), ("~/.agents",), "~/.agents/skills", "https://agentskills.io"),
)}


def active_skills_dirs(h: Harness) -> list[Path]:
    dirs = [h.skills_dir] + [d for trigger, d in h.legacy_skills_dirs if Path(trigger).expanduser().is_dir()]
    return list(dict.fromkeys(Path(d).expanduser() for d in dirs))


def detect_harnesses() -> dict[str, dict]:
    detected = {}
    for h in HARNESSES.values():
        binary = any(paths.user_which(b) for b in h.bins)
        config = any(Path(p).expanduser().exists() for p in h.detect_paths)
        if binary or config:
            dirs = list(map(str, active_skills_dirs(h)))
            detected[h.id] = dict(label=h.label, skills_dir=dirs[0], skills_dirs=dirs, binary=binary, config_dir=config)
    return detected


def unique_backup_path(backup_root: Path, dest: Path) -> Path:
    dest = dest.absolute()
    if dest.is_relative_to(Path.home()) and ".." not in dest.parts:
        relative = dest.relative_to(Path.home())
    else:
        relative = Path(re.sub(r"[^\w.-]+", "_", str(dest)))
    first = backup_root / relative
    candidate = first
    suffix = 2
    while candidate.exists() or candidate.is_symlink():
        candidate = first.with_name(f"{first.name}-{suffix}")
        suffix += 1
    return candidate
