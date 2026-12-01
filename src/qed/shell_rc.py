"""Manage the marked PATH block in a user's shell startup file."""

from __future__ import annotations

import os
import platform
import stat
import tempfile
from pathlib import Path

START_MARKER = b"# >>> qed >>>"
END_MARKER = b"# <<< qed <<<"


def detect_shell_target(shell_env: str | None = None, system: str | None = None,
                        home: Path | None = None, zdotdir: str | None = None) -> tuple[str, Path] | None:
    home = home or Path.home()
    shell = Path(os.environ.get("SHELL", "") if shell_env is None else shell_env).name
    if shell == "zsh":
        directory = os.environ.get("ZDOTDIR") if zdotdir is None else zdotdir
        return shell, (Path(directory).expanduser() if directory else home) / ".zshrc"
    if shell == "bash":
        if (system or platform.system()) == "Darwin":
            for name in (".bash_profile", ".bash_login", ".profile"):
                if (home / name).exists():
                    return shell, home / name
            return shell, home / ".bash_profile"
        return shell, home / ".bashrc"
    if shell == "fish":
        return shell, home / ".config/fish/conf.d/qed.fish"
    return None


def render_block(shell: str, directory: Path, home: Path | None = None, newline: bytes = b"\n") -> bytes:
    home = home or Path.home()
    directory = directory.absolute()
    if shell == "fish":
        # Inside fish single quotes only backslash and single quote need escaping.
        quoted = "'" + str(directory).replace("\\", "\\\\").replace("'", "\\'") + "'"
        command = f"contains -- {quoted} $PATH; or set -gx PATH {quoted} $PATH"
    elif shell in ("bash", "zsh"):
        relative = directory.is_relative_to(home)
        literal = str(directory.relative_to(home) if relative else directory)
        for char in ('\\', '"', '$', '`'):
            literal = literal.replace(char, '\\' + char)
        expr = ("$HOME/" if relative else "") + literal
        command = (
            f'case ":$PATH:" in '
            f'":{expr}:"*) ;; '
            f'*":{expr}:"*) _qed_p=":$PATH:"; _qed_p="${{_qed_p%%":{expr}:"*}}:${{_qed_p#*":{expr}:"}}"; '
            f'_qed_p="${{_qed_p#:}}"; _qed_p="${{_qed_p%:}}"; export PATH="{expr}${{_qed_p:+:$_qed_p}}"; unset _qed_p ;; '
            f'*) export PATH="{expr}${{PATH:+:$PATH}}" ;; '
            f'esac'
        )
    else:
        raise ValueError(f"unsupported shell: {shell}")
    return newline.join([START_MARKER, os.fsencode(command), END_MARKER, b""])


def _profile(path, home):
    home = (home or Path.home()).resolve()
    target = Path(os.path.realpath(path))
    if not path.parent.resolve().is_relative_to(home) or not target.is_relative_to(home) or target == home:
        raise ValueError("target outside HOME")
    try:
        mode = target.stat().st_mode
    except FileNotFoundError:
        return target, b"", 0o644
    if not stat.S_ISREG(mode) or not mode & 0o222 or not os.access(target, os.W_OK):
        raise ValueError("target is not a writable regular file")
    return target, target.read_bytes(), stat.S_IMODE(mode)


def _marker_slice(lines):
    starts = [i for i, line in enumerate(lines) if line.rstrip(b"\r\n") == START_MARKER]
    ends = [i for i, line in enumerate(lines) if line.rstrip(b"\r\n") == END_MARKER]
    if not starts and not ends:
        return slice(len(lines), len(lines))
    if len(starts) == len(ends) == 1 and starts[0] < ends[0]:
        return slice(starts[0], ends[0] + 1)
    raise ValueError("unbalanced or duplicated qed PATH markers; leaving file untouched")


def _write(target, data, mode):
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=target.parent, delete=False) as tmp:
        try:
            tmp.write(data)
            tmp.close()
            os.chmod(tmp.name, mode)
            os.replace(tmp.name, target)
        finally:
            Path(tmp.name).unlink(missing_ok=True)


def upsert_path_block(shell: str, rc_path: Path, directory: Path, *, home: Path | None = None,
                      dry_run: bool = False) -> tuple[str, str]:
    try:
        target, data, mode = _profile(rc_path, home)
        # POSIX shells reject CR inside case/esac syntax even when user comments end in CRLF.
        newline = b"\n"
        block = render_block(shell, directory, home, newline)
        lines = data.splitlines(keepends=True)
        region = _marker_slice(lines)
        if region.start == len(lines) and data and not data.endswith(b"\n"):
            block = newline + block
        lines[region] = [block]
        new_data = b"".join(lines)
        if new_data == data:
            return "ok", str(rc_path)
        if not dry_run:
            _write(target, new_data, mode)
        return "planned" if dry_run else "done", str(rc_path)
    except (OSError, ValueError, RuntimeError) as exc:
        return "skipped", f"{rc_path}: {exc}; use {directory / 'qed'} directly"


def remove_path_block(rc_path: Path, *, home: Path | None = None, dry_run: bool = False) -> tuple[str, str]:
    try:
        target, data, mode = _profile(rc_path, home)
        lines = data.splitlines(keepends=True)
        region = _marker_slice(lines)
        if region.start == len(lines):
            return "ok", str(rc_path)
        if not dry_run:
            del lines[region]
            snippet = rc_path.name == "qed.fish" and rc_path.parent.name == "conf.d"
            if snippet and not lines and not rc_path.is_symlink():
                target.unlink()
            else:
                _write(target, b"".join(lines), mode)
        return "planned" if dry_run else "done", str(rc_path)
    except (OSError, ValueError, RuntimeError) as exc:
        return "skipped", f"{rc_path}: {exc}"
