"""Minimal Lean 4 lexing: blank out comments and string literals, keep offsets.

Used for the *textual* layer of the audit. The authoritative checks are done on
the elaborated environment; this layer exists to give precise file:line
feedback and to flag escape hatches that never show up as axioms.
"""

from __future__ import annotations

import re


def strip_comments_and_strings(src: str) -> str:
    """Return src with comment/string contents replaced by spaces (newlines kept)."""
    out = list(src)
    i, n = 0, len(src)

    def blank(a: int, b: int) -> None:
        for k in range(a, b):
            if out[k] != "\n":
                out[k] = " "

    while i < n:
        two = src[i:i + 2]
        if two == "--":
            j = src.find("\n", i)
            j = n if j == -1 else j
            blank(i, j)
            i = j
        elif two == "/-":
            depth, j = 1, i + 2
            while j < n and depth:
                if src[j:j + 2] == "/-":
                    depth, j = depth + 1, j + 2
                elif src[j:j + 2] == "-/":
                    depth, j = depth - 1, j + 2
                else:
                    j += 1
            blank(i, j)
            i = j
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            blank(i + 1, min(j, n))
            i = j + 1
        elif src[i] == "'" and src[i:i + 3] in ("'\"'",):
            blank(i + 1, i + 2)
            i += 3
        elif src[i] == "'" and src[i:i + 4] == "'\\\"'":
            blank(i + 1, i + 3)
            i += 4
        else:
            i += 1
    return "".join(out)


_ID = r"[\w.'!?«»]"

# (rule id, severity, regex, explanation)
RULES = [
    ("sorry", "error", rf"(?<!{_ID})sorry(?!{_ID})", "`sorry` leaves the proof unfinished"),
    ("admit", "error", rf"(?<!{_ID})admit(?!{_ID})", "`admit` is a synonym for sorry"),
    ("sorryAx", "error", rf"(?<!{_ID})sorryAx(?!{_ID})", "direct use of the sorry axiom"),
    ("axiom", "error", rf"(?<!{_ID})axiom(?!{_ID})(?=\s|$)", "custom axiom declaration"),
    ("native_decide", "error", rf"(?<!{_ID})native_decide(?!{_ID})", "native_decide trusts the compiler (axiom Lean.ofReduceBool)"),
    ("skip_kernel", "error", r"debug\.skipKernelTC", "disables kernel type checking"),
    ("unsafe", "error", rf"(?<!{_ID})unsafe\s", "unsafe code can subvert the kernel"),
    ("implemented_by", "error", r"implemented_by|@\[[^\]]*\bextern\b", "replaces compiled behaviour behind the kernel's back"),
    ("metaprogramming", "warning", rf"(?<!{_ID})(elab|elab_rules|run_cmd|run_meta|run_elab|initialize|builtin_initialize)(?!{_ID})",
     "custom elaborator/command code runs arbitrary metaprograms; review manually"),
    ("local_notation", "warning", rf"(?<!{_ID})(local|scoped)\s+(notation|infix|infixl|infixr|prefix|postfix|macro)(?!{_ID})",
     "local notation can change what a statement means on screen"),
]


def scan(src: str) -> list[dict]:
    clean = strip_comments_and_strings(src)
    lines = clean.split("\n")
    raw_lines = src.split("\n")
    findings = []
    for rule, severity, pattern, why in RULES:
        rx = re.compile(pattern)
        for ln, text in enumerate(lines, 1):
            for m in rx.finditer(text):
                findings.append({"rule": rule, "severity": severity, "line": ln, "col": m.start() + 1,
                                 "why": why, "text": raw_lines[ln - 1].strip()[:160]})
    findings.sort(key=lambda f: (f["line"], f["col"]))
    return findings
