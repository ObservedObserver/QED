"""Helper for `qed falsify` scripts.

    from qed_falsify import forall, report

    forall([("n", "range(1, 50)"), ("k", "range(n + 1)")], "comb(n, k) == comb(n, n - k)")

or, for searches that do not fit the forall shape, do the search yourself and call

    report(checked=N, counterexamples=[{...}, ...])

Use exact arithmetic (int, fractions.Fraction, sympy.Rational) for claims with
equality or tight inequalities; floating point can both hide and invent counterexamples.
"""

from __future__ import annotations

import json
import os
import random
import sys

MARK = "QED_FALSIFY_RESULT "
DOMAIN_ERRORS = (ZeroDivisionError, OverflowError, ValueError)


def _jsonable(v):
    if isinstance(v, dict):
        if any(k is not None and not isinstance(k, (str, int, float)) for k in v):
            return repr(v)
        return {k: _jsonable(item) for k, item in v.items()}
    if isinstance(v, (list, tuple)):
        return [_jsonable(item) for item in v]
    try:
        json.dumps(v)
        return v
    except TypeError:
        return repr(v)


def get_seed() -> int | None:
    """Read the experiment seed, if set."""
    try:
        return int(os.environ["QED_FALSIFY_SEED"])
    except (KeyError, ValueError):
        return None


def seed_rng(default: int | None = None) -> int | None:
    """Seed random and any already-loaded NumPy RNG with the experiment seed."""
    seed = get_seed()
    if seed is None:
        seed = default
    if seed is not None:
        random.seed(seed)
        if "numpy" in sys.modules:
            sys.modules["numpy"].random.seed(seed % (2**32))
    return seed


def arb_strictly_positive(x) -> bool:
    """Return whether an Arb ball certifies strict positivity."""
    if isinstance(x, float):
        raise TypeError("expected a flint.arb ball")
    try:
        from flint import arb
    except ImportError:
        raise TypeError("expected a flint.arb ball") from None
    if not isinstance(x, arb):
        raise TypeError("expected a flint.arb ball")
    return bool(x > 0)


def report(checked, counterexamples=(), skipped=0, exhausted=True, undefined=(), errors=(),
           *, scope=None, seed=None, metadata=None):
    """Emit the structured result line that `qed falsify` parses."""
    print(MARK + json.dumps({"checked": checked, "skipped": skipped, "exhausted": exhausted,
                             "counterexamples": [_jsonable(c) for c in counterexamples],
                             "undefined": [_jsonable(u) for u in undefined],
                             "errors": [_jsonable(e) for e in errors],
                             "scope": _jsonable(scope), "seed": _jsonable(seed),
                             "metadata": _jsonable(metadata)}))


def forall(domains, claim, where=None, max_counterexamples=5, env=None):
    """Test `claim` for every assignment drawn from `domains`.

    domains: list of (variable name, iterable-or-expression); later domains may
             mention earlier variables. claim/where: callables taking the variables
             as keyword arguments, or Python expression strings.
    A false result records a counterexample. Division by zero, overflow, and value
    errors record undefined inputs and the search continues. Any other exception
    evaluating the claim records the input and stops the search.
    """
    env = dict(env or {})
    code = {}

    def ev(expr, scope):
        if callable(expr):
            names = expr.__code__.co_varnames[:expr.__code__.co_argcount]
            return expr(**{k: scope[k] for k in names})
        if expr not in code:
            code[expr] = compile(expr, "<qed-falsify>", "eval")
        return eval(code[expr], env, scope)

    stats = {"checked": 0, "skipped": 0}
    found = []
    undefined = []
    errors = []

    def rec(i, scope):
        if len(found) >= max_counterexamples:
            return
        if i == len(domains):
            if where is not None and not ev(where, scope):
                stats["skipped"] += 1
                return
            stats["checked"] += 1
            try:
                ok = bool(ev(claim, scope))
            except DOMAIN_ERRORS as e:
                if len(undefined) < max_counterexamples:
                    undefined.append({**scope, "_error": f"{type(e).__name__}: {e}"})
            except Exception as e:
                errors.append({"input": dict(scope), "error": f"{type(e).__name__}: {e}"})
            else:
                if not ok:
                    found.append(dict(scope))
            return
        name, dom = domains[i]
        values = ev(dom, scope) if isinstance(dom, str) or callable(dom) else dom
        for v in values:
            scope[name] = v
            rec(i + 1, scope)
            if errors or len(found) >= max_counterexamples:
                break
        scope.pop(name, None)

    rec(0, {})
    report(stats["checked"], found, stats["skipped"], exhausted=(not errors and len(found) < max_counterexamples),
           undefined=undefined, errors=errors)
    return found
