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

MARK = "QED_FALSIFY_RESULT "


def _jsonable(v):
    try:
        json.dumps(v)
        return v
    except TypeError:
        return repr(v)


def report(checked, counterexamples=(), skipped=0, exhausted=True):
    """Emit the structured result line that `qed falsify` parses."""
    cxs = [{k: _jsonable(v) for k, v in c.items()} if isinstance(c, dict) else _jsonable(c) for c in counterexamples]
    print(MARK + json.dumps({"checked": checked, "skipped": skipped, "counterexamples": cxs, "exhausted": exhausted}))


def forall(domains, claim, where=None, max_counterexamples=5, env=None):
    """Test `claim` for every assignment drawn from `domains`.

    domains: list of (variable name, iterable-or-expression); later domains may
             mention earlier variables. claim/where: callables taking the variables
             as keyword arguments, or Python expression strings.
    An exception while evaluating the claim counts as a counterexample (it usually
    means the statement is ill-defined there, e.g. division by zero).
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
                err = None
            except Exception as e:  # noqa: BLE001 - any failure is informative here
                ok, err = False, f"{type(e).__name__}: {e}"
            if not ok:
                cx = dict(scope)
                if err:
                    cx["_error"] = err
                found.append(cx)
            return
        name, dom = domains[i]
        values = ev(dom, scope) if isinstance(dom, str) or callable(dom) else dom
        for v in values:
            scope[name] = v
            rec(i + 1, scope)
            if len(found) >= max_counterexamples:
                break
        scope.pop(name, None)

    rec(0, {})
    report(stats["checked"], found, stats["skipped"], exhausted=len(found) < max_counterexamples)
    return found
