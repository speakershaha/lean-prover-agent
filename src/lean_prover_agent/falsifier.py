"""Conservative counterexample search for a small, typed fragment of Lean."""

from __future__ import annotations

import itertools
import random
import re
from dataclasses import dataclass
from operator import eq, ge, gt, le, lt, ne
from time import perf_counter
from typing import Literal

import sympy
import z3
from pydantic import BaseModel, Field, JsonValue

from .audit import _Token, _tokens
from .script_sandbox import run_sandboxed_script as _run_script

Status = Literal["counterexample_found", "passed_checks", "smt_valid", "untranslatable", "timeout"]
Scalar = int | str
_TYPES = {"Nat": "Nat", "ℕ": "Nat", "Int": "Int", "ℤ": "Int", "Real": "Real", "ℝ": "Real"}
_NAME = re.compile(r"[^\W\d][\w']*\Z")
_INFIX = {"→": 25, "∨": 30, "∧": 35, "=": 50, "≠": 50, "<": 50, "≤": 50,
          ">": 50, "≥": 50, "∣": 50, "+": 65, "-": 65, "*": 70, "%": 70, "^": 80}
_LOGIC = {"→", "∨", "∧"}
_RELATIONS = {"=", "≠", "<", "≤", ">", "≥", "∣"}


class FalsificationReport(BaseModel):
    status: Status
    counterexample: dict[str, JsonValue] | None = None
    method: Literal["z3", "sympy_sampler", "sandbox_script", "skipped"] = "skipped"
    samples_tested: int = 0
    elapsed_s: float = 0
    pruned_lemmas: list[str] = Field(default_factory=list)


@dataclass(frozen=True)
class _Expr:
    op: str
    args: tuple[_Expr, ...] = ()
    value: str = ""


class _Unsupported(ValueError):
    pass


class _Parser:
    def __init__(self, tokens: list[_Token]):
        if len(tokens) > 384:
            raise _Unsupported("Statement exceeds arithmetic fragment size")
        self.tokens = tokens
        self.pos = 0
        self.variables: dict[str, str] = {}
        self.bound_names: set[str] = set()
        self.hypotheses: list[_Expr] = []

    def peek(self) -> str:
        return self.tokens[self.pos].value if self.pos < len(self.tokens) else ""

    def pop(self) -> str:
        token = self.peek()
        if not token:
            raise _Unsupported("Unexpected end of statement")
        self.pos += 1
        return token

    def expect(self, value: str) -> None:
        if self.pop() != value:
            raise _Unsupported(f"Expected {value}")

    def bind(self, names: list[str], sort: str) -> None:
        for name in names:
            if name == "_" or name in self.bound_names or len(self.variables) >= 12:
                raise _Unsupported("Unsupported binder")
            self.bound_names.add(name)
            self.variables[name] = sort

    def binder(self) -> None:
        close = {"(": ")", "{": "}", "⦃": "⦄"}[self.pop()]
        names = [self.pop()]
        while _NAME.fullmatch(self.peek()):
            names.append(self.pop())
        if not all(_NAME.fullmatch(name) for name in names):
            raise _Unsupported("Unsupported binder name")
        self.expect(":")
        if self.peek() in _TYPES:
            self.bind(names, _TYPES[self.pop()])
        else:
            if self.bound_names.intersection(names):
                raise _Unsupported("Shadowed binder")
            hypothesis = self.expression()
            _validate_variables(hypothesis, self.variables)
            self.hypotheses.append(hypothesis)
            self.bound_names.update(names)
        self.expect(close)

    def header(self) -> None:
        kind = self.pop()
        if kind not in {"theorem", "lemma", "have"}:
            raise _Unsupported("Not a Lean declaration")
        if kind != "have" or self.peek() != ":":
            if not _NAME.fullmatch(self.pop()):
                raise _Unsupported("Unsupported declaration name")
            while self.peek() == ".":
                self.pop()
                if not _NAME.fullmatch(self.pop()):
                    raise _Unsupported("Unsupported namespace")
        while self.peek() in {"(", "{", "⦃"}:
            self.binder()
        self.expect(":")

    def proposition(self) -> _Expr:
        while self.peek() == "∀":
            self.pop()
            if self.peek() in {"(", "{", "⦃"}:
                while self.peek() in {"(", "{", "⦃"}:
                    self.binder()
            else:
                names = []
                while _NAME.fullmatch(self.peek()):
                    names.append(self.pop())
                self.expect(":")
                if not names or self.peek() not in _TYPES:
                    raise _Unsupported("Unsupported universal binder")
                self.bind(names, _TYPES[self.pop()])
            self.expect(",")
        target = self.expression()
        if self.peek() and self.peek() != ":=":
            raise _Unsupported("Unsupported proposition suffix")
        return target

    def expression(self, minimum: int = 0) -> _Expr:
        token = self.pop()
        if token == "(":
            left = self.expression()
            if self.peek() == ":":
                self.pop()
                sort = _TYPES.get(self.pop())
                if not sort:
                    raise _Unsupported("Unsupported ascription")
                left = _Expr("typed", (left,), sort)
            self.expect(")")
        elif token in {"-", "¬"}:
            left = _Expr("neg" if token == "-" else "¬", (self.expression(75 if token == "-" else 40),))
        elif token in {"True", "False"}:
            left = _Expr(token)
        elif token == "Nat" and self.peek() == ".":
            self.pop()
            self.expect("Prime")
            left = _Expr("Prime", (self.expression(100),))
        elif re.fullmatch(r"[0-9](?:[0-9_]{0,11})", token):
            left = _Expr("number", value=token.replace("_", ""))
        elif _NAME.fullmatch(token):
            left = _Expr("variable", value=token)
        else:
            raise _Unsupported("Unsupported Lean expression")
        while (precedence := _INFIX.get(self.peek(), -1)) >= minimum:
            op = self.pop()
            right = self.expression(precedence if op in _LOGIC | {"^"} else precedence + 1)
            left = _Expr(op, (left, right))
        return left


def _declaration_tokens(source: str) -> list[_Token]:
    tokens = _tokens(source)
    for index, token in enumerate(tokens):
        if token.value in {"theorem", "lemma", "have"}:
            prefix = source[:token.start]
            # These directives leave the arithmetic notation and instances used here unchanged.
            if not re.fullmatch(
                r"\s*(?:(?:import Mathlib(?:\.[A-Za-z0-9_]+)*|open Finset|open scoped BigOperators)"
                r"[ \t]*\n\s*)*", _strip_comments(prefix),
            ):
                raise _Unsupported("Unsupported declaration context")
            return tokens[index:]
    raise _Unsupported("Missing Lean declaration")


def _strip_comments(source: str) -> str:
    chars = list(source)
    end = 0
    for token in _tokens(source):
        chars[end:token.start] = ("\n" if char == "\n" else " " for char in source[end:token.start])
        end = token.end
    chars[end:] = ("\n" if char == "\n" else " " for char in source[end:])
    return "".join(chars)


def _sort(expr: _Expr, variables: dict[str, str]) -> str | None:
    if expr.op == "typed":
        if _sort(expr.args[0], variables) not in {None, expr.value}:
            raise _Unsupported("Mixed-type ascription")
        return expr.value
    if expr.op == "variable":
        if expr.value not in variables:
            raise _Unsupported(f"Unbound variable: {expr.value}")
        return variables[expr.value]
    if expr.op == "^":
        return _sort(expr.args[0], variables)
    sorts = {_sort(arg, variables) for arg in expr.args} - {None}
    if len(sorts) > 1:
        raise _Unsupported("Mixed arithmetic types")
    return next(iter(sorts), None)


def _validate_variables(expr: _Expr, variables: dict[str, str]) -> None:
    if expr.op == "variable" and expr.value not in variables:
        raise _Unsupported(f"Unbound variable: {expr.value}")
    for child in expr.args:
        _validate_variables(child, variables)


def _arithmetic(expr: _Expr, sort: str, variables: dict, smt: bool):
    op = expr.op
    if op == "number":
        return (z3.RealVal(expr.value) if sort == "Real" else z3.IntVal(expr.value)) if smt else sympy.Integer(expr.value)
    if op == "variable":
        return variables[expr.value]
    if op == "typed" and sort == expr.value:
        return _arithmetic(expr.args[0], sort, variables, smt)
    if op == "neg":
        if sort == "Nat":
            raise _Unsupported("Nat has no standard unary negation")
        return -_arithmetic(expr.args[0], sort, variables, smt)
    if op not in {"+", "-", "*", "%", "^"}:
        raise _Unsupported("Expected arithmetic")
    left, right = expr.args
    a = _arithmetic(left, sort, variables, smt)
    if op == "^":
        if right.op != "number" or int(right.value) > 64:
            raise _Unsupported("Expected a small nonnegative literal exponent")
        exponent = int(right.value)
        if smt:
            # Squaring keeps the AST polynomial and avoids Z3's generic real power.
            result = z3.RealVal(1) if sort == "Real" else z3.IntVal(1)
            while exponent:
                if exponent & 1:
                    result *= a
                exponent >>= 1
                if exponent:
                    a *= a
            return result
        if max(int(abs(part)).bit_length() for part in a.as_numer_denom()) * exponent > 4096:
            raise _Unsupported("Sample power exceeds evaluation budget")
        return a ** exponent
    b = _arithmetic(right, sort, variables, smt)
    if op == "+":
        return a + b
    if op == "-":
        return (z3.If(a < b, 0, a - b) if smt else max(sympy.Integer(0), a - b)) if sort == "Nat" else a - b
    if op == "*":
        return a * b
    if sort == "Real":
        raise _Unsupported("Real modulo is outside the fragment")
    # Lean's Int and Nat mods are Euclidean, including the divisor-zero case.
    if smt:
        return z3.If(b == 0, a, a % b)
    return a % abs(b) if b else a


def _proposition(expr: _Expr, sorts: dict[str, str], variables: dict, smt: bool):
    op = expr.op
    if op in {"True", "False"}:
        return z3.BoolVal(op == "True") if smt else op == "True"
    if op == "¬":
        value = _proposition(expr.args[0], sorts, variables, smt)
        return z3.Not(value) if smt else not value
    if op in _LOGIC:
        a, b = (_proposition(arg, sorts, variables, smt) for arg in expr.args)
        if smt:
            return {"→": z3.Implies, "∧": z3.And, "∨": z3.Or}[op](a, b)
        return (not a or b) if op == "→" else (a and b) if op == "∧" else (a or b)
    if op == "Prime":
        if smt:
            raise _Unsupported("Primality requires exact sampling")
        if _sort(expr.args[0], sorts) not in {None, "Nat"}:
            raise _Unsupported("Expected Nat.Prime argument")
        value = _arithmetic(expr.args[0], "Nat", variables, smt)
        if int(value).bit_length() > 64:
            raise _Unsupported("Sample primality exceeds evaluation budget")
        return sympy.isprime(value)
    if op not in _RELATIONS:
        raise _Unsupported("Expected arithmetic relation")
    sort = _sort(expr, sorts) or "Nat"
    a, b = (_arithmetic(arg, sort, variables, smt) for arg in expr.args)
    if op == "∣":
        if sort == "Real":
            raise _Unsupported("Real divisibility is outside the fragment")
        return z3.If(a == 0, b == 0, b % a == 0) if smt else (b % abs(a) == 0 if a else b == 0)
    return {"=": eq, "≠": ne, "<": lt, "≤": le, ">": gt, "≥": ge}[op](a, b)


def _quantified(target: _Expr, assumptions: list[_Expr]) -> _Expr:
    for assumption in reversed(assumptions):
        target = _Expr("→", (assumption, target))
    return target


def _sample_points(sorts: dict[str, str], seed: int):
    positive = (0, 1, 2, 3, 5, 7, 11, 17, 23, 31, 41, 97, 100, 1024)
    signed = (0, 1, 2, -1, -2, *positive[3:], -41, -1024)
    options = [positive if sort == "Nat" else signed if sort == "Int" else
               (*signed, sympy.Rational(1, 2), sympy.Rational(-1, 2), sympy.Rational(1, 3))
               for sort in sorts.values()]
    yield from itertools.islice(itertools.product(*(values[:5] for values in options)), 128)
    for index, choices in enumerate(options):
        for value in choices:
            yield (0,) * index + (value,) + (0,) * (len(options) - index - 1)
    rng = random.Random(seed)
    for _ in range(64):
        yield tuple(rng.choice(values) for values in options)


def _smt_value(value: z3.ExprRef) -> Scalar:
    if z3.is_int_value(value):
        return value.as_long()
    if z3.is_rational_value(value):
        return str(value.as_fraction())
    return value.sexpr()


def _search(target: _Expr, sorts: dict[str, str], *, started: float, seed: int,
            timeout_ms: int) -> FalsificationReport:
    def report(status: Status, **fields) -> FalsificationReport:
        return FalsificationReport(status=status, elapsed_s=perf_counter() - started, **fields)

    timed_out = False
    try:
        variables = {name: (z3.Real(name) if sort == "Real" else z3.Int(name))
                     for name, sort in sorts.items()}
        solver = z3.Solver()
        solver.set(timeout=timeout_ms)
        solver.add(*(variables[name] >= 0 for name, sort in sorts.items() if sort == "Nat"))
        solver.add(z3.Not(_proposition(target, sorts, variables, True)))
        outcome = solver.check()
        if outcome == z3.unsat:
            return report("smt_valid", method="z3")
        if outcome == z3.sat:
            model = solver.model()
            values = {name: _smt_value(model.eval(var, model_completion=True))
                      for name, var in variables.items()}
            return report("counterexample_found", method="z3", counterexample=values)
        timed_out = "timeout" in solver.reason_unknown()
    except (_Unsupported, z3.Z3Exception):
        pass

    tested = 0
    sample_deadline = perf_counter() + 0.5
    for point in dict.fromkeys(_sample_points(sorts, seed)):
        if perf_counter() > sample_deadline:
            return report("timeout", method="sympy_sampler", samples_tested=tested)
        variables = dict(zip(sorts, map(sympy.sympify, point), strict=True))
        try:
            valid = _proposition(target, sorts, variables, False)
        except _Unsupported:
            continue
        tested += 1
        if not valid:
            values = {name: int(value) if value.is_Integer else str(value) for name, value in variables.items()}
            return report("counterexample_found", method="sympy_sampler", counterexample=values,
                          samples_tested=tested)
    if timed_out:
        return report("timeout", method="z3", samples_tested=tested)
    if tested:
        return report("passed_checks", method="sympy_sampler", samples_tested=tested)
    return report("untranslatable")


def falsify_lean(source: str, *, seed: int = 0, timeout_ms: int = 2000) -> FalsificationReport:
    """Search for a witness. Only a counterexample authorizes rejection."""
    if timeout_ms < 1:
        raise ValueError("SMT timeout must be positive")
    started = perf_counter()
    try:
        tokens = _declaration_tokens(source)
        boundary = next((i for i, token in enumerate(tokens) if token.value == ":="), len(tokens))
        parser = _Parser(tokens[:boundary])
        parser.header()
        target = _quantified(parser.proposition(), parser.hypotheses)
        return _search(target, parser.variables, started=started, seed=seed, timeout_ms=timeout_ms)
    except ValueError:
        return FalsificationReport(status="untranslatable", elapsed_s=perf_counter() - started)


def _intermediates(tokens: list[_Token]):
    for index, token in enumerate(tokens):
        if token.value not in {"have", "lemma"}:
            continue
        depth = 0
        typed = False
        for end in range(index + 1, min(index + 384, len(tokens))):
            value = tokens[end].value
            if value in {"(", "[", "{"}:
                depth += 1
            elif value in {")", "]", "}"}:
                depth -= 1
            elif depth == 0 and value == ":=":
                if typed:
                    yield index, end
                break
            elif depth == 0 and value == ":":
                typed = True
            elif depth == 0 and value in {"have", "lemma", ";", "by"}:
                break
            if depth < 0:
                break


def extract_intermediate_lemmas(lean_code: str) -> list[str]:
    """Extract explicitly typed have/lemma declarations, including multiline statements."""
    try:
        tokens = _tokens(lean_code)
    except ValueError:
        return []
    return [lean_code[tokens[start].start:tokens[end - 1].end]
            for start, end in _intermediates(tokens)]


def _rename(expr: _Expr, names: dict[str, str]) -> _Expr:
    if expr.op == "variable":
        return _Expr("variable", value=names.get(expr.value, expr.value))
    return _Expr(expr.op, tuple(_rename(child, names) for child in expr.args), expr.value)


def _intro_context(outer: _Parser, names: list[str]) -> None:
    """Reconstruct the scope of an initial tactic consisting of explicit introductions."""
    if not names or len(set(names)) != len(names) or any(
        not _NAME.fullmatch(name) or name == "_" or name in outer.bound_names for name in names
    ):
        raise _Unsupported("Unsupported introductions")
    declared = set(outer.variables)
    existing = len(outer.hypotheses)
    target = outer.proposition()
    # Parenthesized forall proof binders can be interleaved with numeric binders.
    # Leave that context to Lean unless introduction order is unambiguous.
    if len(outer.hypotheses) != existing:
        raise _Unsupported("Unsupported quantified proof binder")
    quantified = [name for name in outer.variables if name not in declared]
    n = min(len(names), len(quantified))
    sorts = [outer.variables.pop(name) for name in quantified]
    outer.variables.update(zip(names[:n], sorts[:n], strict=True))
    outer.bound_names.update(names)
    for name in names[n:]:
        if target.op != "→":
            raise _Unsupported("Intro does not match an explicit implication")
        hypothesis, target = target.args
        outer.hypotheses.append(_rename(hypothesis, dict(zip(quantified[:n], names[:n], strict=True))))


def falsify_intermediate_lemmas(source: str, *, seed: int = 0) -> FalsificationReport | None:
    """Check leading declarations where the original binder context still applies."""
    try:
        tokens = _declaration_tokens(source)
        boundary = next(i for i, token in enumerate(tokens) if token.value == ":=")
        outer = _Parser(tokens[:boundary])
        outer.header()
        if len(tokens) <= boundary + 2 or tokens[boundary + 1].value != "by":
            return None
        body = tokens[boundary + 2:]
        if body[0].value in {"intro", "intros"}:
            line_end = source.find("\n", body[0].end)
            if line_end < 0:
                return None
            split = next((index for index, token in enumerate(body) if token.start > line_end), len(body))
            _intro_context(outer, [token.value for token in body[1:split]])
            body = body[split:]
        if not body or body[0].value != "have":
            return None
        first = body[0]
        start_of_line = source.rfind("\n", 0, first.start) + 1
        prefix = source[start_of_line:first.start]
        indent = len(prefix) if not prefix.strip() else None
        next_tactic = 0
        for start, end in itertools.islice(_intermediates(body), 8):
            if start < next_tactic:
                continue
            if start != next_tactic:
                break
            name = body[start + 1].value
            if name in outer.variables or name == "_" or (name in {":", "this"} and "this" in outer.variables):
                break
            started = perf_counter()
            parser = _Parser(body[start:end])
            parser.variables = outer.variables.copy()
            parser.bound_names = outer.bound_names.copy()
            parser.header()
            target = _quantified(parser.proposition(), outer.hypotheses + parser.hypotheses)
            report = _search(target, parser.variables, started=started, seed=seed, timeout_ms=2000)
            if report.status == "counterexample_found":
                report.pruned_lemmas.append(source[body[start].start:body[end - 1].end])
                return report
            if indent is None:
                break
            next_tactic = len(body)
            for index in range(end + 1, len(body)):
                offset = body[index].start
                line = source.rfind("\n", 0, offset) + 1
                if offset - line <= indent and not source[line:offset].strip():
                    next_tactic = index
                    break
    except ValueError:
        pass
    return None


def run_sandboxed_script(script: str, *, timeout_seconds: float = 2) -> FalsificationReport:
    started = perf_counter()
    status, payload = _run_script(script, timeout_seconds)
    return FalsificationReport(status=status, method="sandbox_script", counterexample=payload,
                               elapsed_s=perf_counter() - started)
