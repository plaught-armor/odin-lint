#!/usr/bin/env python3
"""Checks the prover on made-up sums over every input, not on one: prove_sums.py [SEED [COUNT]]

Each procedure has two small parameters with a range in its contract. All pairs are worked out here with exact numbers.
If some pair overflows or divides by zero, the prover must not call the procedure proved. If none does, it is asked for
the exact lowest and highest result, and then for bounds that are one too tight, which it must not prove either.
Needs Z3 to name the solver."""
import os
import random
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
RANGES = {"i8": (-128, 127), "u8": (0, 255), "i16": (-32768, 32767), "u16": (0, 65535), "i32": (-2**31, 2**31 - 1)}


class Wrong(Exception):
    pass


def fit(kind, v):
    low, high = RANGES[kind]
    if not low <= v <= high:
        raise Wrong
    return v


def cut(kind, v):
    low, high = RANGES[kind]
    v &= (high - low)
    return v - (high - low + 1) if v > high else v


def quo(kind, x, y):
    if y == 0:
        raise Wrong
    q = abs(x) // abs(y)
    return fit(kind, q if (x < 0) == (y < 0) else -q)


def rem(x, y):
    if y == 0:
        raise Wrong
    r = abs(x) % abs(y)
    return -r if x < 0 else r


def modmod(x, y):
    if y == 0:
        raise Wrong
    return x % y


def cast(to, source, x):
    return cut(to, x) if source[0] == "u" else fit(to, x)


def clip(x, low, high):
    return min(max(x, low), high)


class Maker:
    def __init__(self, rng, kind):
        self.rng, self.kind = rng, kind

    def number(self, kind):
        low = 0 if kind[0] == "u" else -9
        return self.rng.choice([1, 2, 3, 7, 10, 100, self.rng.randint(low, 20)])

    def make(self, kind, depth):
        """The same sum twice: for Odin, and for Python with exact checks."""
        r = self.rng
        if depth == 0 or r.random() < 0.1:
            return self.leaf(kind)
        pick = r.choice(["+", "+", "-", "-", "*", "/", "%", "%%", "&", "|", "~", "&~", "<<", ">>", "neg", "not", "min", "max",
                         "clamp", "if", "if", "cast", "cast", "guard", "set", "clear", "flip", "has"])
        if pick in ("set", "clear", "flip", "has"):
            return self.one_bit(kind, pick, *self.make(kind, depth - 1))
        x, px = self.make(kind, depth - 1)
        if pick in ("/", "%", "%%", "&", "|", "~", "&~", "*"):
            y = self.number(kind) if pick != "&" else r.choice([1, 7, 15, 96, 127])
            y, py = (f"{y}", f"({y})") if r.random() < 0.8 else self.make(kind, depth - 1)
            if y == "0" and pick in ("/", "%", "%%"):
                y = py = "1"
        elif pick in ("<<", ">>"):
            y = py = str(r.randint(0, 9))
        elif pick not in ("neg", "not", "clamp", "cast"):
            y, py = self.make(kind, depth - 1)
        if pick in "+-*":
            return f"({x} {pick} {y})", f"fit('{kind}', {px} {pick} {py})"
        if pick == "/":
            return f"({x} / {y})", f"quo('{kind}', {px}, {py})"
        if pick in ("%", "%%"):
            return f"({x} {pick} {y})", f"{'rem' if pick == '%' else 'modmod'}({px}, {py})"
        if pick in ("&", "|", "~", "&~"):
            return f"({x} {pick} {y})", f"({px} {dict(zip(['&', '|', '~', '&~'], ['&', '|', '^', '& ~']))[pick]} {py})"
        if pick == "<<":
            return f"({x} << {y})", f"cut('{kind}', {px} << {py})"
        if pick == ">>":
            return f"({x} >> {y})", f"({px} >> {py})"
        if pick == "neg":
            return f"(-{x})", f"fit('{kind}', -{px})"
        if pick == "not":
            return f"(~{x})", f"cut('{kind}', ~{px})"
        if pick in ("min", "max"):
            return f"{pick}({x}, {y})", f"{pick}({px}, {py})"
        if pick == "clamp":
            low = r.randint(0, 50)
            high = r.randint(low, 100)
            return f"clamp({x}, {low}, {high})", f"clip({px}, {low}, {high})"
        if pick == "cast":
            other = r.choice(list(RANGES))
            z, pz = self.make(other, depth - 1)
            return f"{kind}({z})", f"cast('{kind}', '{other}', {pz})"
        z, pz = self.make(kind, depth - 1)
        sign = r.choice(["<", "<=", ">", ">=", "==", "!="])
        if pick == "if":
            c, pc = self.make(kind, depth - 1)
            return f"(({z} {sign} {c}) ? {x} : {y})", f"({px} if {pz} {sign} {pc} else {py})"
        return f"(({z} != 0) ? ({x} / {z}) : {y})", f"(quo('{kind}', {px}, {pz}) if {pz} != 0 else {py})"

    def one_bit(self, kind, pick, x, px):
        n, pn = self.rng.choice([("(u8(a) & 7)", "(cast('u8', 'i8', a) & 7)"), ("(u8(b) % 11)", f"(cast('u8', '{self.kind}', b) % 11)")])
        one, exact = f"({kind}(1) << {n})", f"cut('{kind}', 1 << {pn})"
        if pick == "set":
            return f"({x} | {one})", f"({px} | {exact})"
        if pick == "clear":
            return f"({x} & ~{one})", f"({px} & ~{exact})"
        if pick == "flip":
            return f"({one} ~ {x})", f"({exact} ^ {px})"
        if self.rng.random() < 0.5:
            return f"(({x} >> {n}) & 1)", f"(({px} >> {pn}) & 1)"
        return f"(({x} & {one}) != 0 ? {n if kind == 'u8' else '9'} : 5)", f"(({pn if kind == 'u8' else 9}) if {px} & {exact} else 5)"

    def leaf(self, kind):
        if self.rng.random() < 0.8:
            name, own = self.rng.choice([("a", "i8"), ("b", self.kind)])
            return (name, name) if own == kind else (f"{kind}({name})", f"cast('{kind}', '{own}', {name})")
        n = self.number(kind)
        # The compiler works out sums of constants by itself and refuses the wrong ones, so this one is no constant.
        return f"({n} + no_{kind})", f"({n})"


def make(rng, number):
    kind = rng.choice(["i8", "u8"])
    result = rng.choice(["i8", "u8", "i16", "i32"])
    odin, exact = Maker(rng, kind).make(result, rng.randint(1, 3))
    a = sorted(rng.choice([-128, -100, -20, -3, 0, 1, 5, 30, 100, 127]) for _ in range(2))
    b = sorted(rng.choice([0, 1, 3, 9, 50, 127, RANGES[kind][0], RANGES[kind][1]]) for _ in range(2))
    values = eval(f"lambda a, b: {exact}", globals())
    outcomes, wrong = set(), False
    for x in range(a[0], a[1] + 1):
        for y in range(b[0], b[1] + 1):
            try:
                outcomes.add(values(x, y))
            except Wrong:
                wrong = True
                break
        if wrong:
            break
    return {"number": number, "kind": kind, "result": result, "odin": odin, "a": a, "b": b,
            "bounds": None if wrong else (min(outcomes), max(outcomes))}


def package(sums, tighter):
    out = ["package sums\n\n"]
    for s in sums:
        out.append(f"// requires: {s['a'][0]} <= a && a <= {s['a'][1]}\n// requires: {s['b'][0]} <= b && b <= {s['b'][1]}\n")
        if s["bounds"]:
            low, high = s["bounds"]
            low, high = (low + 1, high) if tighter and s["number"] % 2 else (low, high - 1) if tighter else (low, high)
            out.append(f"// ensures: {low} <= result && result <= {high}\n")
        zeros = "".join(f"\tno_{kind}: {kind}\n" for kind in RANGES if f"no_{kind})" in s["odin"])
        out.append(f"g{s['number']} :: proc(a: i8, b: {s['kind']}) -> {s['result']} {{\n{zeros}\treturn {s['odin']}\n}}\n\n")
    return "".join(out)


def prove(folder, text):
    os.makedirs(folder, exist_ok=True)
    with open(os.path.join(folder, "sums.odin"), "w") as f:
        f.write(text)
    env = dict(os.environ, LINT_ARGS="-prove:all")
    return subprocess.Popen([os.path.join(ROOT, "lint.sh"), folder], env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    rng = random.Random(seed)
    sums = [make(rng, number) for number in range(count)]
    base = os.path.join(ROOT, "build", "sums", str(seed))
    runs = [prove(f"{base}/right", package(sums, False)), prove(f"{base}/wrong", package(sums, True))]
    right, wrong = (run.communicate()[0] for run in runs)
    tally = {"safe and proved": 0, "safe but not proved": 0, "unsafe and reported": 0, "false proofs": 0, "broken": 0}
    for s in sums:
        first = []
        for text in (right, wrong):
            lines = [l for l in text.split("\n") if re.search(rf": g{s['number']}: ", l)]
            if not lines:
                sys.exit(f"no answer about g{s['number']}:\n" + text[-1500:])
            first.append(": proved" in lines[0])
            tally["broken"] += any("SOLVER" in l or "contradict" in l for l in lines)
        # The tighter bounds are false as well as an overflow; only the first is asked where there are no bounds.
        if first[1] or first[0] and not s["bounds"]:
            tally["false proofs"] += 1
            print(f"FALSE PROOF: {base}: g{s['number']} {s['odin']}")
        elif not s["bounds"]:
            tally["unsafe and reported"] += 1
        elif first[0]:
            tally["safe and proved"] += 1
        else:
            tally["safe but not proved"] += 1
            print(f"   not proved: g{s['number']}: a in {s['a']}, b in {s['b']}, {s['bounds']}: {s['odin']}")
    print(f"seed {seed}: " + ", ".join(f"{n} {what}" for what, n in tally.items()))
    sys.exit(1 if tally["false proofs"] or tally["broken"] else 0)


main()
