#!/usr/bin/env python3
"""prove_fuzz.py [SEED [COUNT]]: compares the prover with the compiler.

Makes random procedures, runs them, and then asks the prover for two proofs of each: that the result is what came out,
and that it is something else. The second must never succeed: that would be a proof of something false. A first that is
refuted means that the prover has misunderstood Odin, so it is listed; one that is only undecided is counted.
Needs build/odin-lint, odin, and z3 (or Z3, its path). Leaves what it made in build/fuzz/SEED.
"""
import os, random, re, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.realpath(__file__)))
INTS = {"int": (64, 1), "i64": (64, 1), "u64": (64, 0), "i32": (32, 1), "u32": (32, 0), "i16": (16, 1), "u16": (16, 0),
        "i8": (8, 1), "u8": (8, 0)}
FLOATS = ["f32", "f64"]
SETS = {"Few": (0, 8), "Many": (-3, 40)} # the first member, and how many there can be

ROUGH = "count_ones|count_zeros|reverse_bits" # the prover knows only a little about these


class Maker:
    def __init__(self, rng, number, others):
        self.rng, self.number, self.others = rng, number, others
        self.count = 0
        self.scopes = [[]]
        self.loops = 0
        self.looping = number % 3 == 0 # what a loop does is lost without invariants, so most have none
        self.zeros = set()
        self.lines = []
        self.depth = 1

    def name(self, hint):
        self.count += 1
        return f"{hint}{self.count}"

    def put(self, text):
        self.lines.append("\t" * self.depth + text)

    def known(self, type, writable=False):
        return [n for s in self.scopes for (n, t, w) in s if t == type and (w or not writable)]

    def any_int(self):
        return self.rng.choice(list(INTS))

    def constant(self, type):
        r = self.rng
        if type in FLOATS:
            return r.choice(["0", "1", "0.5", "-2.25", "3", "1e3", "0.1", "-7"])
        if type == "bool":
            return r.choice(["true", "false"])
        bits, signed = INTS[type]
        top = (1 << (bits - signed)) - 1
        low = -top - 1 if signed else 0
        value = r.choice([0, 1, 2, 3, 5, 7, 10, 100, 127, top, low, r.randint(0, min(top, 1000)), r.randint(low, top)])
        if signed and r.random() < 0.3:
            value = max(low, -value)
        return str(max(low, min(top, value)))

    def typed(self, type):
        """Not a constant for the compiler, which refuses constants that do not fit."""
        self.zeros.add(type)
        return f"({type}({self.constant(type)}) {'||' if type == 'bool' else '+'} no_{type})"

    def member(self, type, deep):
        """Always one that the set can have: any other is an error, and gives whatever the bits happen to be."""
        low, count = SETS[type]
        return f"({self.expr('int', deep)} %% {count}{f' - {-low}' if low else ''})"

    def set_expr(self, type, deep):
        r = self.rng
        names = self.known(type)
        kind = r.random()
        if names and (deep == 0 or kind < 0.3):
            return r.choice(names)
        if deep == 0 or kind < 0.5:
            low, count = SETS[type]
            some = [str(low + n) for n in sorted(r.sample(range(count), r.randrange(4)))]
            return f"{type}{{{', '.join(some)}}}"
        if kind < 0.6:
            return f"{type}{{{self.member(type, deep - 1)}}}"
        if kind < 0.65:
            return f"(~{self.set_expr(type, deep - 1)})"
        return f"({self.set_expr(type, deep - 1)} {r.choice(['+', '-', '&', '~', '|', '&~'])} {self.set_expr(type, deep - 1)})"

    def expr(self, type, deep=2):
        r = self.rng
        if type in SETS:
            return self.set_expr(type, deep)
        if deep == 0 or r.random() < 0.25:
            names = self.known(type)
            for elem in (["[4]" + type, "[]" + type] if type != "bool" else []):
                for n in self.known(elem):
                    names.append(f"{n}[{r.randrange(2)}]")
                    names.append(f"{n}[{self.index()}]")
            names += [f"{n}^" for n in self.known("^" + type)]
            if type == "int":
                names += [f"{n}.{f}" for n in self.known("Pair") + self.known("^Pair") for f in "xy"]
            if names and r.random() < 0.85:
                return r.choice(names)
            return self.typed(type)
        a = self.expr(type, deep - 1)
        if type == "bool":
            kind = r.random()
            if kind < 0.15:
                t = r.choice(list(SETS))
                if r.random() < 0.6:
                    return f"({self.member(t, deep - 1)} {r.choice(['in', 'not_in'])} {self.expr(t, deep - 1)})"
                return f"({self.expr(t, deep - 1)} {r.choice(['<', '<=', '==', '!=', '>', '>='])} {self.expr(t, deep - 1)})"
            if kind < 0.7:
                t = r.choice(list(INTS) + FLOATS)
                return f"({self.expr(t, deep - 1)} {r.choice(['<', '<=', '==', '!=', '>', '>='])} {self.expr(t, deep - 1)})"
            return f"({a} {r.choice(['&&', '||', '==', '!='])} {self.expr('bool', deep - 1)})" if kind < 0.9 else f"!{a}"
        if type in FLOATS:
            kind = r.random()
            if kind < 0.65:
                return f"({a} {r.choice('+-*/')} {self.expr(type, deep - 1)})"
            if kind < 0.8:
                return f"{r.choice(['min', 'max'])}({a}, {self.expr(type, deep - 1)})"
            if kind < 0.9:
                return f"{type}({self.expr(r.choice(['i16', 'u8', 'f32', 'f64']), deep - 1)})"
            return f"(-{a})" if kind < 0.95 else f"abs({a})"
        bits, signed = INTS[type]
        if type == "int" and r.random() < 0.08:
            return f"card({self.expr(r.choice(list(SETS)), deep - 1)})"
        if r.random() < 0.1:
            return self.intrinsic(type, a, deep)
        kind = r.random()
        if kind < 0.35:
            return f"({a} {r.choice(['+', '-', '*'])} {self.expr(type, deep - 1)})"
        if kind < 0.5:
            divisor = r.choice(["2", "3", "7", "8", "100"] + (["-3", "-8"] if signed else []))
            return f"({a} {r.choice(['/', '%', '%%'])} {divisor})"
        if kind < 0.62:
            return f"({a} {r.choice(['&', '|', '~', '&~'])} {r.choice(['1', '3', '7', '15', '16', '0x7f', '0x55'])})"
        if kind < 0.72:
            by = r.choice([str(r.randrange(bits)), f"uint({self.expr('u8', 0)} % 70)"])
            return f"({a} {r.choice(['<<', '>>'])} {by})"
        if kind < 0.82:
            return f"{type}({self.expr(self.any_int(), deep - 1)})"
        if kind < 0.9:
            return f"{r.choice(['min', 'max'])}({a}, {self.expr(type, deep - 1)})"
        if kind < 0.96:
            return f"({self.expr('bool', deep - 1)} ? {a} : {self.expr(type, deep - 1)})"
        return f"(-{a})" if signed else f"(~{a})"

    def intrinsic(self, type, a, deep):
        r = self.rng
        kind = r.random()
        if kind < 0.6:
            what = r.choice(["count_ones", "count_zeros", "count_trailing_zeros", "count_leading_zeros", "byte_swap", "reverse_bits"])
            if what == "byte_swap" and INTS[type][0] == 8:
                what = "count_ones"
            return f"intrinsics.{what}({a})"
        return f"intrinsics.saturating_{r.choice(['add', 'sub'])}({a}, {self.expr(type, deep - 1)})"

    def checked(self):
        """The two results of a sum that says whether it fits."""
        r = self.rng
        type = r.choice(list(INTS))
        name, over = self.name("v"), self.name("v")
        self.put(f"{name}, {over} := intrinsics.overflow_{r.choice(['add', 'sub', 'mul'])}({self.expr(type, 1)}, {self.expr(type, 1)})")
        self.put(f"_, _ = {name}, {over}")
        self.scopes[-1] += [(name, type, True), (over, "bool", True)]

    def lend_part(self):
        """A call that gets a slice of an array, which may be in something bigger."""
        r = self.rng
        arrays = [n for n in self.known("[4]int", True) if n != "table"] + [f"{n}.cells" for n in self.known("Nest", True)]
        if not arrays:
            return
        low = r.randrange(3)
        callee = r.choice(["fill", "shift_often"])
        high = low + 2 if callee == "shift_often" else r.randint(low + 1, 4)
        self.put(f"{callee}({r.choice(arrays)}[{low}:{high}], {self.expr('int', 1)})")

    def index(self):
        return f"{self.rng.choice(self.known('u8'))} % 2"

    def place(self, type):
        r = self.rng
        places = self.known(type, True)
        if type != "bool" and type not in SETS:
            for elem in ("[4]" + type, "[]" + type):
                places += [f"{n}[{self.index()}]" for n in self.known(elem, elem[1] == "4")]
            places += [f"{n}^" for n in self.known("^" + type)]
        if type == "int":
            places += self.parts("int")
        return r.choice(places) if places else None

    def parts(self, type):
        """Pieces of something bigger."""
        pairs = [f"{n}.{part}" for n in self.known("Nest", True) for part in ("inner", "list[0]", "list[1]", "list[2]")]
        pointers = self.known("^Pair")
        if type == "Pair":
            return pairs + [f"{n}^" for n in pointers]
        cells = [f"{n}.cells[{at}]" for n in self.known("Nest", True) for at in range(4)]
        return [f"{n}.{f}" for n in self.known("Pair", True) + pairs + pointers for f in "xy"] + cells

    def lend(self):
        """A call that gets the addresses of two pieces."""
        type, callee = self.rng.choice([("int", "mix"), ("int", "mix_often"), ("Pair", "trade")])
        parts = [part for part in self.parts(type) if not part.startswith("pair")] # not a global one: the prover refuses that
        if len(parts) < 2:
            return
        one, other = self.rng.sample(parts, 2)
        self.put(f"{callee}(&{one}, &{other}, {self.expr('int', 1)})")

    def declare(self):
        r = self.rng
        kind, type = r.random(), r.choice(list(INTS) + ["int", "int", "bool"] + FLOATS)
        name = self.name("v")
        if r.random() < 0.12:
            type = r.choice(list(SETS))
            self.put(f"{name} := {self.expr(type)}")
        elif kind < 0.45:
            self.put(f"{name}: {type} = {self.expr(type)}")
        elif kind < 0.6:
            type = r.choice(["int", "u8", "i16"])
            self.put(f"{name} := [4]{type}{{{', '.join(self.expr(type, 1) for _ in range(4))}}}")
            type = "[4]" + type
        elif kind < 0.7:
            self.put(f"{name} := Pair{{{self.expr('int', 1)}, {self.expr('int', 1)}}}")
            type = "Pair"
            if r.random() < 0.5:
                inner = name
                self.put(f"_ = {inner}")
                name = self.name("v")
                self.put(f"{name} := Nest{{inner = {inner}, list = {{{{1, 2}}, {inner}, {{3, 4}}}}}}")
                type = "Nest"
        elif kind < 0.85:
            type = r.choice(["int", "u8", "i16"])
            arrays = self.known("[4]" + type, True)
            if not arrays:
                return
            low = r.randrange(3)
            self.put(f"{name} := {r.choice(arrays)}[{low}:{r.randint(low + 2, 4)}]")
            type = "[]" + type
        else:
            type = r.choice(["int", "u8", "i16", "Pair"])
            places = self.parts("Pair")
            place = self.place(type) if type != "Pair" else r.choice(places) if places else None
            if place is None or place.endswith("^"):
                return
            self.put(f"{name} := &{place}")
            type = "^" + type
        self.put(f"_ = {name}{'^' if type[0] == '^' else ''}") # so that the address itself is not used
        self.scopes[-1].append((name, type, True))

    def assign(self):
        r = self.rng
        whole = [(n, t) for s in self.scopes for (n, t, w) in s if w and t in ("Pair", "[4]int", "[4]u8", "[4]i16")]
        if whole and r.random() < 0.15:
            name, type = r.choice(whole)
            self.put(f"{name} = {r.choice(self.known(type))}")
            return
        type = r.choice(["int", "int", "u8", "i16", self.any_int(), "f32", "bool", "bool", "Few", "Many"])
        arrays = [(n, elem) for elem in ("int", "u8", "i16") for n in self.known("[4]" + elem, True)]
        if arrays and r.random() < 0.12:
            name, elem = r.choice(arrays)
            picks = "".join(r.choice("xyzw") for _ in range(r.randint(2, 4)))
            value = f"{{{', '.join(self.expr(elem, 1) for _ in picks)}}}"
            same = [n for n, e in arrays if e == elem]
            if r.random() < 0.5:
                value = f"{r.choice(same)}.{''.join(r.choice('xyzw') for _ in picks)}"
            self.put(f"{name}.{picks} {r.choice(['=', '=', '+=', '-='])} {value}")
            return
        place = self.place(type)
        if place is None:
            return
        kind = r.random()
        if type in SETS and kind < 0.6:
            self.put(f"{place} {r.choice(['+=', '-=', '&=', '~='])} {self.expr(type, 1)}")
        elif type == "bool" and kind < 0.4:
            self.put(f"{place} {r.choice(['&&=', '||='])} {self.expr(type, 1)}")
        elif kind < 0.3 and type in INTS:
            self.put(f"{place} {r.choice(['+=', '-=', '*='])} {self.expr(type, 1)}")
        elif kind < 0.45:
            other = self.place(type)
            self.put(f"{place}, {other} = {self.expr(type, 1)}, {self.expr(type, 1)}")
        elif kind < 0.6 and type == "int" and self.others:
            callee = r.choice(self.others)
            parts = [f"&{part}" for part in self.parts("int") if not part.startswith("pair")]
            pointer = r.choice(parts if parts and r.random() < 0.7 else self.known("^int"))
            self.put(f"{place} = {callee}({self.expr('int', 1)}, {self.expr('u8', 1)}, {self.expr('i16', 1)}, {self.expr('f32', 0)}, {pointer})")
        else:
            self.put(f"{place} = {self.expr(type)}")

    def block(self, size, before=None):
        self.depth += 1
        self.scopes.append(before or [])
        for _ in range(size):
            self.statement()
        self.scopes.pop()
        self.depth -= 1

    def statement(self):
        r = self.rng
        kind = r.random()
        if r.random() < 0.2:
            r.choice([self.lend, self.lend, self.lend_part, self.lend_part, self.checked])()
        elif self.depth > 3 or kind < 0.35:
            self.declare() if r.random() < 0.6 else self.assign()
        elif kind < 0.62:
            self.assign()
        elif kind < 0.76:
            self.put(f"if {self.expr('bool')} {{")
            self.block(r.randint(1, 3))
            if r.random() < 0.5:
                self.put("} else {")
                self.block(r.randint(1, 2))
            self.put("}")
        elif kind < 0.82:
            type = r.choice(["int", "u8"])
            self.put(f"switch {self.expr(type, 1)} {{")
            for case in r.sample([["0"], ["1", "2"], ["3 ..= 9"], ["10 ..< 100"]], r.randint(1, 3)):
                self.put(f"case {', '.join(case)}:")
                self.block(r.randint(1, 2))
                if self.number % 4 < 2 and r.random() < 0.2: # the prover does not know it together with `defer`
                    self.put("\tfallthrough")
            self.put("case:")
            self.block(1)
            self.put("}")
        elif kind < 0.92 and self.looping:
            self.loop()
        elif kind < 0.95 and self.loops:
            self.put(f"if {self.expr('bool', 1)} {{")
            self.put("\t" + r.choice(["break", "continue"]))
            self.put("}")
        elif kind < 0.98:
            place = self.place("int")
            if place and not self.loops and self.number % 4 >= 2:
                self.put(f"defer {place} = {self.expr('int', 1)}")
        else:
            self.put(f"if {self.expr('bool', 1)} {{")
            self.put(f"\treturn {self.expr('int', 1)}")
            self.put("}")

    def loop(self):
        r = self.rng
        name = self.name("at")
        self.loops += 1
        over = [(n, t[-t[::-1].index("]"):]) for s in self.scopes for (n, t, w) in s if t[0] == "[" and w]
        over += [(f"{n}.list", "Pair") for n in self.known("Nest", True)]
        if over and r.random() < 0.5:
            array, type = r.choice(over)
            by_address = r.random() < 0.4
            self.put(f"for {'&' if by_address else ''}{name} in {array} {{")
            self.put(f"\t_ = {name}")
            self.block(r.randint(1, 3), [(name, type, by_address)])
        elif r.random() < 0.3:
            type = r.choice(list(SETS))
            self.put(f"{r.choice(['', '#reverse '])}for {name} in ({self.expr(type, 1)}) {{")
            self.put(f"\t_ = {name}")
            self.block(r.randint(1, 3), [(name, "int", False)])
        elif r.random() < 0.6:
            self.put(f"for {name} in {r.randrange(3)} {r.choice(['..<', '..='])} {r.randint(3, 5)} {{")
            self.put(f"\t_ = {name}")
            self.block(r.randint(1, 3), [(name, "int", False)])
        else:
            self.put(f"for {name} := {r.randrange(6)}; {name} > 0; {name} -= {r.randint(1, 2)} {{")
            self.block(r.randint(1, 3), [(name, "int", False)])
        self.put("}")
        self.loops -= 1

    def make(self):
        self.scopes[0] = [("a", "int", False), ("b", "u8", False), ("c", "i16", False), ("d", "f32", False),
                          ("p", "^int", False), ("shared", "int", True), ("table", "[4]int", True), ("pair", "Pair", True),
                          ("few", "Few", True), ("many", "Many", True)]
        if self.number % 2 == 0:
            self.put(f"nest := Nest{{list = {{{{{self.expr('int', 1)}, 2}}, {{3, 4}}, {{5, 6}}}}}}")
            self.put("_ = nest")
            self.scopes[0].append(("nest", "Nest", True))
        for _ in range(self.rng.randint(3, 9)):
            self.statement()
        # The result depends on everything that is left, so a write that the prover forgets shows. Not with `~`, which the prover knows too little about.
        left = self.known("int", True) + self.parts("int") + [f"int({n})" for t in ("u8", "i16") for n in self.known(t, True)]
        self.put(f"return {' + '.join([self.expr('int')] + left)}")
        self.lines[:0] = [f"\tno_{type}: {type}" for type in sorted(self.zeros)]
        self.args = [self.constant(t) for t in ("int", "u8", "i16")] + [self.rng.choice(["0.5", "-3", "0", "10.25"])]
        return self


HEADER = """package fuzz

import "base:intrinsics"
import "core:fmt"

Pair :: struct {
	x, y: int,
}

Nest :: struct {
	inner: Pair,
	list:  [3]Pair,
	cells: [4]int,
}

// wraps: made up
mix :: proc(p, q: ^int, by: int) {
	p^ = q^ - by
	if by > 3 {
		q^ = by
	}
}

// ensures: p^ == by && q^ == old(q^)
mix_often :: proc(p, q: ^int, by: int) {
	for _ in 0 ..< 3 {
		p^ = by
	}
}

trade :: proc(p, q: ^Pair, by: int) {
	p^, q^ = q^, p^
	q.y = by
}

// wraps: made up
fill :: proc(xs: []int, by: int) {
	xs[0] += by
	xs[len(xs) - 1] = by
}

// requires: len(xs) == 2
// ensures: xs[0] == by && xs[1] == old(xs[0])
shift_often :: proc(xs: []int, by: int) {
	xs[1] = xs[0]
	for _ in 0 ..< 3 {
		xs[0] = by
	}
}

Few :: bit_set[0 ..< 8]
Many :: bit_set[-3 ..= 36]

few: Few
many: Many
shared: int
table: [4]int
pair: Pair

"""


def package(makers, results, claim):
    """Each procedure, and one that calls it and says what comes out."""
    out = [HEADER]
    for m in makers:
        head = f"fn{m.number} :: proc(a: int, b: u8, c: i16, d: f32, p: ^int) -> int {{"
        out.append("// wraps: made up\n" + head + "\n" + "\n".join(m.lines) + "\n}\n\n")
        # What every other one gets is only in its contract, where the prover cannot work it out as it reads.
        hidden = m.number % 2 == 1
        call = f"fn{m.number}({'a, b, c, d' if hidden else ', '.join(m.args)}, &own)"
        if claim is not None and m.number in results:
            out.append(f"// ensures: result == {results[m.number] + claim}\n")
        if hidden:
            out.append("// requires: " + " && ".join(f"{n} == {v}" for n, v in zip("abcd", m.args)) + "\n")
        out.append(f"// wraps: made up\ng{m.number} :: proc({'a: int, b: u8, c: i16, d: f32' if hidden else ''}) -> int {{\n\tshared = 11\n\ttable = {{1, 2, 3, 4}}\n\tpair = {{5, 6}}\n\tfew = {{1, 6}}\n\tmany = {{-3, 20}}\n\town := 9\n\treturn {call}\n}}\n\n")
    calls = "\n".join(f'\tfmt.println({m.number}, g{m.number}({", ".join(m.args) if m.number % 2 == 1 else ""}))' for m in makers)
    out.append("main :: proc() {\n" + calls + "\n}\n")
    return "".join(out)


def write(folder, text):
    os.makedirs(folder, exist_ok=True)
    with open(os.path.join(folder, "fuzz.odin"), "w") as f:
        f.write(text)


def prove(folder):
    env = dict(os.environ, LINT_ARGS="-prove:all")
    return subprocess.Popen([os.path.join(ROOT, "lint.sh"), folder], env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)


def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    count = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    rng = random.Random(seed)
    makers, names = [], []
    for number in range(count):
        m = Maker(rng, number, names[-3:]).make()
        makers.append(m)
        if number % 3 != 0:
            names.append(f"fn{number}")
    base = os.path.join(ROOT, "build", "fuzz", str(seed))
    write(base + "/run", package(makers, {}, None))
    ran = subprocess.run(["odin", "run", base + "/run", f"-out:{base}/run.bin"], capture_output=True, text=True)
    if ran.returncode != 0:
        sys.exit("the made-up program does not run:\n" + ran.stderr[:3000] + ran.stdout[-300:])
    results = {int(n): int(v) for n, v in (line.split() for line in ran.stdout.split("\n") if line)}
    if len(results) != count:
        sys.exit("not every procedure gave a result")
    runs = {}
    for claim, name in ((0, "right"), (1, "wrong")):
        write(f"{base}/{name}", package(makers, results, claim))
        runs[name] = prove(f"{base}/{name}")
    said = {name: run.communicate()[0] for name, run in runs.items()}
    tally = {"proved": 0, "broken": 0, "undecided": 0, "lost in a loop": 0, "overlapping": 0, "roughly known": 0, "refuted": 0, "not understood": 0, "false proofs": 0}
    undecided = []
    for name, text in said.items():
        for number in range(count):
            lines = [l for l in text.split("\n") if re.search(rf": g{number}: ", l)]
            if not lines:
                sys.exit(f"no answer about g{number} in {name}:\n" + text[-1500:])
            proved = ": proved" in lines[0]
            if name == "wrong":
                if proved:
                    tally["false proofs"] += 1
                    print(f"FALSE PROOF: {base}/wrong: g{number} is said to give {results[number] + 1}, but gives {results[number]}")
            elif proved:
                tally["proved"] += 1
            elif "not understood" in lines[0]:
                tally["not understood"] += 1
                print("  ", lines[0].split(": ", 2)[-1][:170])
            elif any("can overlap" in l for l in lines):
                tally["overlapping"] += 1
            elif any("SOLVER" in l for l in lines):
                tally["broken"] += 1
                print("  broken:", lines[0].split("/")[-1][:260])
            elif any("decide" in l for l in lines):
                tally["undecided"] += 1
                undecided.append(f"g{number}")
            elif number % 3 == 0:
                tally["lost in a loop"] += 1
            elif any(re.search(ROUGH, "\n".join(m.lines)) for m in makers[max(0, number - 9):number + 1]):
                tally["roughly known"] += 1
            else:
                tally["refuted"] += 1
                print(f"  refuted: {lines[0].split('/')[-1][:220]}")
    print(f"seed {seed}:", ", ".join(f"{v} {k}" for k, v in tally.items()), "(undecided:", *undecided, ")")
    sys.exit(1 if tally["false proofs"] else 0)


main()
