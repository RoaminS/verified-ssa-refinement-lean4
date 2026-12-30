#!/usr/bin/env python3
"""Compare two native RegVMs with an independent Python model on bounded programs."""
from collections import Counter
import json
import random
import subprocess
import tempfile
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

HERE = Path(__file__).resolve().parent
SRC = (HERE if (HERE / "src").is_dir() else HERE.parent) / "src"
MASK = 2**32 - 1
P, UB = "poison", "ub"
EDGE = [P, 0, 1, 2, 31, 32, 33, 2**31 - 1, 2**31, MASK]
SEED = 20261230
CONST, ADD, XOR, AND, SHL, UDIV, MOV, MUL = range(8)


def refines(x, y):
    return x == UB or (x == P and y != UB) or x == y


def body(code, env):
    r = list(env)
    for op, d, a, b, imm in code:
        x, y = r[a], r[b]
        if op == CONST:
            z = imm
        elif op == MOV:
            z = x
        elif op == UDIV and y in (0, P):
            return None
        elif P in (x, y):
            z = P
        elif op == SHL:
            z = P if y >= 32 else (x << y) & MASK
        elif op == UDIV:
            z = x // y
        else:
            z = {ADD: x + y, MUL: x * y, XOR: x ^ y, AND: x & y}[op] & MASK
        r[d] = z
    return r


def run(code, env, ret):
    r = body(code, env)
    return UB if r is None else r[ret]


def peephole(code):
    out = []
    for ins in code:
        op, d, a, b, _ = ins
        if a == b and op == XOR:
            ins = CONST, d, 0, 0, 0
        if a == b and op == AND:
            ins = MOV, d, a, 0, 0
        out.append(ins)
    return out


def dce(code, ret):
    if code and code[-1][0] != UDIV and code[-1][1] != ret:
        return code[:-1]
    return code


def programs(seed=SEED, n=1024):
    rng = random.Random(seed)
    for _ in range(n):
        env = [rng.choice(EDGE + [rng.getrandbits(32)]) for _ in range(16)]
        code = []
        for d in range(4, rng.randrange(5, 17)):
            op, a = rng.randrange(8), rng.randrange(d)
            b = a if rng.randrange(4) == 0 else rng.randrange(d)
            code.append((op, d, a, b, rng.getrandbits(32)))
        yield code, env, rng.choice([d, rng.randrange(d)])


def vectors():
    yield [], [P] * 16, 15
    for op, x, y in product(range(8), EDGE, EDGE):
        yield [(op, 0, 0, 1, MASK)], [x, y] + [0] * 14, 0
    for op in (XOR, AND):
        yield [(op, 1, 0, 0, 0)], [P] * 16, 1
    yield from programs()


def encode(code, env, ret):
    fields = [len(code), ret]
    for v in env:
        fields.extend((1, 0) if v == P else (0, v))
    for ins in code:
        fields.extend(ins)
    return " ".join(map(str, fields)) + "\n"


def invoke(*args, data=""):
    p = subprocess.run(args, input=data, capture_output=True, text=True, timeout=90)
    if p.returncode or p.stderr:
        raise RuntimeError((args, p.returncode, p.stderr))
    return p.stdout


def check(tmp):
    cc = ["clang", "-std=c11", "-Wall", "-Wextra", "-Werror",
          "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
          "-fno-omit-frame-pointer"]
    invoke(*cc, SRC / "c11/batch.c", "-o", tmp / "vm")
    invoke(*cc, SRC / "mutants/pairs.c", "-o", tmp / "pairs")
    invoke("rustc", "--edition=2021", "-Dwarnings", "-O",
           SRC / "rust/regvm.rs", "-o", tmp / "rust")
    assert invoke(tmp / "rust").strip() == "VC04_RUST_REGVM_PASS"
    coverage = Counter()
    cases = []
    for code, env, ret in vectors():
        src = run(code, env, ret)
        opt = peephole(code)
        dead = dce(code, ret)
        tgt = run(opt, env, ret)
        assert refines(src, tgt), (code, env, ret)
        assert src == run(dead, env, ret), (code, env, ret)
        coverage[src if src in (P, UB) else "val"] += 1
        coverage["rewritten"] += opt != code
        coverage["removed"] += dead != code
        coverage["strict"] += tgt != src
        cases.extend((c, env, ret) for c in (code, opt, dead))
    assert len(cases) == 3 * (1024 + 801 + 2)
    assert coverage == {"val": 1317, P: 302, UB: 208, "rewritten": 467,
                        "removed": 456, "strict": 6}, coverage
    size = len(cases) // 3
    pairs = json.loads((SRC / "mutants/mutants.json").read_text())["mutants"]
    lines = invoke(tmp / "pairs").splitlines()
    assert len(lines) == 8 and len(pairs) == 4
    for i, line in enumerate(lines):
        ret, *words = map(int, line.split())
        assert len(words) in (5, 10, 15)
        code = [tuple(words[j:j+5]) for j in range(0, len(words), 5)]
        cases.append((code, [pairs[i // 2]["r0"]] + [0] * 15, ret))
    expected = [run(*case) for case in cases]
    data = "".join(encode(*case) for case in cases)
    # If packaged with the Lean project, check that its replay input is identical.
    replay = next((p for p in [SRC.parent / "VerifiedSSARefinement/Replay.lean", SRC.parent / "lean_project/VerifiedSSARefinement/Replay.lean"] if p.exists()), SRC.parent / "VerifiedSSARefinement/Replay.lean")
    if replay.exists():
        tags = {P: 2**32, UB: 2**32 + 1}
        rows = [f"{tags.get(v, v)} {line}"
                for v, line in zip(expected, data.splitlines(), strict=True)]
        checks = ['#guard batch "' + ";".join(rows[i:i+32]) + '"'
                  for i in range(0, len(rows), 32)]
        assert checks == [s for s in replay.read_text().splitlines() if s.startswith("#guard")]
    for cmd in [(tmp / "vm",), (tmp / "rust", "--batch")]:
        outputs = invoke(*cmd, data=data).splitlines()
        assert len(outputs) == len(expected)
        actual = []
        for i, line in enumerate(outputs):
            tag, v = map(int, line.split())
            assert tag in (0, 1, 2) and (tag == 0 or v == 0)
            result = (v, P, UB)[tag]
            assert result == expected[i], (cmd, i, cases[i], result, expected[i])
            actual.append(result)
        caught = set()
        for i, m in enumerate(pairs):
            src, bad = actual[3*size + 2*i:3*size + 2*i + 2]
            assert (src, bad) == (m["source"], m["target"]), m
            assert not refines(src, bad), m
            caught.add(m["id"])
        assert len(caught) == 4
        print(f"{cmd[0].name} PASS seed={SEED} programs={size} runs={len(actual)} mutants=4/4")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
