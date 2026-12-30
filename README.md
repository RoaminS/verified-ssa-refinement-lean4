# SSA refinement and a register machine in Lean 4

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25813941.svg)](https://doi.org/10.5281/zenodo.25813941)

What happens if an optimizer folds `xor r r` to zero when `r` is poison?
The result becomes more defined. The same reasoning forbids introducing
a division that traps on a poisoned divisor, even if its output is dead.

## Reproduce

From the repository root with Python 3.11, clang with ASan and UBSan, and rustc
supporting edition 2021, run the native differential suite in one command.

```sh
python3 -I -B deliverable/differential_check.py
```

Seed 20261230 yields 1,024 random single-assignment programs and 803 directed
cases. Each machine executes the source, peephole and tail-DCE versions plus
eight mutant-pair programs. Expect 5,489 runs and four rejections per machine.
The 1,827 sources return 1,317 concrete words, 302 poison results and 208 UB
results. Peepholes change 467 programs and six outcomes. Tail DCE changes 456
programs and leaves all outcomes intact.
The C mutant emitter supplies actual bytecode for both interpreters.
The driver also checks the Lean replay rows when the Lean project is present.

In a Lean 4.36.0 environment with the pinned dependencies and comparator, run
`lake build && lake comparator --config comparator.json` for the formal check.
Challenge contains specification placeholders. Solution exports five theorems.

## Proof map

- Semantics lifts refinement to every register and successful instruction step.
  A nonzero concrete divisor stays fixed under this relation.
- Proofs establishes the preorder, two peepholes, separate one-instruction tail
  elimination, exact lowering and equality whenever both end results are concrete.
- BugInjection rejects wrapping addition replaced by zero, speculative division,
  poison used as a divisor, and multiplication by zero replaced by a shift by 32.
- NonVacuity gives concrete examples. Replay checks finite test data at build time.

The compiler runs the two peepholes before lowering. The source language allows
register reuse. See [TRUST.md](TRUST.md) for proof boundaries and related work
on [Alive2](https://pldi21.sigplan.org/details/pldi-2021-papers/5/Alive2-Bounded-Translation-Validation-for-LLVM),
[CompCert](https://xavierleroy.org/publi/compcert-CACM.pdf) and
[lean-mlir](https://github.com/opencompl/lean-mlir).

## Toolchain & Comparator Verification

- **Lean toolchain:** `leanprover/lean4:v4.36.0`
- **Pinned Mathlib4 commit:** `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`fc4f59e5` in `lake-manifest.json`)
- **Kernel check:** run `lake build && lake comparator --config comparator.json` from the repository root.
- **Specification surface:** `Challenge.lean` deliberately contains five `sorry` theorem stubs (zero `sorry` in definitions and zero `sorry` in `Solution.lean` or any proof module); permitted axioms are strictly `[propext, Classical.choice, Quot.sound]`.

## Related Formalizations & References

- [Alive2](https://doi.org/10.1145/3453483.3454030) (Lopes et al., PLDI 2021) — `Value | Poison | UB` refinement semantics for LLVM IR.
- [CompCert](https://compcert.org/) (Leroy, CACM 2009) — forward and backward simulation for verified compilation.
- [`opencompl/lean-mlir`](https://github.com/opencompl/lean-mlir) — SSA and MLIR/LLVM dialect formalization in Lean 4.
- [`google-deepmind/code-verification`](https://github.com/google-deepmind/code-verification) & [Verina](https://arxiv.org/abs/2505.23135) — Lean 4 verified code generation benchmarks and BugInjection standards.
