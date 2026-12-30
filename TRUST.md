# Trust boundary

## Formal claims
The specification is the shared definitions in Challenge.lean and Model.lean.
Reviewing their correspondence to the intended language is a human obligation.
The Lean 4.36.0 kernel checks proof terms with Mathlib pinned by lake-manifest.json.
The permitted axioms are propext, Classical.choice and Quot.sound.
Reproduction trusts the Lean distribution, host compiler, runtime, OS and hardware.
The comparator and axiom audit enforce the link to the challenge and its allowlist.
Challenge placeholders belong only to the specification. Solution imports no Challenge.
The recorded remote comparator run fell back to unsandboxed execution because bubblewrap was unavailable; use a sandbox-capable host for independent validation of untrusted submissions.

The order is reflexive and transitive. Source UB permits anything. Source poison
permits any normal result. Concrete words must match bit for bit.
Self-XOR folds to zero. Self-AND becomes a move. Tail DCE removes at most one
non-divide write away from the return register and preserves the exact outcome.
Compilation applies peepholes then lowers one instruction at a time. DCE is separate.
Lowering preserves the entire optimized execution. The backward clause equates
two concrete results given both evaluations. There is no trace simulation claim.
Four pairs fail refinement on explicit inputs. Separate witnesses exercise the premises.

## Executable evidence
The C11 and Rust interpreters, clang, sanitizers, rustc, Python, test generator,
wire decoder and replay checks are outside the universal proofs.
The harness checks 16 registers and at most 64 instructions per valid input.
It compares status and all 32 concrete bits, ignoring payloads on poison and UB.
Lean build-time guards replay those same rows through both model evaluators.
These checks sample agreement. No proof connects native binaries to Lean.

## Limits and antecedents
The IR has eight straight-line operations, total natural-indexed environments and
no freshness check. It excludes branches, memory, flags, undef, freeze and floats.
VM UB is an explicit result. No semantics for arbitrary C, Rust or LLVM is claimed.
The mutants are constructed examples. No upstream compiler defect is attributed.
The refinement design draws on [Lopes et al., PLDI 2021](https://pldi21.sigplan.org/details/pldi-2021-papers/5/Alive2-Bounded-Translation-Validation-for-LLVM).
For semantic preservation see [Leroy, 2009](https://xavierleroy.org/publi/compcert-CACM.pdf).
Related Lean SSA work includes [lean-mlir](https://github.com/opencompl/lean-mlir).
