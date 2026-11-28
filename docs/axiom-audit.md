# Axiom audit

## Policy

- No `sorry`, no `admit`, no `axiom` declaration, no `native_decide`, and no
  `implemented_by` / `extern` / `unsafe` anywhere in the project's Lean sources.
- Every theorem named in `docs/theorem-coverage.md` may depend only on Lean's three
  standard axioms:
  - `propext` (propositional extensionality),
  - `Classical.choice` (the axiom of choice; this is how Mathlib builds the real numbers
    and classical case splits),
  - `Quot.sound` (soundness of quotients).
- In particular no theorem may depend on `sorryAx` (an unfinished proof) or on
  `Lean.ofReduceBool` / `Lean.trustCompiler` (which `native_decide` would introduce and
  which would move trust from the kernel to the compiler).

## How it is enforced

1. `LeanSymbolEmergence/Axioms.lean` contains, for every ledger theorem, a
   `#print axioms` command wrapped in `#guard_msgs` with the expected output. The file
   is part of the default build, so `lake build` fails if the axioms of any audited
   theorem change. `#print axioms` reports the transitive dependencies, through every
   lemma the proof uses, including Mathlib's.
2. `scripts/check_ledger.py` (run by `make audit`, `make verify` and CI) checks that
   - the recorded axiom lists contain only the three standard axioms,
   - the set of audited names equals the set of Lean names in the ledger,
   - the sources contain none of the forbidden constructs listed above.
3. `scripts/gen_axioms.py` (`make audit-regen`) regenerates `Axioms.lean` from the
   ledger by asking Lean. It records what Lean reports; it cannot make a non-standard
   axiom pass step 2.

## Result (2026-11-29, Lean 4.34.0, Mathlib v4.34.0)

336 theorems audited. 332 depend on `[propext, Classical.choice, Quot.sound]`, and
4 on `[propext, Quot.sound]` only (`Examples.Networks.relay_respects`, `Datum.naiveLik_bundle_derived`, `mhAcceptEscape_of_ne`, `Minimal.prior_perm`).
No other axiom appears. The current list is `LeanSymbolEmergence/Axioms.lean`;
`make verify` prints the count.

Finite facts over `ℚ` (counterexamples, exact posterior values, stationarity of a given
vector) are proved by `decide +kernel`: the proposition is decided by evaluating its
`Decidable` instance in the Lean kernel. This is ordinary kernel reduction and adds no
axiom, unlike `native_decide`, which is forbidden here. The largest such evaluation sums
over the 256 fields of the space–time model in `Examples/WorldModel.lean`.

## What the audit does not show

- It does not show that a definition means what its name suggests. That is addressed by
  the documentation of each definition, the correspondence table in
  `LeanSymbolEmergence/NamingGame/MHNG.lean`, the non-vacuity examples in
  `LeanSymbolEmergence/Examples/Chain.lean`, and the executable checks over `ℚ` in
  `LeanSymbolEmergence/Examples/Rational.lean`.
- The `#guard` commands in `Examples/Rational.lean` run compiled code. They are a test
  of the definitions and are not counted as proofs; each has a kernel-checked
  counterpart.
