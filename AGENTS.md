# AGENTS.md

Guidance for coding agents and people working on LeanSymbolEmergence.

LeanSymbolEmergence is machine-checked mathematics of symbol emergence as decentralized
Bayesian inference: finite Bayesian updating, Metropolis–Hastings, the
Metropolis–Hastings naming game, models in which a shared sign system emerges, and
factorized spatial and temporal world models updated by local, decentralized steps. It
builds only on Mathlib. Read `README.md`, `docs/mathematical-foundations.md` and
`docs/theorem-coverage.md` first.

## Rules of proof

- No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern` or `unsafe`.
  `make verify` rejects them.
- Do not hide an unproved claim in the hypotheses: no structure field or typeclass that
  assumes what a theorem is supposed to show, and no hypothesis that restates the
  conclusion.
- No vacuous theorems. When a theorem has hypotheses, add an instance where they hold
  to `LeanSymbolEmergence/Examples/`.
- Do not strengthen hypotheses to make a proof easier. If a claim is false, prove a
  counterexample in `LeanSymbolEmergence/Counterexamples/` and correct the statement.
- A computation (`#eval`, `#guard`, a numerical experiment) is not a proof. Keep both,
  and say which is which.
- Detailed balance, stationarity and convergence are three different statements. Keep
  them separate, each with its own hypotheses.
- An exact algorithm and its approximation are different objects. Do not state a
  theorem about one as if it were about the other.

## Rules of attribution

- `docs/related-mathematics.md` records the standard results (factor graphs, Gibbs
  sampling, factorized Metropolis–Hastings, data fusion, forward–backward, perturbation
  bounds) that the newer modules formalize. Formalizing a known result is not a new
  result; say which it is.
- `docs/literature-review.md` records what each paper states and proves. Do not present
  a theorem as proved in a paper when the paper does not prove it. Statements that go
  beyond a paper are marked as strengthenings.
- Record the correspondence between a paper's formulas and the Lean definitions in the
  module docstring.

## Design

- Algebra over an ordered field `K` (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`);
  use `ℝ` only where a limit is taken. This keeps every definition executable over `ℚ`.
- A distribution is a function `p : α → K` with `IsPMF p`. A kernel is a Mathlib matrix
  in `Matrix.rowStochastic K α`. Do not introduce a new distribution type.
- Reuse Mathlib. Add an external dependency only when it removes more than it costs;
  see the table of existing formalizations in `docs/literature-review.md`.
- Keep the library generic. Geospatial or other applications go in their own modules.
- Do not create empty modules for future work.

## Workflow

1. Pick one claim. Add or update its row in `docs/theorem-coverage.md`; if the ledger
   changes shape, say why in its change log.
2. State and prove it. Build with `make build`.
3. If the ledger names changed, run `make audit-regen`.
4. Run `make verify`.
5. Commit one mathematical unit at a time, in English, and push. Check CI.

Commit only after `make verify` has exited with status 0. When its output is piped
through a filter, the exit status of the pipe is that of the filter; use
`set -o pipefail` or look at the status of `make` itself. A commit was once pushed with
a failing audit for this reason.

Proving finite facts over `ℚ`: use `decide +kernel`. A statement with two nested
universal quantifiers over a function type may fail to find its `Decidable` instance;
quantify over a pair instead. `Pi.single` does not reduce well in the kernel; define a
point mass by an `if`.

The root `LeanSymbolEmergence.lean` imports every library module and must not import
`Examples` or `Axioms`.

## Versions

Lean `v4.35.0` and Mathlib `v4.35.0`, the same pins as
[LeanGeodesy](https://github.com/yuiseki/LeanGeodesy),
[LeanGeospatial](https://github.com/yuiseki/LeanGeospatial) and
[LeanComputationalGeometry](https://github.com/yuiseki/LeanComputationalGeometry), so
that the libraries can be imported together later. No dependency on them exists today.
