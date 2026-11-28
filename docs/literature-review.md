# Literature review

What the source papers state, what they prove, and how the Lean development relates to
them. Compiled 2026-11-28. Equation, theorem and algorithm numbers are those of the
version named under "Read".

Two markers are used throughout:

- "Paper:" what the paper itself states.
- "Our reading:" an observation of ours that the paper does not make. It must not be
  cited as a claim of the paper.

## Summary

| Paper | Formal statements | Target distribution | Detailed balance, stationarity, convergence |
|---|---|---|---|
| [MHNG] | Theorem 1; derivation Eqs. (5)–(12), Appendix A.1 | Theorem: `P(w, z, θ, φ ∣ o)`. MH step: `P(w_d ∣ z_d^Sp, z_d^Li, φ^Sp, φ^Li)` | None stated. Only "is a Metropolis–Hastings sampler of" |
| [RMHNG] | Corollary 3.1 (proof deferred to earlier papers), Theorems 1, 2 | `P(w_d ∣ x_d^{1:n}, θ^{1:n})`; `P(w_d, θ^{1:n} ∣ x_d^{1:n})` | "converges to a MCMC sampler of … when T → ∞". No rate, no conditions |
| [CPC] | None ("Hypothesis 1"; five numbered equations) | prose: `p(w ∣ o^A, o^B)` | Prose only, citing [MHNG] |
| [CPC-MS] | None (Eqs. (2.1)–(2.10), (3.1); one decomposition with a "≃" step) | prose | None |
| [DCWM] | None (model, loss, approximations) | none; variational, no sampler | None; results are empirical |

## [MHNG] Emergent communication through Metropolis–Hastings naming game with deep generative models

Taniguchi, Yoshida, Matsui, Le Hoang, Taniguchi, Hagiwara. Advanced Robotics 37(19),
1266–1282, 2023. doi:10.1080/01691864.2023.2260856. arXiv:2205.12392.

Read: arXiv v2 (four authors), in full including Appendix A. The published version was
not accessible to us and may differ in wording and numbering.

Model (Section 2, Figure 2). For each object `d`: a shared sign `w_d`; for each agent
`* ∈ {A, B}` an internal representation `z_d^*` and an observation `o_d^*`; parameters
`φ^*` of `P(z_d^* ∣ w_d, φ^*)` and `θ^*` of `P(o_d^* ∣ z_d^*, θ^*)`. The paper gives the
factorization by a figure, not a formula.

Algorithm 1 (MH-communication). The speaker draws
`w_d^Sp ∼ P(w_d ∣ z_d^Sp, φ^Sp)`; the listener accepts it with probability
`r = min(1, P(z_d^Li ∣ φ^Li, w_d^Sp) / P(z_d^Li ∣ φ^Li, w_d^Li))` and otherwise keeps
`w_d^Li`. Algorithm 2 alternates the two directions and interleaves each listener's
"learning" (`θ`, `φ`) and "perception" (`z`) updates.

Paper: Theorem 1, "The MH naming game is a Metropolis-Hastings sampler of
`P(w, z, θ, φ ∣ o)`." The proof says the updates of `z`, `θ`, `φ` are Gibbs steps and
that for `w_d` the MH acceptance ratio "becomes" `r`, referring to Appendix A.1, which
computes the Hastings ratio for target `P(w_d ∣ z_d^Sp, z_d^Li, φ^Sp, φ^Li)` and
proposal `P(w_d ∣ z_d^Sp, φ^Sp)` and reduces it to
`P(z^Li ∣ φ^Li, w^Sp) / P(z^Li ∣ φ^Li, w^Li)` (Eqs. (7)–(12)).

Our reading:

- The likelihood in the acceptance ratio is that of the listener's internal
  representation `z`, not of its observation `o`.
- The proposal does not depend on the current state (an independence sampler); only for
  such a proposal does the Hastings ratio reduce to the listener's ratio.
- The step from Eq. (11) to Eq. (12) uses conditional independences of the graphical
  model and positivity of the denominators; neither is stated.
- The paper does not state detailed balance, invariance of the target, irreducibility,
  aperiodicity or convergence.
- Algorithm 2 keeps one copy of the signs per agent (`w^A`, `w^B`); the proof treats `w`
  as a single variable. The paper does not show that the two-copy procedure leaves
  `P(w, z, θ, φ ∣ o)` invariant.
- Theorem 1 assumes exact conditionals; the experiments use amortized variational
  inference for `θ` and `z`, which the paper calls "approximate sampling".

Lean correspondence: `LeanSymbolEmergence/NamingGame/MHNG.lean`.

| Paper | Lean | Relation |
|---|---|---|
| Appendix A.1, Eqs. (7)–(12) | `MHNG.mhng_acceptance_eq` | same statement, with the positivity side conditions explicit |
| Theorem 1, the `w` step | `MHNG.mhng_kernel_eq` | the communication step is the MH kernel for `P(w ∣ z^A, z^B, φ^A, φ^B)` |
| not stated | `MHNG.mhng_isReversible`, `mhng_isStationary`, `mhng_tendsto` | strengthening, from standard MH theory, under positivity |
| prose: role alternation | `MHNG.mhng_swap_isStationary`, `mhng_round_isStationary`, `mhng_round_tendsto` | proved for the single-sign chain |
| Theorem 1, the full game | `MHNG.Game.round_isStationary`, `MHNG.Game.tendsto_tvDist_gibbsRound` | proved for a single shared sign, one object, finite spaces, exact local updates; invariance and convergence are strengthenings |
| Algorithm 2, literal two-copy version | `Counterexamples.twoCopy_margSignA_ne_signMarginal` | counterexample: with learning steps, the two-copy chain does not keep the posterior (ledger N9) |

## [RMHNG] Recursive Metropolis–Hastings naming game

Inukai, Taniguchi, Taniguchi, Hagiwara. Frontiers in Artificial Intelligence 6:1229127,
2023. doi:10.3389/frai.2023.1229127. arXiv:2305.19761. Licence CC BY.

Read: arXiv v1 in full (algorithms as text) and the published text. Notation differs
from [MHNG]: the internal representation is `x_d^n`, and `θ`, `φ` exchange roles. `x` is
assumed observed, so there is no representation learning in this paper.

Construction. For `M` agents, a recursive naming game among the first `M - 1` agents
acts as the speaker and agent `M` listens with the two-agent acceptance rule; each level
runs `T` inner iterations, and the call returns the sign of a uniformly chosen
participant.

Paper: Theorem 1, "The RMH communication converges to a MCMC sampler of
`P(w_d ∣ x_d^{1:n}, θ^{1:n})` when `T → ∞`." Theorem 2, the same for the whole game and
`P(w_d, θ^{1:n} ∣ x_d^{1:n})`. Both proofs are a few lines of induction. The paper calls
the procedure at finite `T` an approximation, and proposes two further approximations
(one sample, `T = 1`; limited length, `M < N`). Agreement with the posterior is
evaluated against Gibbs sampling, not against the true posterior.

Our reading: the inductive step treats the inner game as an exact, state-independent
sample from the `n`-agent conditional. At finite `T` it is neither. The interchange of
limits across levels, the random choice of the returned copy, and the per-agent copies
of the signs are not addressed by the proofs.

Lean correspondence: `LeanSymbolEmergence/Distributed/MultiAgent.lean`.

| Paper | Lean | Relation |
|---|---|---|
| Corollary 3.1 | `mhAccept_eq_listenerOf`, `exchangeKernel_eq_mhKernel` | the two-agent statement, proved |
| Theorem 1, inductive step | `groupExchange_isReversible`, `groupExchange_isStationary`, `tendsto_tvDist_groupExchange` with `t = {j}` | proved under the assumption that the speaking group returns an exact sample of its group posterior, independent of the listener's sign. This is the idealization the paper's induction uses; it does not hold at finite `T` |
| Theorems 1 and 2 as stated (`T → ∞`) | none | not formalized (ledger R4, R5) |
| limited-length approximation with `M = 2` (random pairs) | `Counterexamples.pairwise_ne_threeAgent_posterior` | for a single listener hearing random single speakers, the stationary law is a two-agent posterior, not the `N`-agent one. The paper's variant also has per-agent copies and learning; the counterexample isolates the pairwise part |

The same file proves that one speaker with unanimously accepting listeners samples
exactly from the `N`-agent posterior (the product form of the acceptance probability is
the factorized Metropolis–Hastings rule of delayed-acceptance MCMC). This protocol is
not in [RMHNG].

## [CPC] Collective predictive coding hypothesis

Taniguchi. Frontiers in Robotics and AI 11:1353870, 2024. doi:10.3389/frobt.2024.1353870.
Licence CC BY. Read: PMC full text (Sections 3, 4, 5.2, 6 in full).

The paper states a hypothesis ("Human language is formed through CPC") and gives a
generative model `p({o^k}, {z^k}, w) = p(w) ∏_k p(o^k ∣ z^k) p(z^k ∣ w)` (Eq. (3)) and an
inference model `q(w, {z^k} ∣ {o^k}) = q(w ∣ {z^k}) ∏_k q(z^k ∣ o^k)` (Eq. (4)). It
contains no theorem. It describes the naming game in prose as guaranteeing samples from
`p(w ∣ o^A, o^B)` and as maximizing a marginal likelihood; these are stronger than
Theorem 1 of [MHNG] and are not proved in either paper. The paper itself says that a
language game performing decentralized variational inference "has not been invented
yet".

Lean correspondence: Eq. (3) is the model shape used in `NamingGame/MHNG.lean` (one
object, two agents). No theorem to map.

## [CPC-MS] Collective predictive coding as model of science

Taniguchi, Takagi, Otsuka, Hayashi, Hamada. Royal Society Open Science 12(6):241678,
2025. doi:10.1098/rsos.241678. Licence CC BY 4.0. Read: PMC full text (Section 2,
3.2–3.3, 5, 6, Appendix B in full).

A conceptual framework. It restates the naming game (Appendix B, same formulas as
[MHNG]) and writes a free energy as a KL divergence between an inference and a
generative model, decomposed into a "collective" and "individual" terms (Eqs.
(2.3)–(2.7)); one step is marked "≃" and drops terms called constant. There is no
theorem and no simulation.

Lean correspondence: none. The exact part of the decomposition could be formalized later
if a variational treatment is added.

## [DCWM] Decentralized collective world model for emergent communication and coordination

Nomura, Aoki, Taniguchi, Horii. arXiv:2504.03353 (v3), IEEE ICDL 2025. arXiv licence
CC BY 4.0. Read: arXiv v3 in full.

Two agents, each a recurrent state space model with latent state `s_t^*`, observation
`o_t^*`, action `a_t^*`, and a continuous shared message `m_t`. Training minimizes a
"collective free energy" (Eq. (2)): the sum of the agents' individual variational free
energies and a KL term on the message. Decentralization is obtained by a chain of
approximations and definitions: product of experts (Eqs. (3), (4), marked "≈"), each
agent's message prior defined as the other's posterior (Eq. (5)), and the KL term
replaced by an InfoNCE loss (Eqs. (6)–(7)) without derivation. At execution time each
agent keeps whichever message sequence gives it the lower free energy. There is no
Metropolis–Hastings step, no sampler and no convergence statement; all results are
empirical.

Lean correspondence: none. Priority 9 (temporal Bayesian world models) will formalize
exact filtering and exact fusion of conditionally independent observations, which is the
exact counterpart of what this paper approximates.

## Existing Lean formalizations

Checked 2026-11-28.

| Project | Licence | Lean / Mathlib | Relevant content | Use here |
|---|---|---|---|---|
| [Mathlib](https://github.com/leanprover-community/mathlib4) | Apache-2.0 | v4.34.0 (pinned) | `Matrix.rowStochastic`; `Matrix.IsIrreducible`, `Matrix.IsPrimitive`; `Nat.exists_mem_closure_of_ge`; measure-theoretic `Kernel.IsReversible`, `Kernel.Invariant` | dependency. Stochastic matrices, primitivity and the numerical-semigroup lemma are reused. The measure-theoretic kernels are not used: the finite matrix form is what the computations need |
| [or4nge19/MCMC](https://github.com/or4nge19/MCMC) | Apache-2.0 | Lean v4.34.1, Mathlib v4.34.1 | finite Metropolis–Hastings (acceptance, stochasticity, reversibility, stationarity) over `ℝ`; convergence via Perron–Frobenius and a spectral gap; a Gibbs file that still contains `sorry` | not a dependency. It is a large development (Perron–Frobenius, Krein–Rutman), is stated over `ℝ` with the deprecated `stdSimplex`, and pins a different toolchain. What we need (MH detailed balance and a Doeblin convergence proof) is about 400 lines here and holds over any ordered field |
| [StatLean/Stat-Lean](https://github.com/StatLean/Stat-Lean) | Apache-2.0 (LICENSE file) | Lean v4.35.0 | asymptotic statistics, Bayesian asymptotics (Bernstein–von Mises), concentration, testing | not a dependency. Its Bayesian material is asymptotic and measure-theoretic; nothing on finite Bayes updating, MCMC or naming games was found by file name |

The decision not to depend on or4nge19/MCMC should be revisited if spectral-gap or
mixing-time statements are needed.

## Mathematics outside the symbol emergence literature

Factor graphs, Markov random fields, Gibbs sampling, factorized Metropolis–Hastings,
distributed data fusion, forward–backward smoothing and perturbation bounds for Markov
chains are standard. `docs/related-mathematics.md` lists the sources checked and what
each states. Two points matter for how results here are described:

- The unanimous acceptance rule is the factorized Metropolis–Hastings acceptance of
  Banterle et al. (2019) and Cornish et al. (2019); its reversibility and the fact that
  it accepts less often than Metropolis–Hastings are stated there. The published
  `N`-agent naming game (Inukai et al. 2023) is recursive and always has a single
  listener deciding; we found no naming-game paper with unanimous acceptance, after a
  short search that does not establish that none exists.
- Lean formalizations of Gibbs invariance for sweeps, of the forward–backward
  identities and of Markov properties of Gibbs fields exist in
  `facebookresearch/atlas-lean`. This project does not depend on it (its licence text
  carries an additional restriction, and its setting is different), and does not claim
  those results as new formalizations. Convergence of covering sweeps and the
  decentralized updates were not found there.
