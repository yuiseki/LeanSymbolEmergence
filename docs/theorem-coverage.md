# Theorem coverage ledger

This ledger lists every mathematical claim the project sets out to formalize, and where
it stands. It is checked by `make verify`: every Lean name written here as
`SymbolEmergence.…` must exist, must be in the axiom audit
(`LeanSymbolEmergence/Axioms.lean`), and the audit must contain no other names.

Status values: `Not Started`, `Partial`, `Complete`, `Counterexample`, `Blocked`.

- `Complete` means the stated claim is proved in Lean, under exactly the assumptions in
  the "Assumptions" column, with no `sorry`.
- `Counterexample` means the claim is false in general and a counterexample is proved.
- A definition alone never makes an item `Complete`.

Conventions used in the table:

- `K` is any linearly ordered field (`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`),
  so a statement over `K` holds over `ℝ` and over `ℚ`. Limits are over `ℝ`.
- All state spaces are finite types.
- Axioms: "std" means the theorem depends on no axioms beyond Lean's standard
  `propext`, `Classical.choice`, `Quot.sound`. The exact list per theorem is in
  `LeanSymbolEmergence/Axioms.lean`; see `docs/axiom-audit.md`.
- References: [MHNG] = Taniguchi et al. 2023 (arXiv:2205.12392v2); [RMHNG] = Inukai et al.
  2023; [CPC] = Taniguchi 2024; [CPC-MS] = Taniguchi et al. 2025; [DCWM] = Nomura et al.
  2025; "standard" = textbook material (e.g. Levin–Peres–Wilmer, *Markov Chains and
  Mixing Times*; Hastings 1970). See `docs/literature-review.md`.

## Priority 0: mathematical foundations

| ID | Claim | Reference | Assumptions | Lean theorem | Depends on | Axioms | Scope and known limits | Status |
|---|---|---|---|---|---|---|---|---|
| F1 | Normalizing non-negative weights gives a probability distribution | standard | weights ≥ 0, total mass > 0 | `SymbolEmergence.isPMF_normalize` | | std | finite types, any `K` | Complete |
| F2 | The normalizing constant is positive iff some weight is positive; the evidence is positive iff some latent value has positive prior and likelihood | standard | weights ≥ 0 | `SymbolEmergence.mass_pos_iff`, `SymbolEmergence.evidence_pos_iff` | | std | | Complete |
| F3 | The Bayesian posterior is a probability distribution | standard | prior ≥ 0, likelihood ≥ 0, evidence > 0 | `SymbolEmergence.isPMF_posterior` | F1 | std | likelihood is any non-negative function of the latent variable | Complete |
| F4 | For two observations conditionally independent given the latent variable, the posterior is the Bayes posterior for the product likelihood `p(x∣w) p(y∣w)`; the generative model `w, x∣w, y∣w` is conditionally independent | standard | joint ≥ 0; for the generative model: conditionals sum to one | `SymbolEmergence.CondIndep.posterior_eq`, `SymbolEmergence.condIndep_generativeJoint`, `SymbolEmergence.isPMF_generativeJoint` | | std | two observations; `n` observations are covered only in product-likelihood form (F5) | Complete |
| F5 | Sequential Bayesian updating equals batch updating on the product likelihood | standard | two updates: first evidence ≠ 0. `n` updates: prior a distribution, likelihoods ≥ 0, total evidence > 0 | `SymbolEmergence.posterior_posterior`, `SymbolEmergence.updateAll_eq_posterior_prod`, `SymbolEmergence.CondIndep.posterior_eq_sequential` | F3 | std | likelihoods must multiply, i.e. observations conditionally independent given the latent variable | Complete |
| F6 | The result of sequential updating does not depend on the order of the observations | standard | as F5 | `SymbolEmergence.posterior_comm`, `SymbolEmergence.updateAll_perm` | F5 | std | | Complete |

## Priority 1: Metropolis–Hastings

| ID | Claim | Reference | Assumptions | Lean theorem | Depends on | Axioms | Scope and known limits | Status |
|---|---|---|---|---|---|---|---|---|
| M1 | The MH acceptance probability lies in `[0, 1]` | Hastings 1970 | target ≥ 0, proposal ≥ 0 (for the lower bound) | `SymbolEmergence.mhAccept_nonneg`, `SymbolEmergence.mhAccept_le_one` | | std | division by zero is zero; see the module docstring | Complete |
| M2 | The MH kernel, with self-transition on rejection, is a stochastic kernel | Hastings 1970 | target ≥ 0, proposal stochastic | `SymbolEmergence.mhKernel_mem_rowStochastic` | M1 | std | | Complete |
| M3 | The MH kernel satisfies detailed balance for the target | Hastings 1970 | target ≥ 0, proposal ≥ 0; no positivity, no normalization | `SymbolEmergence.mhKernel_isReversible` | | std | | Complete |
| M4 | Detailed balance implies stationarity; the target is stationary for MH | standard | kernel stochastic | `SymbolEmergence.IsReversible.isStationary`, `SymbolEmergence.mhKernel_isStationary` | M2, M3 | std | | Complete |
| M5 | A finite chain converges in total variation to its stationary distribution from any initial distribution | standard (Doeblin) | (a) minorization `m y ≤ P x y` with `∑ m > 0`; or (b) all entries positive; or (c) primitive; or (d) irreducible and aperiodic at one state. For MH: target > 0, proposal > 0 | `SymbolEmergence.tvDist_vecMul_le`, `SymbolEmergence.tvDist_vecMul_pow_le`, `SymbolEmergence.tendsto_tvDist_vecMul_pow`, `SymbolEmergence.tendsto_tvDist_of_pos`, `SymbolEmergence.tendsto_tvDist_of_isPrimitive`, `SymbolEmergence.isPrimitive_of_irreducible_of_aperiodicAt`, `SymbolEmergence.tendsto_tvDist_of_irreducible_of_aperiodicAt`, `SymbolEmergence.tendsto_tvDist_mhKernel` | M4 | std | the geometric bound `(1-δ)^n` holds over any `K`; no optimal rate, no spectral gap. For MH only the positive case is instantiated | Complete |
| M6 | The stationary distribution is unique under a minorization | standard | `∑ m > 0` | `SymbolEmergence.IsStationary.unique_of_minorization` | M5 | std | | Complete |
| M7 | Composition and mixture of kernels preserve stationarity; mixture preserves detailed balance | standard | none | `SymbolEmergence.IsStationary.mul`, `SymbolEmergence.IsStationary.convexCombo`, `SymbolEmergence.IsReversible.convexCombo` | | std | | Complete |
| M8 | Composition of reversible kernels is reversible | (false) | | `SymbolEmergence.Counterexamples.swap01_mul_swap12_not_isReversible` | | std | counterexample on three states over `ℚ` | Counterexample |
| M9 | Metropolis–Hastings and the two-agent exchange are the same construction, "propose with `Q`, accept with `a`"; such a kernel is stochastic when `Q` is and `0 ≤ a ≤ 1`, and reversible when the accepted flows are symmetric | standard | as stated | `SymbolEmergence.mhKernel_eq_proposeAccept`, `SymbolEmergence.exchangeKernel_eq_proposeAccept`, `SymbolEmergence.proposeAccept_mem_rowStochastic`, `SymbolEmergence.proposeAccept_isReversible_of_flow` | | std | consolidation of M2, M3, D2 | Complete |
| M10 | Factorized Metropolis–Hastings: with a proposal reversible for `u` (symmetric: `u = 1`), accepting with `∏ j, min 1 (g j y / g j x)` is reversible for `u · ∏ j, g j` | standard: Banterle et al. 2019 (Lemma 2), Cornish et al. 2019 (Prop. B.2); Michel–Kapfer–Krauth 2014 for symmetric proposals | weights `g j ≥ 0` | `SymbolEmergence.factorizedMH_isReversible`, `SymbolEmergence.factorizedMH_mem_rowStochastic` | M9 | std | generalizes R1 from state-independent to state-dependent proposals | Complete |
| M11 | The factorized acceptance probability is at most the acceptance probability computed from the product of the weights; the two kernels share the reversible weight but are different kernels | standard (Banterle et al. 2019, Remark 2; Cornish et al. 2019, Prop. 2.1) | weights ≥ 0 | `SymbolEmergence.factorizedAccept_le`, `SymbolEmergence.factorizedAccept_ne_central` | M10 | std | the consequence for asymptotic variance (Peskun ordering) is not formalized | Complete |

## Priority 2: decentralized Bayesian inference, two agents

| ID | Claim | Reference | Assumptions | Lean theorem | Depends on | Axioms | Scope and known limits | Status |
|---|---|---|---|---|---|---|---|---|
| D1 | The MH acceptance probability for the centralized target `∝ prior·likA·likB` with proposal `∝ prior·likA` equals the listener's `min(1, likB w'/likB w)` | [MHNG] App. A.1 | speaker evidence ≠ 0; `prior·likA ≠ 0` at the current and the proposed sign | `SymbolEmergence.mhAccept_eq_listenerOf` | | std | no assumption on `likB` | Complete |
| D2 | The decentralized protocol and centralized MH have the same transition kernel | [MHNG] Theorem 1 (as "is an MH sampler") | `prior·likA ≠ 0` everywhere, speaker evidence ≠ 0 | `SymbolEmergence.exchangeKernel_eq_mhKernel` | D1 | std | | Complete |
| D3 | The centralized posterior is reversible and stationary for the protocol | not stated in [MHNG]; standard MH | prior, likA, likB > 0 | `SymbolEmergence.exchangeKernel_isReversible`, `SymbolEmergence.exchangeKernel_isStationary` | D2, M3, M4 | std | positivity is stronger than needed for stationarity alone | Complete |
| D4 | The protocol converges to the centralized posterior from any initial distribution | not stated in [MHNG] | prior, likA, likB > 0 | `SymbolEmergence.tendsto_tvDist_exchangeKernel` | D3, M5 | std | zero likelihoods are not covered | Complete |
| D5 | Exchanging speaker and listener preserves the same target | [MHNG] (prose) | prior, likA, likB > 0 | `SymbolEmergence.exchangeKernel_swap_isStationary` | D3 | std | | Complete |
| D6 | The composition and every mixture of the two directions keep the target stationary, and converge | [MHNG] (prose: turn-taking) | prior, likA, likB > 0; mixture weight in `[0,1]` for convergence | `SymbolEmergence.alternating_isStationary`, `SymbolEmergence.mixture_isStationary`, `SymbolEmergence.tendsto_tvDist_alternating`, `SymbolEmergence.tendsto_tvDist_mixture` | D5, M7, M5 | std | the composition is not claimed reversible (M8) | Complete |
| D7 | Speaker and listener use only local information and the communicated sign | [MHNG] (prose) | none | `SymbolEmergence.speakerOf_congr`, `SymbolEmergence.listenerOf_congr` | | std | the guarantee is the type of `speakerOf`, `listenerOf`, `exchangeKernel`; the two lemmas restate it. The shared prior is common knowledge | Complete |

## Priority 3: Metropolis–Hastings naming game

| ID | Claim | Reference | Assumptions | Lean theorem | Depends on | Axioms | Scope and known limits | Status |
|---|---|---|---|---|---|---|---|---|
| N1 | Acceptance equivalence for MH-communication | [MHNG] App. A.1, Eqs. (7)–(12); [RMHNG] Cor. 3.1 | as D1 | `SymbolEmergence.MHNG.mhng_acceptance_eq` | D1 | std | one object `d`; `z`, `φ` fixed | Complete |
| N2 | MH-communication is the centralized MH kernel | [MHNG] Theorem 1 (the `w` step) | as D2 | `SymbolEmergence.MHNG.mhng_kernel_eq` | D2 | std | as N1 | Complete |
| N3 | Detailed balance | not stated in [MHNG] | prior, local likelihoods > 0 | `SymbolEmergence.MHNG.mhng_isReversible` | D3 | std | as N1 | Complete |
| N4 | `P(w ∣ z^A, z^B, φ^A, φ^B)` is stationary | not stated in [MHNG] | as N3 | `SymbolEmergence.MHNG.mhng_isStationary`, `SymbolEmergence.MHNG.mhng_round_isStationary` | D3, D6 | std | as N1 | Complete |
| N5 | Convergence to the joint posterior of the sign | not stated in [MHNG] | as N3 | `SymbolEmergence.MHNG.mhng_tendsto`, `SymbolEmergence.MHNG.mhng_round_tendsto` | D4, D6 | std | as N1 | Complete |
| N6 | Role exchange preserves the posterior | [MHNG] (prose) | as N3 | `SymbolEmergence.MHNG.mhng_swap_isStationary` | D5 | std | as N1 | Complete |
| N7 | Given the internal representations, the observations do not change the posterior of the sign | implicit in [MHNG] App. A.1 | `P(o∣z) ≠ 0` at the realized values | `SymbolEmergence.MHNG.signPosteriorGivenObs_eq` | | std | | Complete |
| N8 | The whole game, with learning (`θ`, `φ`) and perception (`z`) steps, leaves `P(w, z, θ, φ ∣ o)` invariant and converges to it | [MHNG] Theorem 1 ("is an MH sampler"; invariance and convergence are not stated there) | a single shared sign; local updates exactly invariant for the agent's own conditional; prior and private factors > 0; convergence: exact resampling | `SymbolEmergence.MHNG.Game.talkAB_isStationary`, `SymbolEmergence.MHNG.Game.updateA_isStationary`, `SymbolEmergence.MHNG.Game.round_isStationary`, `SymbolEmergence.MHNG.Game.gibbsRound_pos`, `SymbolEmergence.MHNG.Game.tendsto_tvDist_gibbsRound` | G1, G2, D3 | std | one object; finite private state spaces; the private state is an abstract type, so separate Gibbs steps for `z`, `θ`, `φ` enter through the hypothesis of `updateA_isStationary`. Approximate learning is not covered | Complete |
| N9 | The literal Algorithm 2 of [MHNG], in which each agent keeps its own copy `w^A`, `w^B` of the signs, samples from the joint posterior | not proved in [MHNG] (our reading of Algorithm 2) | (false in general) | `SymbolEmergence.Counterexamples.twoCopy_margSignA_ne_signMarginal`, `SymbolEmergence.Counterexamples.twoCopyStat_unique`, `SymbolEmergence.Counterexamples.twoCopyStat_margSignB`, `SymbolEmergence.Counterexamples.twoCopyStat_margSignA`, `SymbolEmergence.Counterexamples.twoCopyProduct_marginals`, `SymbolEmergence.Counterexamples.twoCopyProduct_talk_isStationary`, `SymbolEmergence.Counterexamples.twoCopyProduct_learnB2_not_isStationary`, `SymbolEmergence.Counterexamples.twoCopyStat_disagree`, `SymbolEmergence.MHNG.Game.talkAB2_isStationary_of_factor`, `SymbolEmergence.MHNG.Game.talkBA2_isStationary_of_factor` | M6 | std | one game over `ℚ`: `B`'s sign `2/3` (correct), `A`'s sign `350/503`. Cause, step by step: the talking steps keep the law `p(b) p(w^A∣b) p(w^B∣b)`, whose two sign marginals are both correct; the learning step, which refreshes a private state from one copy only, does not; and under the stationary law the copies differ with probability `512/1509`. This is about a reading of the algorithm, not about [MHNG] Theorem 1, whose proof has one sign variable | Counterexample |
| N10 | `D` objects with per-object communication: the sign of one object (or of a region of objects) is proposed by the speaker from its own factors and judged by the listener from its own likelihood of those objects only; with both dictionaries resampled, the joint posterior of sign system and dictionaries is stationary and the chain converges to it | [MHNG] Algorithm 2 (per-object communication), in the single-shared-sign reading; convergence is not stated there | prior on sign systems given as positive factors held by the speaker; dictionary priors and channels > 0; the regions cover all objects | `SymbolEmergence.weight_signFactors`, `SymbolEmergence.signSweep_isStationary`, `SymbolEmergence.objRound_isStationary`, `SymbolEmergence.objRound_tendsto`, `SymbolEmergence.objRound_margSign_tendsto`, `SymbolEmergence.Minimal.objRound_margSign_tendsto` | U11, G3 | std | dictionaries are resampled exactly, a sum over all dictionaries of one agent; a prior factor coupling several objects is allowed | Complete |

## Priority 5: joint inference and learning

| ID | Claim | Reference | Assumptions | Lean theorem | Depends on | Axioms | Scope and known limits | Status |
|---|---|---|---|---|---|---|---|---|
| G1 | A kernel that updates one block of the state and is reversible (stationary) for each conditional is reversible (stationary) for the joint: correctness of Gibbs and Metropolis-within-Gibbs | standard | none | `SymbolEmergence.liftFiber_isReversible`, `SymbolEmergence.liftFiber_isStationary` | | std | finite; the block structure is any equivalence `S ≃ F × C` | Complete |
| G2 | Exact resampling from a conditional leaves it invariant | standard | weights ≥ 0 with positive mass (for stochasticity) | `SymbolEmergence.gibbsKernel_isReversible`, `SymbolEmergence.gibbsKernel_isStationary` | | std | | Complete |
| G3 | The minimal emergence model with the local dictionaries sampled by the agents: the game on `(s, dA, dB)` has the joint weight of E1 as target, its sign marginal is the posterior of the marginalized model, the chain converges, and at noise `1/4` the limit distinguishes the objects with probability `16/25` | this project | prior, dictionary priors, channels > 0 | `SymbolEmergence.dictGame_weight`, `SymbolEmergence.margSign_dictGame`, `SymbolEmergence.dictGame_tendsto`, `SymbolEmergence.dictGame_margSign_tendsto`, `SymbolEmergence.Minimal.probDistinct_dictGame_quarter`, `SymbolEmergence.MHNG.tvDist_margSign_le` | N8, E1, E5 | std | whole sign systems are uttered here; object-wise utterances are N10. The sign system is shared, the dictionaries are private | Complete |
| G4 | Factors that an update cannot change cancel: if on each fiber the weight is a local weight times a factor constant on the fiber, a fiber kernel correct for the local weight lifts to a kernel correct for the whole weight | standard | none | `SymbolEmergence.liftFiber_isReversible_of_factor`, `SymbolEmergence.liftFiber_isStationary_of_factor` | G1 | std | the algebraic core of every local update below | Complete |

## Priority 6: more than two agents

| ID | Claim | Reference | Assumptions | Lean theorem | Depends on | Axioms | Scope and known limits | Status |
|---|---|---|---|---|---|---|---|---|
| R1 | If a group `s` utters an exact sample of its own group posterior and a disjoint agent (or group `t`, unanimously) accepts with local likelihood ratios, the posterior of `s ∪ t` is reversible, stationary, and the limit of the chain | [RMHNG] Theorem 1, inductive step, under the assumption that the inner game is an exact state-independent sampler | detailed balance: likelihoods ≥ 0, `s`, `t` disjoint. Stationarity and convergence: prior, likelihoods > 0 | `SymbolEmergence.groupExchange_isReversible`, `SymbolEmergence.groupExchange_isStationary`, `SymbolEmergence.tendsto_tvDist_groupExchange` | M4, M5 | std | idealized: exact sampling by the speaking group; a single sign shared by all; no learning | Complete |
| R2 | One speaker and unanimously accepting listeners sample exactly from the `N`-agent posterior, without recursion | factorized (delayed-acceptance) Metropolis–Hastings is standard; as a naming game: this project, literature not searched exhaustively | as R1 with `s = {i}` | `SymbolEmergence.groupExchange_singleton`, `SymbolEmergence.Counterexamples.unanimous_isStationary_threeAgent` | R1 | std | the group must know whether all accepted; acceptance is less frequent than with the centralized rule | Complete |
| R3 | Repeating two-agent exchanges among `N` agents converges to the posterior of all `N` | (false) | | `SymbolEmergence.Counterexamples.pairwise_ne_threeAgent_posterior` | M6 | std | three identical agents over `ℚ`: the listener's sign has unique stationary law `(4/5, 1/5)`, the two-agent posterior, against `(8/9, 1/9)` | Counterexample |
| R4 | The recursive naming game with finitely many inner iterations `T`: its kernel, and a bound on the distance of its stationary law from the `N`-agent posterior | [RMHNG] calls it an approximation; no bound is given | | | R1 | | | Not Started |
| R5 | [RMHNG] Theorems 1 and 2 as stated: convergence "to a MCMC sampler" as `T → ∞` | [RMHNG] | | | R4 | | needs a precise statement first; the paper's notion is informal | Not Started |

## Priority 7: communication structure

H1–H4 are stated for groups of agents. H5–H8 treat the communication graph as an object
(`Distributed/CommGraph.lean`, `Spatial/Network.lean`).

| ID | Claim | Reference | Assumptions | Lean theorem | Depends on | Axioms | Scope and known limits | Status |
|---|---|---|---|---|---|---|---|---|
| H1 | Along a path without repetition (a chain or a branch of a tree), passing an exact sample of the accumulated group posterior to a new agent gives the posterior of the enlarged group | R1 | as R1 | (R1: `groupExchange_isStationary` with `t = {j}`, `j ∉ s`) | R1 | std | idealized exact sampling at each hop | Complete |
| H2 | When a sign carrying an agent's evidence is judged again by that agent (a cycle), the stationary law squares that agent's likelihood | this project | likelihoods ≥ 0 for detailed balance; > 0 for stationarity | `SymbolEmergence.groupExchange_isReversible_overlap`, `SymbolEmergence.groupExchange_isStationary_overlap` | S1 | std | | Complete |
| H3 | Communication around a cycle gives the collective posterior | (false) | | `SymbolEmergence.Counterexamples.cycle_double_counts` | H2 | std | three identical agents: `16/17` against the posterior `8/9` | Counterexample |
| H4 | Connectivity of the communication graph is sufficient for pairwise naming games to reach the collective posterior | (false) | | (R3: `pairwise_ne_threeAgent_posterior`, on the complete graph on three agents) | R3 | std | in the pairwise game a speaker's utterance does not depend on its current sign, so evidence does not propagate beyond one hop | Counterexample |
| H5 | Communication graphs as formal objects (`SimpleGraph` on the agents), kept apart from the factor graph and from the adjacency of cells. A proposal flooded from `p` reaches exactly the agents connected to `p`, and comes back to `p` as soon as `p` has a neighbour; judging every received copy makes the weight of judge `j` enter `m j` times | standard (rumour propagation, data incest in distributed fusion) | weights ≥ 0, proposal reversible for `u` | `SymbolEmergence.floodCount_pos_iff`, `SymbolEmergence.two_le_floodCount_self`, `SymbolEmergence.multiMH_isReversible` | M10, H2 | std | static graph, reliable links, one round at a time; flooding in which every reached agent forwards to all neighbours | Complete |
| H6 | Exact rounds on graphs with cycles. (a) Flooding with one judgment per agent and proposal: on a connected graph the acceptance is the abstract unanimous one. (b) Convergecast on a spanning tree: the report at the root is the product of all decisions, each once. (c) With identifiers in the reports, any structure reaching every agent gives the same result, however often it visits an agent; without identifiers an agent visited `k` times counts `k` times | standard distributed-computing constructions; exactness as a sampler from M10 | (a) connected; (b) the tree has no repeated agent and contains all; (c) the structure contains all agents | `SymbolEmergence.dedupAccept_eq_of_pos`, `SymbolEmergence.dedupMH_isReversible`, `SymbolEmergence.flood_dedup_isReversible`, `SymbolEmergence.RTree.agg_eq`, `SymbolEmergence.RTree.agg_spanning`, `SymbolEmergence.treeRound_isReversible`, `SymbolEmergence.RTree.aggDedup_covering`, `SymbolEmergence.RTree.aggDedup_of_participants`, `SymbolEmergence.treeRoundDedup_isReversible`, `SymbolEmergence.treeRound_isReversible_count`, `SymbolEmergence.Examples.Networks.ringTree_respects`, `SymbolEmergence.Examples.Networks.ring_tree_exact`, `SymbolEmergence.Examples.Networks.ring_flood_returns`, `SymbolEmergence.Examples.Networks.starTree_respects`, `SymbolEmergence.Examples.Networks.star_tree_exact`, `SymbolEmergence.Examples.Networks.triangleWalk_respects`, `SymbolEmergence.Examples.Networks.triangle_walk_counts_twice` | M10, H5 | std | the spanning tree is given; that a connected graph has one is in Mathlib and is not connected to `RTree` here. Examples: ring of four, complete graph on three | Complete |
| H7 | On a disconnected graph a round cannot collect every judgment: a tree of links rooted at `p` contains only agents reachable from `p`. With no link between two agents, the joint posterior still depends on the unreachable agent's observation, so no protocol can make the first agent's sign follow it | this project (elementary) | none | `SymbolEmergence.RTree.reachable_of_mem_nodes`, `SymbolEmergence.RTree.not_spanning_of_not_reachable`, `SymbolEmergence.Examples.Networks.no_link_no_tree`, `SymbolEmergence.Examples.Networks.posterior_depends_on_unreachable` | H6 | std | the impossibility is shown on one two-agent example, as a dependence of the target on unreachable data | Complete |
| H8 | A decentralized region update of a factorized model carried out over a network: it is enough that the tree reaches the owners of the factors touching the region; the result is the kernel of U11. Example: the three agents of U13 on a path `A — C — B` | this project, from H6 and U11 | factors ≥ 0, symmetric proposal | `SymbolEmergence.Spatial.aggDedup_region`, `SymbolEmergence.Spatial.networkUpdate_eq_decentralized`, `SymbolEmergence.Spatial.networkUpdate_isReversible`, `SymbolEmergence.Examples.Networks.relay_respects`, `SymbolEmergence.Examples.Networks.grid_network_update` | H6, U11 | std | the factor graph says who must be asked, the communication graph whether they can be reached | Complete |
| H9 | Asynchronous rounds, concurrent proposals for overlapping regions, message loss, changing graphs; construction of the spanning tree by the agents | | | | | | open | Not Started |

## Priority 8: shared information and data provenance

| ID | Claim | Reference | Assumptions | Lean theorem | Depends on | Axioms | Scope and known limits | Status |
|---|---|---|---|---|---|---|---|---|
| S1 | Updating twice on the same observation is updating on the squared likelihood; it multiplies posterior odds by the likelihood ratio again and is strictly overconfident | standard | evidences ≠ 0; for strictness: positive prior and likelihood at the two values, and `l y < l x` | `SymbolEmergence.posterior_duplicate`, `SymbolEmergence.duplicate_odds`, `SymbolEmergence.duplicate_overconfident` | F5 | std | | Complete |
| S2 | Treating one observation as two independent ones gives the correct posterior | (false) | | `SymbolEmergence.Counterexamples.duplicate_ne` | | std | correct `(1/2, 1/2)`, duplicated `(2/3, 1/3)`; harmless only for an uninformative observation (`posterior_duplicate_eq_of_const`) | Counterexample |
| S3 | The normalized product of local posteriors that share a prior and common evidence is the joint posterior | (false) | | `SymbolEmergence.naive_fusion`, `SymbolEmergence.Counterexamples.naive_fusion_ne` | | std | `naive_fusion` says exactly what the product is: prior and common evidence enter twice | Counterexample |
| S4 | Dividing the product of local posteriors by the posterior given the common evidence gives the joint posterior | standard (fusion of conditionally independent sources) | the three evidences ≠ 0; private evidence multiplicative, i.e. conditionally independent given the latent variable; the common posterior is known | `SymbolEmergence.fusion_div_common` | | std | two agents | Complete |
| S5 | Data generated from an observation alone is no new evidence about the latent variable; using it as an independent observation is wrong | standard | generation probability ≠ 0 and independent of the latent variable | `SymbolEmergence.posterior_derived`, `SymbolEmergence.Counterexamples.synthetic_as_real_ne` | | std | says nothing against using synthetic data for learning a model; it concerns Bayesian updating of beliefs about the world | Complete |
| S6 | Sequential updating equals batch updating for dependent observations when the second update uses `p(y ∣ x, w)` | standard (chain rule) | joint ≥ 0; first evidence ≠ 0 | `SymbolEmergence.posterior_general_sequential` | F5 | std | two observations | Complete |
| S7 | A calculus of provenance: observations with recorded sources, and a fusion rule that is correct for any overlap structure | this project | | | | | | Not Started |

## Priority 9: temporal Bayesian world models

| ID | Claim | Reference | Assumptions | Lean theorem | Depends on | Axioms | Scope and known limits | Status |
|---|---|---|---|---|---|---|---|---|
| T1 | Chapman–Kolmogorov: multi-step prediction composes; prediction maps distributions to distributions | standard | kernel stochastic (for the second part) | `SymbolEmergence.chapman_kolmogorov`, `SymbolEmergence.predict_pow_add`, `SymbolEmergence.isPMF_predict` | | std | finite hidden Markov model, time-homogeneous kernel | Complete |
| T2 | The sequential Bayes filter equals the posterior of the current state given the whole observation history | standard | initial mass one; every evidence along the way ≠ 0 (automatic for a stochastic kernel and positive likelihoods) | `SymbolEmergence.filter_eq_normalize_forward`, `SymbolEmergence.evidencesNeZero_of_pos`, `SymbolEmergence.forward_cons_apply` | F5 | std | the history posterior is expressed by the unnormalized forward recursion; its expansion as a sum over whole trajectories is proved for one step only | Partial |
| T3 | Simultaneous, conditionally independent observations by two agents can be fused at once or in either order | standard | evidences ≠ 0 | `SymbolEmergence.filterStep_two_agents` | F5 | std | two agents | Complete |
| T4 | Separate local updates of a common prediction give the centralized result when the prediction is divided out; the exchange protocol reaches the centralized filtering distribution | S4, D4 | evidences ≠ 0, prediction of mass one; for the protocol: prediction and likelihoods > 0 | `SymbolEmergence.filterStep_fusion_div_prior`, `SymbolEmergence.tendsto_tvDist_filter_exchange` | S4, D4 | std | one time step; agents share the same prediction | Complete |
| T5 | Smoothing; posterior predictive distribution of future observations | standard | | | | | | Not Started |
| T6 | Correspondence with the collective world model of [DCWM] | [DCWM] | | | | | [DCWM] is variational and has no exact statement to map; T3 and T4 are the exact counterparts of what it approximates | Not Started |

## Priority 10: spatially explicit world models

| ID | Claim | Reference | Assumptions | Lean theorem | Depends on | Axioms | Scope and known limits | Status |
|---|---|---|---|---|---|---|---|---|
| U1 | A sensor's likelihood depends on the field only through the cells of its footprint | this project | none | `SymbolEmergence.Spatial.Sensor.lik_congr` | | std | finite set of cells; readings independent given the field | Complete |
| U2 | A cell that no sensor covers is not identified: its posterior is as indifferent as the prior | this project | prior indifferent to the state of that cell | `SymbolEmergence.Spatial.posterior_update_unobserved`, `SymbolEmergence.Examples.cellProb_AB_11` | | std | a prior with spatial correlation would violate the assumption, and then unobserved cells are informed by observed ones | Complete |
| U3 | Relabelling the cells (a change of coordinates or of spatial index), with prior, footprint and readings transported, does not change the inference | this project | the relabelling is a bijection | `SymbolEmergence.Spatial.Sensor.lik_relabel`, `SymbolEmergence.Spatial.posterior_relabel` | | std | bijective relabellings only; resampling to another resolution is a change of model | Complete |
| U4 | Moving a footprint while keeping the readings is harmless | (false) | | `SymbolEmergence.Examples.moved_footprint_ne` | | std | `2 × 2` grid over `ℚ` | Counterexample |
| U5 | Two agents observing different parts of a grid reach the centralized posterior of the field by the exchange protocol; exact values on a `2 × 2` grid | this project, using D4 | prior over fields and channels > 0 | `SymbolEmergence.Spatial.tendsto_tvDist_spatial_exchange`, `SymbolEmergence.Examples.grid_exchange_tendsto`, `SymbolEmergence.Examples.cellProb_A_00`, `SymbolEmergence.Examples.cellProb_AB_00`, `SymbolEmergence.Examples.cellProb_AB_10` | D4 | std | the unit of communication is a whole field, which does not scale; messages about single cells or regions are not formalized | Complete |
| U6 | Metric structure, real coordinates and connection to LeanGeodesy, LeanGeospatial, LeanComputationalGeometry | | | | | | no dependency is added until one is needed; local messages per cell or region are U7–U13 | Not Started |
| U7 | A factor with scope `A` is unchanged by a change of the field outside `A`; the weight is the product of the factors touching a region and the rest, and the rest cannot see a change inside the region; a posterior ratio of two fields that differ inside a region involves the touching factors only | standard (Markov random fields) | none (ratio form: weight ≠ 0) | `SymbolEmergence.Spatial.Factor.val_update_of_notMem`, `SymbolEmergence.Spatial.weight_eq_rest_mul_local`, `SymbolEmergence.Spatial.restWeight_congr`, `SymbolEmergence.Spatial.weight_mul_localWeight`, `SymbolEmergence.Spatial.weight_div_weight` | | std | finite cells, one finite state type for all cells | Complete |
| U8 | The local conditional of a region depends on the rest of the field only through its Markov blanket, and it is the conditional of the global model | standard (local Markov property of a Gibbs field) | positivity for the second statement | `SymbolEmergence.Spatial.localWeight_congr`, `SymbolEmergence.Spatial.fiberWeight_congr`, `SymbolEmergence.Spatial.localGibbs_apply` | U7 | std | | Complete |
| U9 | A local update that is reversible (stationary) for the product of the touching factors is reversible (stationary) for the global weight; local Gibbs and local Metropolis–Hastings updates are | standard (Geman and Geman 1984; Metropolis-within-Gibbs) | Gibbs detailed balance: none; stationarity: factors > 0. MH: factors ≥ 0, proposal ≥ 0 (stochastic for stationarity) | `SymbolEmergence.Spatial.localKernel_isReversible`, `SymbolEmergence.Spatial.localKernel_isStationary`, `SymbolEmergence.Spatial.localGibbs_isReversible`, `SymbolEmergence.Spatial.localGibbs_isStationary`, `SymbolEmergence.Spatial.localMH_isReversible`, `SymbolEmergence.Spatial.localMH_isStationary` | G4, U7 | std | | Complete |
| U10 | A sweep of local updates over regions covering all cells, each able to reach every configuration of its region, has a unique stationary distribution and converges to it; local Gibbs sweeps converge to the normalized global weight | standard (Geman and Geman 1984, for positive distributions) | factors > 0; the regions cover the cells | `SymbolEmergence.Spatial.sweep_isStationary`, `SymbolEmergence.Spatial.sweep_pos`, `SymbolEmergence.Spatial.sweep_stationary_unique`, `SymbolEmergence.Spatial.tendsto_tvDist_sweep`, `SymbolEmergence.Spatial.tendsto_tvDist_gibbsSweep` | U9, M5, M6 | std | deterministic order within a sweep; no rate is stated beyond the Doeblin bound of M5 | Complete |
| U11 | Decentralized local updates: factors are owned by agents; a proposed change of a region is judged by each agent from its own touching factors, and applied if all accept. If the proposal is reversible for the weights of the non-judging agents (symmetric proposal judged by all; or one agent proposing from its own factors), the global weight is reversible; an agent's decision reads only the scopes of its own touching factors; agents with no touching factor need not take part; every touching factor is evaluated exactly once; covering sweeps converge to the centralized posterior | factorized MH is standard (M10); a nearby distributed algorithm is LocalMetropolis (Feng, Sun, Yin 2017); the formulation with factor ownership is this project | detailed balance: factors ≥ 0; convergence: factors > 0, proposals symmetric and positive, regions cover the cells | `SymbolEmergence.Spatial.agentWeight_congr`, `SymbolEmergence.Spatial.factorizedAccept_participants`, `SymbolEmergence.Spatial.prod_agentWeight`, `SymbolEmergence.Spatial.decentralized_isReversible`, `SymbolEmergence.Spatial.decentralized_symmetric_isReversible`, `SymbolEmergence.Spatial.decentralized_proposer_isReversible`, `SymbolEmergence.Spatial.decentralized_isStationary`, `SymbolEmergence.Spatial.decentralized_proposer_isStationary`, `SymbolEmergence.Spatial.tendsto_tvDist_decentralizedSweep` | M10, U9, U10 | std | one region is updated at a time; who talks to whom while collecting the decisions is not modelled here (Priority 7). The kernel differs from centralized MH (M11) | Complete |
| U12 | Without spatial dependence, nothing observed elsewhere is informative: if no factor reads both a cell of `A` and a cell outside, the marginal on `A` is the normalized product of the factors inside `A`, and adding factors that do not touch `A` leaves it unchanged | standard | factors > 0 | `SymbolEmergence.Spatial.isPMF_marginal`, `SymbolEmergence.Spatial.marginal_normalize_of_split`, `SymbolEmergence.Spatial.marginal_of_blanket_empty`, `SymbolEmergence.Spatial.marginal_sum_elim_of_disjoint` | U7 | std | generalizes U2 from an indifferent prior to any model with an empty Markov blanket | Complete |
| U13 | A coupled `2 × 2` binary grid, three agents (couplings; two observers with overlapping footprints), one unobserved cell: exact posterior marginals; the unobserved cell moves from `1/2` to `937/1586` through the coupling and stays at `1/2` without it; its Markov blanket and the judges of each cell; the decentralized single-cell sweep has the centralized posterior as its unique stationary law and converges to it | this project | none (a concrete model) | `SymbolEmergence.Examples.CoupledGrid.coupled_00`, `SymbolEmergence.Examples.CoupledGrid.coupled_01`, `SymbolEmergence.Examples.CoupledGrid.coupled_10`, `SymbolEmergence.Examples.CoupledGrid.coupled_11`, `SymbolEmergence.Examples.CoupledGrid.prior_11`, `SymbolEmergence.Examples.CoupledGrid.uncoupled_11`, `SymbolEmergence.Examples.CoupledGrid.unobserved_cell_informed`, `SymbolEmergence.Examples.CoupledGrid.markovBlanket_11`, `SymbolEmergence.Examples.CoupledGrid.participants_11`, `SymbolEmergence.Examples.CoupledGrid.participants_01`, `SymbolEmergence.Examples.CoupledGrid.decentralized_stationary`, `SymbolEmergence.Examples.CoupledGrid.decentralized_stationary_unique`, `SymbolEmergence.Examples.CoupledGrid.decentralized_tendsto`, `SymbolEmergence.Examples.CoupledGrid.gibbs_tendsto` | U8–U12 | std | exact values over `ℚ` by kernel evaluation; convergence over `ℝ` | Complete |

## Priority 11: limits and counterexamples

Counterexamples proved under other priorities: M8 (composition and reversibility), N9
(per-agent copies of the sign), R3 (pairwise exchanges), S2, S3 (double counting), U4
(moved footprint), and the non-identifiability results E7, E8, U2.

| ID | Claim | Reference | Assumptions | Lean theorem | Depends on | Axioms | Scope and known limits | Status |
|---|---|---|---|---|---|---|---|---|
| V1 | Detailed balance (or stationarity) implies convergence | (false) | | `SymbolEmergence.Counterexamples.one_isReversible`, `SymbolEmergence.Counterexamples.not_tendsto_one` | | std | the kernel that never moves | Counterexample |
| V2 | Agents that agree, and whose naming game converges, are right about the world | (false) | | `SymbolEmergence.Counterexamples.wrong_model_joint_lt_single`, `SymbolEmergence.Counterexamples.right_model_joint`, `SymbolEmergence.Counterexamples.wrong_model_tendsto` | D4 | std | two agents sharing a wrong sensor model: pooling moves the true state from `1/4` to `1/10`, where the correct model gives `9/10` | Counterexample |
| V3 | Convergence of the exchange protocol without positivity of the likelihoods | | | | | | open: with zero likelihoods the chain can be reducible; the behaviour also depends on the convention for a zero denominator in the acceptance ratio | Not Started |
| V4 | Approximate local inference: distance of the stationary law from the posterior as a function of the local error | | | | | | | Not Started |

## Priority 4: minimal symbol emergence

| ID | Claim | Reference | Assumptions | Lean theorem | Depends on | Axioms | Scope and known limits | Status |
|---|---|---|---|---|---|---|---|---|
| E1 | Marginalizing the unknown local dictionaries gives a legitimate likelihood, and the marginal of the joint posterior over (sign system, dictionaries) is the posterior of the sign system | this project | none for the identity; ≥ 0 for non-negativity | `SymbolEmergence.sum_fullPosterior`, `SymbolEmergence.Observer.lik_nonneg` | | std | finite objects, signs, categories | Complete |
| E2 | The prior on sign systems is symmetric under permutations of the signs | this project | uniform prior | `SymbolEmergence.Minimal.prior_perm` | | std | minimal model | Complete |
| E3 | The posterior is invariant under permutations of the signs | this project | dictionary prior and sign-system prior invariant under the permutation | `SymbolEmergence.Observer.lik_perm`, `SymbolEmergence.posterior_perm`, `SymbolEmergence.Minimal.jointPosterior_perm` | | std | general model and minimal model | Complete |
| E4 | Observation strictly raises the probability of a sign system that distinguishes the objects: `1/2 → 1/(1+4ε(1-ε))`, `4/7` at `ε = 1/4` | this project | `0 < ε < 1`, `ε ≠ 1/2` | `SymbolEmergence.Minimal.probDistinct_prior`, `SymbolEmergence.Minimal.probDistinct_single`, `SymbolEmergence.Minimal.probDistinct_single_quarter`, `SymbolEmergence.Minimal.prior_lt_single` | E1 | std | 2 objects, 2 signs, 2 categories; the agents perceive the objects in different categories | Complete |
| E5 | Two agents together do strictly better than one: `1/(1+(4ε(1-ε))²)`, `16/25` at `ε = 1/4` | this project | `0 < ε < 1`, `ε ≠ 1/2` | `SymbolEmergence.Minimal.probDistinct_joint`, `SymbolEmergence.Minimal.probDistinct_joint_quarter`, `SymbolEmergence.Minimal.single_lt_joint` | E1 | std | as E4 | Complete |
| E6 | The naming game converges to that collective posterior | this project, using D4 | `0 < ε < 1` | `SymbolEmergence.Minimal.mhng_tendsto_jointPosterior` | D4 | std | the utterance is a whole sign system; see `docs/limitations.md` | Complete |
| E7 | Determining names differs from acquiring the structure of a shared sign system: no sign system moved by a symmetry has posterior above `1/2`, while "the objects have different signs" can have posterior `1` | this project | symmetry as in E3 | `SymbolEmergence.posterior_le_half_of_perm_ne`, `SymbolEmergence.Minimal.jointPosterior_le_half`, `SymbolEmergence.Minimal.structure_certain_names_undetermined` | E3 | std | | Complete |
| E8 | If perception is pure noise nothing is learned | this project | `ε = 1/2` | `SymbolEmergence.Minimal.no_gain_at_half` | | std | boundary of E4, E5 | Complete |
| E9 | Joint posterior of signs and meanings; posterior predictive distribution of the other agent's perception before and after receiving the shared sign; listening does not hurt the expected Brier score, and strictly helps in the minimal model (`47/63 → 74240032749/100036777984` at noise `1/4`) | this project; E10 | prior, likelihoods ≥ 0, speaker's evidence ≠ 0; the model is correctly specified | `SymbolEmergence.coarsen_signalJoint`, `SymbolEmergence.sign_does_not_hurt`, `SymbolEmergence.Minimal.expectedBrier_before`, `SymbolEmergence.Minimal.expectedBrier_after`, `SymbolEmergence.Minimal.sign_strictly_helps` | E1, E10, G3 | std | expectation only: for an individual percept the prediction can get worse. The gain is small because the sign reveals the other agent's partition, not its labels | Complete |
| E10 | The posterior predictive distribution is a probability distribution and minimizes the expected Brier score among predictors using the same information; a Bayes predictor with finer information is at least as good in expectation | standard (the Brier score is a proper scoring rule) | joint weight ≥ 0 | `SymbolEmergence.isPMF_bayesPredictor`, `SymbolEmergence.expectedBrier_eq_bayes_add`, `SymbolEmergence.bayesPredictor_optimal`, `SymbolEmergence.expectedBrier_bayes_le_coarsen` | F1 | std | any finite target and information; one scoring rule (Brier) | Complete |

## Non-vacuity

| ID | Claim | Lean theorem | Status |
|---|---|---|---|
| X1 | The convergence theorem applies to a concrete kernel that is irreducible and aperiodic but not strictly positive | `SymbolEmergence.Examples.lazyFlip_tendsto` | Complete |
| X2 | The hypotheses of M5 (MH), D4 and E6 hold for concrete models | examples in `LeanSymbolEmergence/Examples/Chain.lean` | Complete |
| X3 | The definitions compute the stated numbers over `ℚ` | `#guard` checks in `LeanSymbolEmergence/Examples/Rational.lean` | Complete (computation, not proof) |

## Phase 2

| ID | Topic | Status |
|---|---|---|
| P5 | Joint inference of signs, representations, dictionaries and parameters; Gibbs and Metropolis-within-Gibbs (see G1–G4, N8–N10) | Partial |
| P6 | Recursive MHNG for `N` agents: exact idealized version, finite-`T` approximation, counterexamples (see R1–R5) | Partial |
| P7 | Communication structure (see H1–H9) | Partial |
| P8 | Shared information and data provenance (double counting, synthetic data; see S1–S7) | Partial |
| P9 | Temporal Bayesian world models (filtering, fusion; see T1–T6) | Partial |
| P10 | Spatially explicit world models (see U1–U13) | Partial |
| P11 | Limits, impossibility results and counterexamples (see V1–V4 and the list above them) | Partial |

Phase 2 rows will be split into individual claims when work on them starts.

## Change log

- 2026-11-28: ledger created with items F1–F6, M1–M8, D1–D7, N1–N10, E1–E9, X1–X3 and
  the Phase 2 placeholders. N9 and N10 were added after reading [MHNG] Algorithm 2: the
  paper's proof treats the sign as a single variable, the algorithm keeps one copy per
  agent.
- 2026-11-28: after v0.1.0. Added the Priority 5 table (G1–G3). N8 changed from
  Not Started to Complete in the single-sign form, with its scope stated. N9 changed from
  Not Started to Counterexample: an exact computation showed that the two-copy
  algorithm with learning steps does not keep the posterior, and the counterexample is
  now proved.
- 2026-11-28: added the Priority 6 table (R1–R5). R1–R3 proved; R4, R5 open.
- 2026-11-28: added the Priority 8 table (S1–S7). S1–S6 proved; S7 open. A first
  choice of numbers for the S3 counterexample was rejected by the kernel: when
  prior times common likelihood is uniform, counting it twice is harmless.
- 2026-11-28: added the Priority 9, 10 and 11 tables (T1–T6, U1–U6, V1–V4). T2 is
  marked Partial, not Complete: the filter is proved equal to the normalized forward
  recursion, but the forward recursion is identified with the sum over trajectories for
  one step only.
- 2026-11-28: added the Priority 7 table (H1–H5). H1 and H4 are consequences of R1 and
  R3 and name those theorems; H2 and H3 are new. Graphs themselves are not formalized
  (H5).
- 2026-11-29: second mission ("from symbol emergence to spatially explicit collective
  world models"), base commit `c3aad53`. Added M9–M11 (propose–accept kernels,
  factorized acceptance), G4, E10, U7–U13. G3, N10 and E9 changed to Complete, each
  with its scope; N10 is proved in the single-shared-sign reading and with exact
  resampling of the dictionaries. U6 now only names the metric structure; the local
  messages it used to mention are U7–U13. N9 gained four theorems that locate the cause
  of the two-copy failure in the learning step; its status is unchanged.
- 2026-11-29: H5 ("graphs as formal objects ... open") split into H5–H9. H5–H8 are
  proved for a static graph, reliable links and one round at a time; H9 collects what
  is left (asynchrony, concurrency, failures, dynamic graphs).
