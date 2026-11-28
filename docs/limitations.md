# Limitations

What the formalization does not cover, and what should not be read into it.

## Finite and exact

- All state spaces (signs, representations, observations, objects, categories) are
  finite types. Continuous representations (the Gaussian mixtures and VAEs of the
  papers) are not covered.
- All conditional distributions are exact. The papers' experiments replace exact
  conditionals by amortized variational inference and gradient training; nothing here
  speaks about those approximations.
- Convergence statements are qualitative limits, with the crude geometric bound
  `(1 - δ)^n` from a minorization. There is no spectral gap, no mixing time, and no
  statement about how many iterations are enough in practice.

## The naming game

- The game is formalized for the sign of one object. `NamingGame/MHNG.lean` treats the
  communication step with the internal representations and parameters fixed;
  `NamingGame/FullGame.lean` adds the agents' private states and their local updates
  (learning and perception) and proves invariance of, and convergence to, the joint
  posterior (ledger item N8). The local updates must be exactly invariant for the
  agent's own conditional distribution. A learning step that only approximates it is
  not covered.
- Those results are for a chain with a single shared sign. Algorithm 2 of the paper is
  written with one copy of the sign per agent (`w^A`, `w^B`). For that literal chain
  the result is false once the agents learn: `Counterexamples/TwoCopy.lean` gives a
  game in which the unique stationary law of the two-copy round gives agent `A`'s sign
  the marginal `350/503` where the posterior has `2/3` (ledger item N9). The paper's
  proof treats the sign as one variable, so this does not contradict its Theorem 1; it
  says that the theorem is about the single-sign chain. In a decentralized
  implementation the single-sign chain requires both agents to hold the same current
  sign, for instance by the listener reporting whether it accepted.
- Detailed balance, stationarity and convergence are proved here under positivity of the
  prior and of both local likelihoods. The paper states none of the three; they are
  standard consequences of Metropolis–Hastings theory under those assumptions, and they
  should be attributed to that theory, not to the paper.
- If a likelihood vanishes somewhere, the acceptance and kernel equalities still hold
  under the weaker hypotheses stated in `mhAccept_eq_listenerOf` and
  `exchangeKernel_eq_mhKernel`. Convergence then holds on the support, provided the
  chain starts there and some power of the kernel connects it
  (`tendsto_tvDist_of_pow_pos_on`); that hypothesis has to be checked for each model
  and can fail (`Counterexamples/HardConstraints.lean`).
- In Lean a division by zero is zero. For `mhAccept` this means that a move out of a
  state of zero target weight is never accepted, so such a state is absorbing
  (`mhKernel_apply_self_of_target_zero`). The usual convention accepts such moves; it
  is available as the separate definition `mhAcceptEscape`. The two agree on the
  support.
- The prior over signs is common knowledge of both agents.

## The minimal symbol emergence model

- The objects, their identity across agents (joint attention) and the set of candidate
  signs are given. The number of signs does not emerge, objects are not discovered, and
  nothing is claimed about compositionality or natural language.
- What increases is the posterior probability of a structural property of the sign
  system ("the two objects have different signs"), from `1/2` to `4/7` to `16/25` at
  noise `1/4`. Which sign names which object is never determined: the posterior is
  invariant under permutations of the signs, so every single sign system keeps
  probability at most `1/2` (`jointPosterior_le_half`).
- The example assumes that each agent perceived the two objects in different categories.
  It is one data set, not an average over data. For other data (an agent perceiving both
  objects in the same category) the posterior moves the other way.
- With the dictionaries marginalized out, the utterance has to be a whole sign system,
  because the marginal likelihood does not factor over objects. With the dictionaries
  kept in the state (`Emergence/JointLearning.lean`) it does factor, and signs are
  uttered one object or one region at a time; both chains have the same sign marginal in
  the limit.
- In the joint chain each agent resamples its whole dictionary exactly from its
  conditional, which is a sum over all dictionaries of that agent. This is exact
  inference by sampling, not learning by approximation. The symmetry under renaming of
  signs remains: a meaning is learned only up to that symmetry.
- The prior on sign systems must be given as factors held by whoever speaks. A prior
  that couples objects is allowed in that form.
- At `ε = 1/2` nothing is learned (`no_gain_at_half`). At `ε = 0` the structure is
  learned with certainty and the names remain undetermined
  (`structure_certain_names_undetermined`), but the convergence theorem does not apply
  there, because some likelihoods vanish.

## Provenance

- `Bayesian/Evidence.lean` assumes that the primitive observations are conditionally
  independent given the latent variable. Under that assumption a set of identifiers
  describes what an agent knows. An identifier does not make an observation
  independent; for dependent observations the joint model is needed.
- A derived datum is treated as carrying at most the information of its sources. This
  is exact when the derivation is lossless or the sources are known as well. For a lossy
  summary whose sources are unknown, the true likelihood is a sum over the possible
  sources and is not produced by any operation on identifier sets.

## Approximation

- The perturbation bounds of `Markov/Perturbation.lean` are stated with the one-step
  Doeblin constant `δ` of the exact kernel. They are correct for any `δ > 0`, but `δ`
  can be very small, and then `η/δ` is a weak bound. Sharper constants (spectral gap,
  ergodicity coefficients of powers) are not formalized.
- The error `η` of an approximate kernel is a hypothesis. Nothing here computes it for
  a variational or neural approximation.
- In the recursive naming game the constant `δ` is shown to exist and is not computed.

## Agreement is not truth

Convergence of the naming game means that the agents' shared sign follows the posterior
given both agents' data under both agents' models. It says nothing about whether those
models are right about the world. `Counterexamples/Limits.lean` proves an instance: two
agents who share a wrong sensor model become more confident in the wrong state when they
pool their data, and their naming game converges to that posterior.

## Time and space

- The temporal modules cover finite hidden Markov models, with kernels and observation
  models that may change from step to step. Filtering, smoothing and prediction are
  exact and centralized: one agent holds the whole belief over states. Only one
  observation update is carried out by the decentralized protocol (ledger T4).
- With a field as the state, the belief is a function on all fields. It stays a product
  over cells only when both the dynamics and the observations act cell by cell; the
  counterexamples show that this cannot be assumed. No approximation that forces a
  factorized form (mean field, assumed-density filtering) is analysed.
- The spatial module is a finite set of cells without metric structure. In
  `Spatial/Field.lean` the unit of communication is a whole field. In
  `Spatial/FactorGraph.lean` it is the state of one region: a local update reads the
  factors that touch the region and the cells in their scopes, nothing else. The cost of
  one update is the number of configurations of the region times the number of touching
  factors, not the number of fields.
- All cells have the same finite state type.
- Convergence of local updates is proved for positive factors. A hard constraint (a
  factor that is zero somewhere) can disconnect the support for single-cell updates;
  larger blocks can reconnect it. There is no general criterion here for which blocks
  suffice. If a region's local weight is zero for every configuration given the rest,
  the local Gibbs update is not a stochastic kernel at that state.
- The convergence statements give no useful rate. The bound behind them is the Doeblin
  bound of a whole sweep, which is exponentially small in the number of cells.
- A decentralized update is specified as a kernel: who proposes, who judges, with which
  factors. `Distributed/CommGraph.lean` shows two ways of collecting the judgments over
  a graph that give exactly that kernel (one judgment per proposal under flooding; a
  spanning tree). Both assume a static graph, reliable links and one round at a time:
  the state must not change while a round is under way. Concurrent proposals for
  overlapping regions, lost messages and changing graphs are not modelled. The spanning
  tree is given, not constructed by the agents.
- The decentralized kernel has the centralized posterior as stationary law but is not
  the centralized Metropolis–Hastings kernel; it accepts less often, and by a standard
  argument (Peskun ordering, not formalized here) it cannot mix faster.
- Invariance is proved for bijective relabellings of cells. Reprojection or resampling
  between grids of different resolution is not a bijection of cells; it is a change of
  the observation model, and nothing here says it preserves the inference.

## Statements of the literature that are not formalized

See `docs/literature-review.md` for the list, in particular:

- the recursive naming game for `N` agents (Inukai et al. 2023) with finitely many inner
  iterations. Its theorems are limit statements as the inner iteration count tends to
  infinity. `Distributed/MultiAgent.lean` proves the exact step that the paper's
  induction relies on, under the assumption that the speaking group samples its group
  posterior exactly. `Distributed/Recursive.lean` bounds the error at finite iteration
  counts for a simplified variant in which every inner chain is restarted from a fixed
  law, so that proposals do not depend on the past. The published algorithm keeps the
  inner state; nothing is proved about it at finite iteration counts;
- the free-energy formulations of the collective predictive coding papers, which
  contain definitions and a decomposition but no theorem;
- the collective world model of Nomura et al. (2025), which has no sampler and no
  convergence statement.
