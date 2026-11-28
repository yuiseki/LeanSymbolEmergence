# Roadmap

Status of each item is tracked in `docs/theorem-coverage.md`. This file gives the order
of work and the intent.

## Phase 1: minimum viable formalization (done, v0.1.0)

- Priority 0: finite Bayesian inference.
- Priority 1: Metropolis–Hastings, detailed balance, convergence in total variation.
- Priority 2: decentralized inference between two agents.
- Priority 3: the communication step of the Metropolis–Hastings naming game.
- Priority 4: a minimal model of symbol emergence with unknown local dictionaries.

## Phase 2

- Priority 5: joint inference and representation learning. A joint posterior over
  signs, latent representations, local dictionaries and parameters; Gibbs and
  Metropolis-within-Gibbs; conditions under which local updates and sign exchange
  preserve the same target. Done so far: the block-update principle, the game with
  private states and exact local updates (Theorem 1 of the MHNG paper in single-sign
  form, with convergence), and a counterexample for the literal two-copy Algorithm 2.
  Next: the minimal emergence model with sampled dictionaries as an instance.
- Priority 6: the recursive naming game for `N` agents. Done so far: the idealized step
  with exact sampling from partial posteriors, an exact protocol with unanimous
  listeners, and a counterexample for repeated pairwise exchanges. Next: finite inner
  iterations as an approximation, with an error bound or a counterexample.
- Priority 7: communication graphs (complete, chain, tree, ring, star, disconnected,
  dynamic): which structures recover the collective posterior, and double counting on
  cycles. Done: exactness along paths without repetition, double counting when
  evidence returns on a cycle, and insufficiency of connectivity for pairwise games,
  all stated for groups of agents. Next: graphs as formal objects, schedules, and a
  protocol that is exact on graphs with cycles.
- Priority 8: shared information and data provenance. Done: duplicated observations,
  shared evidence and its correction, derived and synthetic data, sequential updating
  under dependence. Next: a calculus of provenance for arbitrary overlap.
- Priority 9: temporal Bayesian world models. Done: prediction, filtering, agreement
  with the forward recursion, fusion of simultaneous observations. Next: the trajectory
  sum, smoothing, posterior prediction.
- Priority 10: spatially explicit world models, as a separate application module. Done:
  fields, sensors with footprints, relabelling invariance, a `2 × 2` example. Next:
  messages about single cells or regions in place of whole fields.
- Priority 11: limits, impossibility results and counterexamples. Proved so far are
  listed in the ledger; open: zero likelihoods, approximate local inference.

## Second mission: towards spatially explicit collective world models

Goal: under stated assumptions, agents with partial and uncertain observations of a
finite spatial domain form and update, by local state updates and local communication,
a global posterior that agrees with centralized Bayesian inference; and the conditions
under which this fails.

- Consolidation (done): propose–accept kernels, factorized acceptance, cancellation of
  untouched factors, the cause of the two-copy failure. See `docs/consolidation.md`.
- Signs and meanings (done): dictionaries sampled, object-wise utterances, posterior
  prediction through the shared sign.
- Factorized spatial inference (done): factors with scopes, Markov blankets, local Gibbs
  and Metropolis–Hastings, decentralized updates by factor owners, convergence of
  covering sweeps, a coupled grid.
- Communication graphs (done for static graphs and serialized rounds): flooding and
  double counting, exact rounds by deduplication or by a spanning tree, impossibility on
  disconnected graphs. Open: asynchrony, concurrent proposals, failures.
- Provenance (done for conditionally independent primitive observations): evidence
  identifiers, fusion by union, derived and synthetic data. Open: dependent
  observations, lossy summaries.
- Time (done): trajectories, forward–backward smoothing, prediction, time-dependent
  models, preservation and loss of spatial factorization. Open: decentralized inference
  over space–time.
- Hard constraints (done): supports, convergence on an invariant support, failure of
  unconditional convergence, disconnection under local updates and its repair by a
  block update. Open: a general criterion for which blocks connect a constrained
  support.
- Approximate kernels (done): perturbation bounds; a recursive naming game with
  restarted inner chains. Open: inner chains that keep their state (extended state
  space); computable contraction constants.
- An integrated demonstrator (done): `Examples/WorldModel.lean`. Not yet combined in
  one model: learning the meaning of signs, hard constraints, approximate updates.

The library stays generic. Geospatial applications are a separate module and add no
dependency until one is needed.
