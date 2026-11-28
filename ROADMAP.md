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

The library stays generic. Geospatial applications are a separate module and add no
dependency until one is needed.
