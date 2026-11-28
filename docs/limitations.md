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

- Only the communication step for the sign of one object is formalized, with the
  internal representations `z` and local parameters `φ` held fixed
  (`LeanSymbolEmergence/NamingGame/MHNG.lean`). The agents' learning and perception
  steps, and hence Theorem 1 of Taniguchi et al. (2023) for the whole game, are not yet
  formalized (ledger item N8).
- The state of the chain is a single sign: the listener's current sign. Algorithm 2 of
  the paper lets each agent keep its own copy `w^A`, `w^B`; the paper's proof treats `w`
  as one variable and so do we. Whether the literal two-copy algorithm leaves the joint
  posterior invariant is not settled here (ledger item N9).
- Detailed balance, stationarity and convergence are proved here under positivity of the
  prior and of both local likelihoods. The paper states none of the three; they are
  standard consequences of Metropolis–Hastings theory under those assumptions, and they
  should be attributed to that theory, not to the paper.
- If a likelihood vanishes somewhere, the acceptance and kernel equalities still hold
  under the weaker hypotheses stated in `mhAccept_eq_listenerOf` and
  `exchangeKernel_eq_mhKernel`, but convergence may fail: the chain can be unable to
  reach or to leave part of the space. No theorem here covers that case.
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
- In the naming game for this model the utterance is a whole sign system (an assignment
  of signs to both objects), because after the local dictionary is marginalized out the
  likelihood does not factor over objects. This differs from the per-object utterances
  of the paper's Algorithm 2.
- The local dictionaries are marginalized exactly. An agent that instead samples or
  learns its dictionary (representation learning proper) is Priority 5.
- At `ε = 1/2` nothing is learned (`no_gain_at_half`). At `ε = 0` the structure is
  learned with certainty and the names remain undetermined
  (`structure_certain_names_undetermined`), but the convergence theorem does not apply
  there, because some likelihoods vanish.

## Agreement is not truth

Convergence of the naming game means that the agents' shared sign follows the posterior
given both agents' data under both agents' models. It says nothing about whether those
models are right about the world. A formal treatment of misspecified models, biased
observation and duplicated evidence is planned under Priorities 8 and 11.

## Statements of the literature that are not formalized

See `docs/literature-review.md` for the list, in particular:

- the recursive naming game for `N` agents (Inukai et al. 2023), whose theorems are
  limit statements as the inner iteration count tends to infinity;
- the free-energy formulations of the collective predictive coding papers, which
  contain definitions and a decomposition but no theorem;
- the collective world model of Nomura et al. (2025), which has no sampler and no
  convergence statement.
