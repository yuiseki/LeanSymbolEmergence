# LeanSymbolEmergence

Machine-checked mathematics of symbol emergence as decentralized Bayesian inference, in
Lean 4 with Mathlib.

The question behind the project: when several agents have incomplete observations and
different internal representations, under what conditions can they form and update a
shared representation of the world by communication alone, and where are the
mathematical limits?

The first result formalized is the Metropolis–Hastings naming game (MHNG) of Taniguchi
et al.: a speaker utters a sign sampled from its own posterior, and a listener accepts
or rejects it using only its own likelihood. This protocol has exactly the transition
kernel of a centralized Metropolis–Hastings sampler for the posterior given both agents'
data, so the agents jointly sample from a posterior that neither can compute alone.

## What is proved

Everything below is checked by the Lean kernel, with no `sorry` and no axioms beyond
Lean's standard three. Statements hold for finite state spaces; algebraic statements
hold over any ordered field (so over `ℝ` and `ℚ`), limits over `ℝ`.

- Bayesian foundations. Normalization, positivity of the evidence, the posterior,
  factorization of the posterior under conditional independence, equivalence of
  sequential and batch updating, and invariance under the order of observations.
- Metropolis–Hastings. The acceptance probability is a probability, the kernel is
  stochastic, it satisfies detailed balance (assuming only non-negativity), detailed
  balance gives stationarity, and a finite chain converges in total variation to its
  stationary distribution if it is strictly positive, primitive, or irreducible and
  aperiodic. The convergence proof is a direct Doeblin minorization argument with the
  bound `(1 - δ)^n`.
- Decentralized inference between two agents. The listener's local acceptance
  probability equals the centralized MH acceptance probability
  (`mhAccept_eq_listenerOf`), the two kernels are equal (`exchangeKernel_eq_mhKernel`),
  the centralized posterior is stationary, the same holds with the roles exchanged, and
  for the alternation and any mixture of the two directions; all of these converge.
  Speaker and listener are separate interfaces whose types admit only local information
  and the communicated sign.
- The naming game. The communication step of MHNG, with the correspondence to the paper
  documented in `LeanSymbolEmergence/NamingGame/MHNG.lean`.
- The naming game with learning. With the agents' private states (representations,
  parameters) in the chain, any local update that is exactly invariant for the agent's
  own conditional leaves the joint posterior invariant (`Game.updateA_isStationary`),
  a full round does too, and with exact resampling the game converges to the joint
  posterior of signs and private states. This holds for a chain with one shared sign.
  For the version in which each agent keeps its own copy of the sign, as the paper's
  Algorithm 2 is written, it fails: `Counterexamples/TwoCopy.lean` proves a game whose
  two-copy chain gives one agent's sign the stationary probability `350/503` where the
  posterior has `2/3`.
- More than two agents. If a group of agents utters an exact sample of its own group
  posterior and the other agents accept unanimously, each with its own likelihood
  ratio, the posterior of all of them is reversible, stationary and the limit of the
  chain (`groupExchange_isReversible`, `tendsto_tvDist_groupExchange`). This covers the
  idealized inductive step of the recursive naming game, and gives an exact `N`-agent
  protocol with one speaker and no recursion. Repeating two-agent exchanges does not
  reach the `N`-agent posterior, and a sign that returns around a cycle to an agent
  whose evidence it already carries has that evidence counted twice
  (`Counterexamples/Pairwise.lean`).
- Evidence that is not independent. Counting an observation twice is strictly
  overconfident; the product of local posteriors that share evidence counts the shared
  part twice, and dividing by the posterior given the shared part repairs it exactly;
  data derived from an observation is no new evidence about the world.
- Provenance. Observations carry identifiers; an agent's knowledge is a set of them.
  Under conditional independence, fusing by union is centralized Bayesian updating,
  idempotent and independent of the order and path of the messages, for any overlap;
  derived and synthetic data add nothing to their known sources, and products with
  different names but a common source are not independent (`Bayesian/Evidence.lean`).
- Time. For a finite hidden Markov model with time-dependent kernels and observation
  models: Chapman–Kolmogorov, the joint weight of whole trajectories, the Bayes filter
  as the marginal of the trajectory posterior on the current state, forward–backward
  smoothing as marginalization of trajectories, normalized predictions of future states
  and observations, fusion of simultaneous observations by two agents, and the exchange
  protocol as an observation update. With fields as states, a factorized belief stays
  factorized under cell-wise dynamics and cell-wise observations, and is destroyed by a
  coupling dynamics or a relational observation (`Counterexamples/Factorization.lean`).
- Space, as a separate application module. Fields on a finite set of cells, sensors
  with footprints, non-identifiability of unobserved cells, invariance of the inference
  under relabelling of the cells, and a `2 × 2` grid observed by two agents with exact
  posterior values.
- Signs and meanings together. The chain on (sign system, `A`'s dictionary, `B`'s
  dictionary) has the joint posterior as its limit; its sign marginal is the posterior
  of the model with the dictionaries summed out, so the `16/25` below is reproduced
  without marginalizing by hand. Signs can be uttered one object at a time: for fixed
  dictionaries the weight of a sign system is a product of factors on single objects
  (`Emergence/JointLearning.lean`).
- Prediction. The posterior predictive distribution minimizes the expected Brier score,
  and more information never hurts in expectation. In the minimal model, hearing the
  other agent's sign strictly improves the expected prediction of that agent's private
  categorization (`Emergence/Prediction.lean`).
- Factorized spatial models. The weight of a field is a product of local factors, each
  with a scope (`Spatial/FactorGraph.lean`). Factors that do not touch a region cancel
  from every posterior ratio inside it; the local conditional depends on the rest only
  through the Markov blanket; local Gibbs and local Metropolis–Hastings updates keep
  the global posterior; sweeps over regions that cover the cells converge to it.
- Decentralized local updates. When the factors are held by different agents, a proposed
  change of a region is judged by each agent from its own factors that touch the region,
  and applied if all accept. Agents with no such factor need not be asked, every factor
  is evaluated exactly once, the centralized posterior is reversible, and covering
  sweeps converge to it. This kernel is not the centralized Metropolis–Hastings kernel:
  it has the same stationary law and accepts less often (`factorizedAccept_le`).
- Communication graphs. One update round on a graph of agents: flooding returns a
  proposal to its sender on any graph with an edge, and judging every copy counts
  evidence several times; judging once per proposal, or collecting decisions up a
  spanning tree, is exact whatever cycles the graph has; on a disconnected graph no
  round can collect all judgments (`Distributed/CommGraph.lean`,
  `Spatial/Network.lean`).
- Spatial dependence and information. If no factor links a region to the rest, nothing
  observed elsewhere changes its marginal. On a coupled `2 × 2` grid with three agents,
  the cell nobody observes moves from `1/2` to `937/1586`
  (`Examples/CoupledGrid.lean`).
- Hard constraints. The support of the target is invariant under Metropolis–Hastings;
  a chain converges on its support when some power of the kernel connects it; started
  at a state of zero weight, the library's Metropolis–Hastings chain never moves
  (division by zero is zero), so convergence from everywhere is false; zero evidence
  means no posterior exists. A constraint "two cells are equal" splits the support for
  single-cell updates, and a block update of both cells repairs it
  (`Markov/Support.lean`, `Counterexamples/HardConstraints.lean`).
- Approximate kernels. If the kernel that is run is within `η` of the exact one, row by
  row, and the exact one has Doeblin constant `δ`, the law after `n` steps is within
  `(1 - δ)^n + η/δ` of the exact stationary law, and any stationary law of the
  approximate kernel is within `η/δ` (`Markov/Perturbation.lean`). Applied to a
  recursive naming game whose inner chains are restarted and run for `T` steps: the
  error at depth `d` is at most `(1 - δ)^T Σ_{j<d} (1/δ)^j`, at a cost of
  `T + … + T^d` judgments per sample (`Distributed/Recursive.lean`).
- An integrated model (`Examples/WorldModel.lean`). The coupled grid at two times, three
  agents on a triangle, five readings and a relayed copy: the centralized posterior, its
  agreement with provenance-aware fusion and with the sequential filter, invariance and
  convergence of decentralized updates collected over a spanning tree, the effect of a
  new reading, a prediction for the next time, the uncertainty of a never-observed
  cell, and the wrong posterior obtained by counting the relayed copy twice.
- Limits. Detailed balance without convergence; agents that agree, converge, and are
  wrong because they share a wrong model.
- A minimal model of symbol emergence. Two objects, two candidate signs, two agents with
  two internal categories each and unknown local dictionaries from signs to categories,
  with uniform priors, so that no sign has a meaning in advance. With perception noise
  `1/4`, the probability that the shared sign system distinguishes the two objects is

  | | probability |
  |---|---|
  | prior | 1/2 |
  | posterior, one agent | 4/7 |
  | posterior, both agents | 16/25 |

  In general it is `1/(1 + 4ε(1-ε))` and `1/(1 + (4ε(1-ε))²)` for noise `ε`. The naming
  game converges to the two-agent posterior. The posterior is invariant under
  permutations of the signs, so which sign names which object is never determined: every
  individual sign system keeps posterior probability at most `1/2`, even when the
  structure is known with certainty.

## What is not proved

- Learning steps that only approximate the agent's conditional distribution
  (variational inference, gradient steps). The learning results assume exact invariance.
- Anything about continuous representations, neural networks, or approximate inference.
- The recursive naming game of Inukai et al. with finitely many inner iterations, in
  which the inner games keep their state. The error bound here is for a simplified
  variant with restarted inner chains.
- Asynchronous or concurrent updates, message loss and changing communication graphs.
- Emergence of the vocabulary, discovery of objects, compositionality, natural language.
- That agreement between agents implies correctness about the world.

`docs/limitations.md` has the full list, and `docs/theorem-coverage.md` records the
status of every claim, including those not started.

## Layout

```
LeanSymbolEmergence/
  Foundations/Normalize.lean            IsPMF, mass, normalize
  Bayesian/Posterior.lean               evidence, posterior, sequential = batch
  Bayesian/ConditionalIndependence.lean CondIndep, factorization of the posterior
  Bayesian/Provenance.lean              duplicates, shared evidence, derived data
  Bayesian/Evidence.lean                evidence identifiers, provenance sets, derivations
  Markov/Basic.lean                     IsStationary, IsReversible
  Markov/Convergence.lean               tvDist, Doeblin contraction, convergence
  Markov/Aperiodic.lean                 irreducible + aperiodic implies primitive
  Markov/MetropolisHastings.lean        mhAccept, mhKernel
  Distributed/TwoAgent.lean             Speaker, Listener, exchangeKernel
  Markov/Fiber.lean                     block updates: Gibbs, Metropolis-within-Gibbs
  Markov/ProposeAccept.lean             propose-accept kernels, factorized acceptance
  Markov/Support.lean                   zero weights: invariant supports, restricted convergence
  Markov/Perturbation.lean              error bounds for approximate kernels
  Distributed/Recursive.lean            recursive naming game with finitely many inner steps
  Bayesian/Predictive.lean              posterior predictive, Brier score
  Distributed/MultiAgent.lean           N agents: group speakers, unanimous listeners
  Distributed/CommGraph.lean            flooding, spanning-tree rounds, disconnected graphs
  Spatial/Network.lean                  region updates carried out over a network
  Temporal/Filter.lean                  hidden Markov models: prediction, filtering, fusion
  Temporal/Trajectory.lean              trajectories, forward-backward smoothing, prediction
  Temporal/SpatialDynamics.lean         fields as states; when factorization survives
  Spatial/Field.lean                    fields, sensors, footprints, relabelling
  Spatial/FactorGraph.lean              local factors, local and decentralized updates
  Spatial/Marginal.lean                 marginals of a region; no coupling, no information
  NamingGame/MHNG.lean                  the MHNG communication step
  NamingGame/FullGame.lean              the game with private states and learning
  NamingGame/TwoCopy.lean               the literal two-copy algorithm
  Emergence/Dictionary.lean             sign systems with unknown local dictionaries
  Emergence/Minimal.lean                the 2 x 2 x 2 example
  Emergence/JointLearning.lean          sampling the dictionaries; object-wise utterances
  Emergence/Prediction.lean             predicting the other agent's percept
  Counterexamples/                      claims that fail
  Examples/                             non-vacuity and exact rational computation
  Axioms.lean                           axiom audit (generated)
docs/
  mathematical-foundations.md           reading guide to the definitions
  literature-review.md                  what the papers state and prove
  theorem-coverage.md                   ledger of claims and their status
  axiom-audit.md                        audit policy and result
  limitations.md                        what is not covered
  related-mathematics.md                the standard results the newer modules rest on
  consolidation.md                      what is reused; the two-copy failure, step by step
```

## Build and verify

Requires [elan](https://github.com/leanprover/elan). The toolchain (Lean 4.34.0) and
Mathlib (v4.34.0) are pinned.

```
lake exe cache get   # download the Mathlib build cache
make build           # lake build: library, examples, axiom audit
make verify          # build, then source, ledger and axiom checks
```

`make verify` fails if any source contains `sorry`, `admit`, an `axiom` or
`native_decide`, if any audited theorem depends on an axiom other than `propext`,
`Classical.choice`, `Quot.sound`, or if the coverage ledger and the audit disagree.

## References

- T. Taniguchi, Y. Yoshida, Y. Matsui, N. Le Hoang, A. Taniguchi, Y. Hagiwara.
  Emergent communication through Metropolis–Hastings naming game with deep generative
  models. Advanced Robotics 37(19), 2023. arXiv:2205.12392.
- J. Inukai, T. Taniguchi, A. Taniguchi, Y. Hagiwara. Recursive Metropolis–Hastings
  naming game: symbol emergence in a multi-agent system based on probabilistic
  generative models. Frontiers in Artificial Intelligence 6, 2023.
- T. Taniguchi. Collective predictive coding hypothesis: symbol emergence as
  decentralized Bayesian inference. Frontiers in Robotics and AI 11, 2024.
- T. Taniguchi, S. Takagi, J. Otsuka, Y. Hayashi, H. T. Hamada. Collective predictive
  coding as model of science. Royal Society Open Science 12(6), 2025.
- K. Nomura, T. Aoki, T. Taniguchi, T. Horii. Decentralized collective world model for
  emergent communication and coordination. arXiv:2504.03353, 2025.

This project is independent of the authors of these papers. Statements proved here that
go beyond what a paper states are marked as such in `docs/literature-review.md`.

## Licence

Apache-2.0. See `LICENSE`.
