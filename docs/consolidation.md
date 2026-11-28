# Consolidation: what the existing theorems give, and where the two-copy game fails

Written at the start of the second mission (base commit `c3aad53`) and kept up to date
with the code. It answers two questions: which existing results are reused for
factorized spatial models, and what exactly breaks in the two-copy naming game.

## One construction behind every update

All update rules in the library are instances of two constructions.

1. `proposeAccept Q a` (`Markov/ProposeAccept.lean`): propose from `Q x ·`, accept with
   probability `a x y`. `mhKernel` and `exchangeKernel` are this by definition
   (`mhKernel_eq_proposeAccept`, `exchangeKernel_eq_proposeAccept`).
2. `liftFiber e P` (`Markov/Fiber.lean`): split the state as (part to update, part to
   keep) and update the first part by a kernel that may read the second.

The two facts that make local updates correct are:

- `factorizedMH_isReversible`: if several judges each accept with their own ratio and
  the proposal is reversible for a weight `u`, the product of `u` and all the judges'
  weights is reversible;
- `liftFiber_isReversible_of_factor`: factors that are constant on a fiber cancel, so a
  fiber kernel only has to be correct for the factors the update can change.

| Existing module | What is reused | Where |
|---|---|---|
| `Markov/Fiber.lean` | block updates; now also cancellation of untouched factors | every local kernel of `Spatial/FactorGraph.lean`; object-wise utterances in `Emergence/JointLearning.lean` |
| `NamingGame/FullGame.lean` | the game with private states, its Gibbs steps and its positivity argument | `dictGame`: the private states are the local dictionaries |
| `Distributed/MultiAgent.lean` | unanimous acceptance | generalized from a state-independent speaker to any reversible proposal (`factorizedAccept`); the old theorems are unchanged |
| `Spatial/Field.lean` | sensors with footprints | a sensor's likelihood is a product of site factors; `Examples/CoupledGrid.lean` uses the same noise channel |
| `Markov/Convergence.lean` | Doeblin bound, uniqueness | `sweep_stationary_unique`, `tendsto_tvDist_sweep` |
| `Bayesian/Provenance.lean`, `Temporal/Filter.lean` | not yet reused by the new modules | Priorities 4 and 5 of the second mission |

## The two-copy naming game: what breaks

Setting (`NamingGame/TwoCopy.lean`, `Counterexamples/TwoCopy.lean`): each agent keeps
its own copy of the sign, `w^A` and `w^B`; a talking step updates the listener's copy; a
learning step resamples an agent's private state from that agent's own copy. In the
counterexample `A` has no private state and `B` has a binary one.

| Question | Answer | Lean |
|---|---|---|
| Is there a natural two-copy target with the right marginals? | Yes: `p(b) p(w^A ∣ b) p(w^B ∣ b)`. Both copies then have the posterior marginal `2/3`. | `twoCopyProduct_marginals` |
| Do the talking steps keep it? | Yes, and in general: a talking step keeps any law in which the listener's copy has its conditional posterior given the private states. | `Game.talkAB2_isStationary_of_factor`, `twoCopyProduct_talk_isStationary` |
| Does the learning step keep it? | No. The new private state is drawn from `B`'s copy only; `A`'s copy was fitted to the old private state. | `twoCopyProduct_learnB2_not_isStationary` |
| What is the actual stationary law? | Unique; `B`'s copy `2/3` (correct), `A`'s copy `350/503`. | `twoCopyStat_unique`, `twoCopyStat_margSignB`, `twoCopyStat_margSignA` |
| Do the agents end up holding the same sign? | No: the copies differ with probability `512/1509`. | `twoCopyStat_disagree` |

So the four candidate explanations separate as follows.

- Mismatch of private and shared state: this is the cause. A private state must be
  learned from the same sign variable that the next listener's decision is about. With
  one shared sign this holds by construction (`Game.round_isStationary`).
- Change of the dependence structure by the learning step: this is the mechanism. Before
  learning, the copies are conditionally independent given `b`; after it, `b` depends on
  `w^B` and not on `w^A`.
- Marginals versus joint: one copy having the right marginal (`B`'s) says nothing about
  the joint law, nor about the other copy.
- Convergence versus agreement: the two-copy chain converges (it has a unique stationary
  law) and the agents still disagree a third of the time. Convergence to the posterior,
  in the single-sign chain, is a statement about one shared variable; it is not a
  statement that two private copies coincide.

What this does and does not say about the paper. The proof of Theorem 1 of Taniguchi et
al. treats the sign as one variable, and for that chain the result holds, with the
strengthening to invariance and convergence proved here. Algorithm 2 is written with
`w^A` and `w^B`; reading it as two separately stored copies is our reading. The
counterexample shows that under this reading, with learning steps, the chain does not
target the posterior. It does not show an error in the paper's theorem, and it says
nothing about the experiments of the paper.
