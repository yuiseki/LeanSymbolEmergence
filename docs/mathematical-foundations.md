# Mathematical foundations

A reading guide to the definitions, in the order of the import graph. Names are in the
namespace `SymbolEmergence`.

## Scalars

Everything algebraic is stated over a linearly ordered field `K`
(`[Field K] [LinearOrder K] [IsStrictOrderedRing K]`). Taking `K = ℝ` gives the usual
theory and is required only where a limit is taken. Taking `K = ℚ` makes every
definition executable, which is what `Examples/Rational.lean` uses.

## Distributions (`Foundations/Normalize.lean`)

- A weight function on a finite type `α` is a function `w : α → K`.
- `IsPMF p`: `p` is non-negative and sums to one.
- `mass w = ∑ a, w a`, the normalizing constant; `normalize w a = w a / mass w`.
- `isPMF_normalize`: `normalize w` is a distribution when `w ≥ 0` and `mass w > 0`.
- `mass_pos_iff`: for `w ≥ 0`, `mass w > 0` iff some `w a > 0`.

Distributions are a predicate on plain functions and not a new type, so that a
distribution is a row vector, a Markov kernel is a Mathlib matrix, and a step of a chain
is `Matrix.vecMul`. Mathlib's set `stdSimplex K α` expresses the same predicate but is
deprecated in favour of a finitely supported type that does not act on matrices.

## Bayes' rule (`Bayesian/Posterior.lean`)

For a prior `prior : α → K` and a likelihood `lik : α → K` (the probability of the data
actually observed, as a function of the latent value; any non-negative function):

- `evidence prior lik = ∑ a, prior a * lik a`,
- `posterior prior lik a = prior a * lik a / evidence prior lik`.

`posterior_posterior` is the identity behind sequential updating:
`posterior (posterior prior l₁) l₂ = posterior prior (l₁ * l₂)` when the first evidence
is non-zero. `updateAll` folds `posterior` over a list of likelihoods;
`updateAll_eq_posterior_prod` and `updateAll_perm` give batch equivalence and order
invariance.

## Conditional independence (`Bayesian/ConditionalIndependence.lean`)

For a joint `J : α → β → γ → K` of a latent variable and two observations, `CondIndep J`
is `p(w,x,y) p(w) = p(w,x) p(w,y)`. `CondIndep.posterior_eq` shows that then the
posterior of `w` given `(x, y)` is `posterior p(w) (p(x∣w) p(y∣w))`. The multiplicative
form of the likelihood used everywhere else is therefore exactly the conditional
independence of the observations given the latent variable.

## Markov chains (`Markov/Basic.lean`, `Markov/Convergence.lean`, `Markov/Aperiodic.lean`)

- A kernel is `P ∈ Matrix.rowStochastic K α`; `P x y` is the probability of `x → y`.
- `IsStationary π P`: `π ᵥ* P = π`. `IsReversible π P`: `π x * P x y = π y * P y x`.
  Both are stated for arbitrary weights `π` and pass to `normalize π`.
- `tvDist μ ν = (∑ a, |μ a - ν a|) / 2`.
- Minorization: `m y ≤ P x y` for all `x, y`. Then
  `tvDist (μ ᵥ* P) (ν ᵥ* P) ≤ (1 - ∑ m) * tvDist μ ν` (`tvDist_vecMul_le`), because on
  vectors of total mass zero the kernel acts as `P - 1 ⊗ m`, whose rows have mass
  `1 - ∑ m`.
- Consequences: geometric convergence over any `K` (`tvDist_vecMul_pow_le`), convergence
  over `ℝ` for positive kernels, for primitive kernels, and for kernels that are
  irreducible and aperiodic at one state.
- `IsAperiodicAt P x`: the gcd of the return times of `x` is one. Irreducible and
  aperiodic implies primitive by the fact that an additively closed set of naturals with
  gcd one contains all large numbers (`Nat.exists_mem_closure_of_ge` in Mathlib).

Detailed balance is used only to obtain stationarity. Convergence uses stationarity and
a mixing condition, and never detailed balance.

## Metropolis–Hastings (`Markov/MetropolisHastings.lean`)

- `mhAccept π Q x y = min 1 (π y * Q y x / (π x * Q x y))`.
- `mhKernel π Q x y = Q x y * mhAccept π Q x y + [x = y] * ∑ z, Q x z * (1 - mhAccept π Q x z)`.
- `flow_mul_mhAccept`: `π x * Q x y * mhAccept π Q x y = min (π x * Q x y) (π y * Q y x)`.
  The right-hand side is symmetric, which is detailed balance; it needs only `π, Q ≥ 0`.
- `indepKernel q`: the proposal that ignores the current state.

## Two agents (`Distributed/TwoAgent.lean`)

- `Speaker K W` is a distribution over signs to utter; `Listener K W` is an acceptance
  probability for (current sign, received sign).
- `speakerOf prior lik` utters from `posterior prior lik`; `listenerOf lik` accepts with
  `min 1 (lik w' / lik w)`.
- `exchangeKernel s l` is the transition kernel of one exchange on the listener's sign.
- `jointWeight prior likA likB w = prior w * likA w * likB w`, whose normalization is
  the centralized posterior `posterior prior (likA * likB)`.

The key computation (`mhAccept_eq_listenerOf`): with target `prior·likA·likB` and
proposal `prior·likA / Z`, the Hastings ratio is

    (p' a' b' · p a / Z) / (p a b · p' a' / Z) = b' / b.

## Naming game (`NamingGame/MHNG.lean`)

An `MHNG.Agent K W Z O` holds its local models `P(z∣w,φ)`, `P(o∣z,θ)` and its current
representation and observation. Its local likelihood of a sign is `P(z∣w,φ)` at its own
`z`. The two agents may have different types `Z`, `O`. The file's docstring gives the
correspondence with the paper.

## Unknown dictionaries (`Emergence/Dictionary.lean`, `Emergence/Minimal.lean`)

- A sign system is `s : Obj → Sign`. An `Observer K Sign Cat` has a prior over its
  dictionary `d : Sign → Cat` and a noise channel on categories.
- `Observer.lik c s = ∑ d, dictPrior d * ∏ x, channel (d (s x)) (c x)`: the dictionary is
  marginalized out. This likelihood couples the objects, which is why a whole sign
  system is the unit of communication.
- `Observer.lik_perm`: the likelihood is invariant under a permutation `σ` of the signs
  when the dictionary prior is, by reindexing the sum along `d ↦ d ∘ σ`.
- In the minimal model, with flip noise `ε` and data in which the agent perceives the two
  objects in different categories: a merging sign system (`s false = s true`) has
  likelihood `ε(1-ε)`, since one dictionary entry must explain two different
  perceptions; a distinguishing one has likelihood `1/2 · 1/2 = 1/4`, since two
  independent uniform dictionary entries explain one perception each. Hence the
  posterior probability of distinguishing is `(1/4)/(1/4 + ε(1-ε)) = 1/(1 + 4ε(1-ε))`
  for one agent and `(1/16)/(1/16 + ε²(1-ε)²) = 1/(1 + (4ε(1-ε))²)` for two.


## Propose–accept kernels (`Markov/ProposeAccept.lean`)

`proposeAccept Q a x y = Q x y * a x y`, plus the total rejection probability on the
diagonal. `mhKernel π Q = proposeAccept Q (mhAccept π Q)` and
`exchangeKernel s l = proposeAccept (indepKernel s.utter) l.accept`, both by `rfl`.

`factorizedAccept g t x y = ∏ j ∈ t, min 1 (g j y / g j x)`: each judge `j` decides from
its own weight. With a proposal reversible for `u`, the kernel is reversible for
`u x * ∏ j ∈ t, g j x` (`factorizedMH_isReversible`). The identity behind it is
`a * min 1 (b / a) = min a b` for `a, b ≥ 0`, which also holds at `a = 0` with Lean's
`x / 0 = 0`.

## Factorized spatial models (`Spatial/FactorGraph.lean`, `Spatial/Marginal.lean`)

| Object | Lean | Meaning |
|---|---|---|
| world | `Cell → S` | a field over finitely many cells |
| factor | `Factor K Cell S` | `scope`, `val`, and a proof that `val` reads only `scope` |
| model | `F : ι → Factor K Cell S` | `weight F w = ∏ i, (F i).val w` |
| factor graph | `touching F A` | the factors whose scope meets the region `A` |
| Markov blanket | `markovBlanket F A` | cells outside `A` sharing a factor with `A` |
| local conditional | `normalize (fiberWeight F A r)` | law of the field on `A` given the rest `r` |
| local update | `localKernel A P` | `liftFiber (regionSplit A) P` |
| ownership | `owner : ι → Ag` | which agent holds which factor |
| an agent's view | `agentWeight F owner A j` | product of `j`'s factors touching `A` |
| marginal | `marginal A μ` | law of the field on `A` |

A posterior is a model in which some factors are priors or couplings and others are
likelihoods of observations; an observation with footprint `A` is a factor with scope
`A`. Three different graphs are involved and are kept apart: the adjacency of cells (not
a primitive here; it is whatever the coupling factors induce), the factor graph (which
factor reads which cell), and the communication graph of the agents (not modelled yet).

## Joint learning (`Emergence/JointLearning.lean`)

`dictGame prior oA oB cA cB` is a `Game` whose private states are the dictionaries. For
fixed dictionaries, `signFactors` writes the weight of a sign system as prior factors
times one factor of `A` and one of `B` per object; `signSweep` is the decentralized
proposer update of `Spatial/FactorGraph.lean` with cells = objects, lifted to the state
with dictionaries.

## Prediction (`Bayesian/Predictive.lean`, `Emergence/Prediction.lean`)

`bayesPredictor p z = normalize (p · z)`; `expectedBrier p q`; `coarsen g p` forgets
information. `signalJoint` is the joint weight of `A`'s percept and of (`B`'s percept,
the sign `A` utters).

## Communication graphs (`Distributed/CommGraph.lean`, `Spatial/Network.lean`)

`G : SimpleGraph Ag` is who can talk to whom. `floodCount G p j` counts the copies of a
proposal from `p` that reach `j`. `multiAccept g m` is the acceptance probability when
judge `j` evaluates `m j` times; `dedupAccept g m` when it evaluates once if `m j > 0`.
`RTree Ag` is a rooted tree of agents (`leaf`, `graft`); `RTree.agg` multiplies the
decisions up the tree, `RTree.aggDedup` merges them by agent identifier.
`Spatial.networkUpdate` is a region update whose judgments are collected by a tree.

## Evidence and provenance (`Bayesian/Evidence.lean`)

`evLik lik s w = ∏ e ∈ s, lik e w` and `evPosterior prior lik s` for a set `s` of
evidence identifiers; `obsJoint` is the generative model that makes sets of identifiers
sufficient. `fuseAll` is repeated union. `Datum` is a derivation tree with `support`
(primitive sources), `count` (occurrences), `naiveLik` and `awareLik`.

## Trajectories (`Temporal/Trajectory.lean`, `Temporal/SpatialDynamics.lean`)

A `Step` is a transition kernel and a likelihood. `pathWeight x ss ys` is the weight of
visiting the states `ys` after `x` along the steps `ss`; `sumPaths n f` sums over all
state sequences of length `n`. `fwd` and `bwd` are the forward and backward variables,
`filterS` the sequential filter, `smoothed` the smoothed law at a split of the history.
For fields, `siteKernel t` moves each cell independently and `IsProductField` says that
a law is a product over cells.

## Hard constraints (`Markov/Support.lean`)

`IsInvariantSet P S` (the chain cannot leave `S`), `SupportedOn μ S`. `mhAccept` keeps
its definition; `mhAcceptEscape` is the variant that accepts every move whose forward
flow is zero.

## Approximation (`Markov/Perturbation.lean`, `Distributed/Recursive.lean`)

The distance between two kernels is given row by row, as a hypothesis
`∀ x, tvDist (P x) (Q x) ≤ η`. `nestedLaw target a ν₀ T k` is the output law of level
`k` of a nested sampler with `T` inner steps; `recursiveLaw` is its instance for the
naming game, and `judgments T d` counts listener decisions.
