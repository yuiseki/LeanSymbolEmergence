# Related mathematics

This file records the existing mathematics that the modules on factorized spatial
models, decentralized local updates, provenance, filtering and perturbation rest on. Its
purpose is to keep apart what is standard and what, if anything, is particular to this
project. Nothing in those modules is claimed as a new theorem: see the summary at the
end. The notes were taken by a literature search on the date below; the confidence
label on each entry says how far the source itself was read.

Checked 2026-11-29. Confidence labels:

- READ: the relevant passage was extracted and read from the paper text (PDF or ar5iv).
- BIB: bibliographic record verified (Crossref / publisher), statement given from standard knowledge, paper text not read in this pass.
- SECONDARY: statement confirmed only through a later paper or review that I read.
- NOT VERIFIED: could not confirm.

Equation glyphs lost in PDF extraction are reconstructed from the surrounding proof and marked as such.

## 1. Factor graphs

- F. R. Kschischang, B. J. Frey, H.-A. Loeliger (2001). "Factor graphs and the sum-product algorithm." IEEE Trans. Inform. Theory 47(2), 498-519. DOI 10.1109/18.910572. [BIB]
  - Defines a factor graph as the bipartite graph of a factorization g(x_1..x_n) = prod_j f_j(X_j): one variable node per x_i, one factor node per f_j, an edge iff x_i is an argument of f_j.
  - States that the sum-product algorithm computes the marginals exactly when the factor graph is cycle-free (finite tree), and is iterative/approximate on graphs with cycles. Section and theorem numbers were not checked in this pass.

## 2. Markov random fields

- J. M. Hammersley, P. Clifford (1971). "Markov fields on finite graphs and lattices." Unpublished manuscript. [SECONDARY: Wikipedia, Clifford's historical account, NTNU lecture notes all describe it as unpublished and as assuming positivity p(x) > 0]
- J. Besag (1974). "Spatial interaction and the statistical analysis of lattice systems." J. Roy. Statist. Soc. B 36(2), 192-236 (Crossref lists 192-225 for the article without discussion). DOI 10.1111/j.2517-6161.1974.tb00999.x. [BIB]
  - Gives a short proof of the Hammersley-Clifford theorem under the positivity condition: a positive distribution is Markov w.r.t. a graph iff it factorizes over cliques. One secondary source says Besag's argument is cleanest in the binary case; I did not read the proof.
- G. R. Grimmett (1973). "A theorem about random fields." Bull. London Math. Soc. 5(1), 81-84. DOI 10.1112/blms/5.1.81. [SECONDARY] First published proof (inclusion-exclusion / Moebius inversion).
- Relevant direction for the project: "factorization implies local Markov" (the conditional of site s given the rest is proportional to the product of the factors containing s, since all other factors cancel in the ratio). This direction needs no positivity and is elementary; it is the easy half of Hammersley-Clifford. Positivity is needed only for the converse.

## 3. Gibbs sampling

- S. Geman, D. Geman (1984). "Stochastic relaxation, Gibbs distributions, and the Bayesian restoration of images." IEEE Trans. PAMI 6(6), 721-741. DOI 10.1109/TPAMI.1984.4767596. [READ: p. 731 and appendix]
  - Theorem A (Relaxation), eq. (12.2): "Assume that for each s in S, the sequence {n_t, t >= 1} contains s infinitely often. Then for every starting configuration eta in Omega and every omega in Omega, lim_{t->inf} P(X(t) = omega | X(0) = eta) = pi(omega)."
  - Setting: finite state space, pi a Gibbs distribution (hence strictly positive), one site updated per step from its local conditional. The visiting order is arbitrary (not necessarily periodic); the only hypothesis is that every site is visited infinitely often.
  - Theorem B is the annealing schedule; Theorem C is an ergodic theorem for time averages under a bounded-revisit-time assumption.
  - Note: Theorem A is a convergence statement. Invariance of pi under each single-site update (and hence under any sweep) is the elementary part and does not need positivity beyond well-defined conditionals.

## 4. Factorized Metropolis-Hastings

- R. Cornish, P. Vanetti, A. Bouchard-Cote, G. Deligiannidis, A. Doucet (2019). "Scalable Metropolis-Hastings for exact Bayesian inference with large datasets." ICML 2019, PMLR 97:1351-1360. arXiv:1901.09881. [READ: Sec. 2.1, 2.3, Supplement B, arXiv v3]
  - Assumes pi(theta) ∝ prod_{i=1}^m pi_i(theta) and q(theta,theta') ∝ prod_i q_i(theta,theta'), factors nonnegative, not necessarily integrable (q_i ≡ 1 or pi_i ≡ 1 allowed). So the proposal need not be symmetric; its asymmetry is distributed over the factors.
  - Eq. (2): alpha_FMH(theta,theta') := prod_{i=1}^m [ 1 ∧ pi_i(theta') q_i(theta',theta) / (pi_i(theta) q_i(theta,theta')) ].
  - "It is straightforward and well-known that P_FMH is pi-reversible" (proof: Supplement, Proposition B.2). "Factorised acceptance probabilities have appeared numerous times in the literature and date back at least to (Ceperley, 1995)."
  - Proposition B.1: alpha_FMH(theta,theta') = alpha_MH(theta,theta') * (alpha_FMH(theta,theta') ∨ alpha_FMH(theta',theta)).
  - Proposition 2.1 (= Corollary B.1): alpha_FMH <= alpha_MH for all theta, theta'; described as "straightforward to show and well-known". The text then says this "immediately entails that FMH produces ergodic averages of higher asymptotic variance than standard MH (Peskun, 1973; Tierney, 1998)".
  - Also notes P_FMH can fail to be geometrically ergodic when P_MH is (credited to Banterle et al. 2015). Theorem 2.1: the truncated variant TFMH inherits geometric ergodicity when delta := inf (alpha_FMH(theta,theta') ∨ alpha_FMH(theta',theta)) > 0 on the truncation region (eq. (7)).
  - Sec. 2.2: the product is realized by independent per-factor Bernoulli trials, accepting iff every trial succeeds.
- M. Banterle, C. Grazian, A. Lee, C. P. Robert (2019). "Accelerating Metropolis-Hastings algorithms by delayed acceptance." Foundations of Data Science 1(2), 103-128. DOI 10.3934/fods.2019005. arXiv:1503.00996. [READ via ar5iv of the preprint; numbering may differ in the journal version]
  - Assumes the MH ratio factorizes as r(x,y) = prod_{k=1}^d rho_k(x,y) with each factor satisfying rho_k(x,y) = rho_k(y,x)^{-1}. Acceptance probability prod_k min{rho_k(x,y), 1}, implemented by comparing successive uniforms u_k with rho_k.
  - Lemma 2: the delayed-acceptance chain is pi-reversible (it suffices that alpha~(x,y)/alpha~(y,x) = r(x,y)). No symmetry of the proposal is required beyond the per-factor balance condition.
  - Remark 2: alpha~(x,y) <= alpha(x,y) for all (x,y), so by Peskun ordering var(f,P) <= var(f,P~). Lemma 3 / Propositions 1-2 give reverse variance and spectral-gap comparisons under a lower bound on the factors; Proposition 3 gives an example losing geometric ergodicity.
  - Credits Fox & Nicholls (1997) and Christen & Fox (2005) for the idea.
- M. Michel, S. C. Kapfer, W. Krauth (2014). "Generalized event-chain Monte Carlo: Constructing rejection-free global-balance algorithms from infinitesimal steps." J. Chem. Phys. 140(5), 054116. DOI 10.1063/1.4863991. arXiv:1309.7748. [READ: Sec. II, arXiv v2]
  - Eq. (8): p^fact(a -> b) = prod_{pairs {i,j}} min(1, exp(-Delta E_ij)) = exp(-sum_{pairs} [Delta E_ij]^+). This appears to be the origin of the name "factorized Metropolis filter".
  - States it "also fulfills detailed balance by respecting the same flow symmetries as the standard Metropolis filter", via pi(a)/pi(b) = exp(sum [Delta E_ij]^+ - [-Delta E_ij]^+). The a-priori (proposal) probability is assumed symmetric.
  - States the two filters agree for hard spheres and for N = 2, differ for general interactions with N > 2, and that "the factorization increases the rate of rejections" (about 50% more for their soft-sphere example). No Peskun reference.
- J. A. Christen, C. Fox (2005). "Markov chain Monte Carlo using an approximation." J. Comput. Graph. Statist. 14(4), 795-810. DOI 10.1198/106186005X76983. [BIB; content SECONDARY via Banterle et al. and Cornish et al.] Two-stage delayed acceptance (surrogate first, exact second), i.e. the m = 2 case with a specific choice of factors.
- D. M. Ceperley (1995). "Path integrals in the theory of condensed helium." Rev. Mod. Phys. 67(2), 279-355. DOI 10.1103/RevModPhys.67.279. [BIB; content SECONDARY] Cited by Cornish et al. as the earliest known appearance (multilevel sampling). I did not read which equation.

Answer to the question. Detailed balance of the factorized acceptance for the product target is stated explicitly in Cornish et al. (Prop. B.2, any proposal that factorizes along with the target, including non-symmetric), Banterle et al. (Lemma 2, per-factor balance condition), and Michel et al. (eq. (8), symmetric proposal). The inequality alpha_FMH <= alpha_MH and the Peskun consequence are stated explicitly in Cornish et al. (Prop. 2.1) and Banterle et al. (Remark 2). All of this is existing mathematics and is described by those authors as well known.

## 5. Decentralized acceptance by factor owners

- Unanimous acceptance as an implementation of the product rule is in the sources above (Cornish et al. Sec. 2.2: independent Bernoulli trial per factor, accept iff all succeed; Banterle et al.: sequential tests with early rejection). Neither frames the factors as held by separate parties.
- W. Feng, Y. Sun, Y. Yin (2020; PODC 2017). "What can be sampled locally?" Distributed Computing 33(3-4), 227-253. DOI 10.1007/s00446-018-0332-8. arXiv:1702.00142. [READ via ar5iv: Sec. 4]
  - LocalMetropolis in the LOCAL model of distributed computing for a pairwise MRF: every vertex proposes a spin independently; every edge flips an independent biased coin (HEADS probability a product of normalized edge activities involving current and proposed spins of its endpoints); a vertex accepts its proposal iff all incident edges pass.
  - Theorem 4.1: the chain is reversible with stationary distribution the Gibbs distribution mu. This is the closest prior work to "each factor decides locally, accept iff all incident factors accept", in a message-passing setting. Its filter differs from the plain product of min(1, ratio) because all vertices move simultaneously.
  - Related: W. Feng, T. P. Hayes, Y. Yin, "Distributed Metropolis sampler with optimal parallelism", arXiv:1904.00943. [abstract only]
- Symbol emergence literature.
  - T. Taniguchi, Y. Yoshida, Y. Matsui, N. Le Hoang, A. Taniguchi, Y. Hagiwara (2023). "Emergent communication through Metropolis-Hastings naming game with deep generative models." Advanced Robotics 37(19), 1266-1282. DOI 10.1080/01691864.2023.2260856. arXiv:2205.12392. [BIB] Two agents; the listener alone accepts.
  - J. Inukai, T. Taniguchi, A. Taniguchi, Y. Hagiwara (2023). "Recursive Metropolis-Hastings naming game: symbol emergence in a multi-agent system based on probabilistic generative models." Frontiers in Artificial Intelligence 6:1229127. DOI 10.3389/frai.2023.1229127. arXiv:2305.19761. [READ via ar5iv]
    - N agents are handled by recursion, not unanimity. The acceptance is always a single listener's r = min(1, P(x^Li | theta^Li, w*) / P(x^Li | theta^Li, w^Li)) (Algorithm 1, MH-receiving). RMH-communication(A^{1:n}, A^{n+1}) uses the output of the (n-1)-agent game as the proposal for agent n+1.
    - Theorem 1 (induction on n): converges to an MCMC sampler of P(w_d | x_d^{1:n}, theta^{1:n}) as the inner iteration count T -> infinity; with finite T (in practice T = 1, "one-sample approximation") it is approximate.
  - 2024-2026 multi-agent MHNG follow-ups: three web searches returned nothing beyond the 2023 papers. NOT VERIFIED that none exists; I found no MHNG paper using a unanimous (product) acceptance rule.
- Other distributed-MCMC work found (arXiv:2107.07211 decentralized HMC, arXiv:2401.15838 ADMM-based, arXiv:2210.06620 importance sampling over shards) approximates or avoids the global accept step; none uses per-owner unanimous acceptance. [abstract/snippet only]

Assessment. The mathematics (product acceptance, reversibility, domination by MH) is known. A formulation as a protocol among factor owners holding private likelihood factors was not found in two searches; this is absence of evidence from a short search, not a novelty claim.

## 6. Distributed fusion and double counting

- M. E. Liggins II, C.-Y. Chong, I. Kadar, M. G. Alford, V. Vannicola, S. Thomopoulos (1997). "Distributed fusion architectures and algorithms for target tracking." Proc. IEEE 85(1), 95-107. [READ: Sec. III-IV; equation glyphs were images, the prose around them was read]
  - Assumes measurements conditionally independent given the state x. Eq. (2), the "basic fusion equation" (reconstructed from the prose): p(x | Z_1 ∪ Z_2) = C^{-1} p(x | Z_1) p(x | Z_2) / p(x | Z_1 ∩ Z_2). Quote: each estimate contains the common information, "which has to be removed (divided) from the product of the two estimates to avoid any double-counting. This equation can be viewed as the distributed version of Bayes rule."
  - Information graph: a common predecessor of two nodes carries their common information. For hierarchical architectures (with or without feedback) there is a single common ancestor and the fusion equations (8), (9) are simple. For cyclic communication (Fig. 6) "determining the common information can be quite complicated"; the general formula is a product over predecessor nodes with integer exponents (multiply to add, divide to remove).
  - "the processing history (or pedigree) also needs to be communicated in addition to the estimate" to build the optimal fused estimate in arbitrary architectures. Optimality relies on conditional independence; it holds for static states and fails in general with process noise unless more is communicated.
  - Earlier source for the information graph: C.-Y. Chong, S. Mori, K.-C. Chang, "Distributed multitarget multisensor tracking", in Bar-Shalom (ed.), Multitarget-Multisensor Tracking: Advanced Applications, Artech House, 1990. [NOT VERIFIED directly]
- S. Grime, H. F. Durrant-Whyte (1994). "Data fusion in decentralized sensor networks." Control Engineering Practice 2(5), 849-863. DOI 10.1016/0967-0661(94)90349-2. [BIB; content SECONDARY]
  - Introduces the channel filter: each link keeps the estimate conditioned on the common information of its two endpoints and subtracts it at fusion. In information form (Dagan & Ahmed eq. (17)): zeta_f = zeta_i + zeta_j - zeta_c, Lambda_f = Lambda_i + Lambda_j - Lambda_c.
- O. Dagan, N. R. Ahmed (2023). "Exact and approximate heterogeneous Bayesian decentralized data fusion." IEEE Trans. Robotics 39(2). arXiv:2101.11116. [READ: Sec. I-II]
  - "the CF algorithm requires the communication graph to be undirected and acyclic, to ensure that information in the network do not 'circle' back to its sender". Exact methods are pedigree tracking or the channel filter; approximate ones are CI and the geometric mean density. Uses the term "rumor propagation" for double counting.
- S. J. Julier, J. K. Uhlmann (1997). "A non-divergent estimation algorithm in the presence of unknown correlations." Proc. American Control Conference, vol. 4, 2369-2373. DOI 10.1109/ACC.1997.609105. [BIB] Covariance intersection: P^{-1} = w A^{-1} + (1-w) B^{-1}, consistent for any unknown cross-correlation.
- T. Bailey, S. Julier, G. Agamennoni (2012). "On conservative fusion of information with unknown non-Gaussian dependence." Proc. FUSION 2012, 1876-1883. [BIB + abstract] Geometric mean density p_1^w p_2^{1-w} / Z as the non-Gaussian generalization of CI; discusses conservativeness in terms of counting common information. Full text not read.

Answer. The exact rule p_1 p_2 / p_common under conditional independence, its exactness when the communication graph is a tree (single path, common information trackable per link), and its failure with cycles unless pedigree/provenance is carried, are all standard. Provenance-aware fusion corresponds to the "pedigree" approach of Liggins et al.

## 7. HMM filtering and smoothing

- L. E. Baum, T. Petrie, G. Soules, N. Weiss (1970). "A maximization technique occurring in the statistical analysis of probabilistic functions of Markov chains." Ann. Math. Statist. 41(1), 164-171. DOI 10.1214/aoms/1177697196. [BIB]
- L. R. Rabiner (1989). "A tutorial on hidden Markov models and selected applications in speech recognition." Proc. IEEE 77(2), 257-286. DOI 10.1109/5.18626. [BIB; equation numbers from memory, not re-read]
  - Forward variable alpha_t(i) = P(O_1..O_t, q_t = i | lambda) with induction alpha_{t+1}(j) = [sum_i alpha_t(i) a_ij] b_j(O_{t+1}) (eqs. (18)-(21)); backward variable beta_t(i) (eqs. (23)-(25)); gamma_t(i) = alpha_t(i) beta_t(i) / P(O | lambda) (eq. (27)).
  - Standard statements: filter P(q_t = i | O_1..O_t) = alpha_t(i) / sum_j alpha_t(j); likelihood = sum_i alpha_t(i) beta_t(i) for every t; smoothing marginal ∝ alpha_t(i) beta_t(i).

## 8. Perturbation of Markov chains

- A. Yu. Mitrophanov (2005). "Sensitivity and convergence of uniformly ergodic Markov chains." J. Appl. Probab. 42(4), 1003-1014. DOI 10.1239/jap/1134587812. [READ: Sec. 2-3]
  - Norm: ||q|| = |q|(S), "twice the quantity sup_G |q(G)|"; operator norm ||A|| = sup_x ||A(x,.)|| (eq. (2.1)). All bounds below are homogeneous, so they hold verbatim in the sup_A total variation convention if both sides use it.
  - Uniform ergodicity (2.2): ||e_x P^n - pi|| <= C rho^n for all x, n. Ergodicity coefficient (2.3): tau(A) = sup_{||q||=1, q(S)=0} ||qA|| = (1/2) sup_{x,y} ||(e_x - e_y) A||, submultiplicative (2.4).
  - Notation: z_n = p~_n - p_n, E = P~ - P.
  - Eq. (3.3), in the proof of Theorem 3.1: ||z_n|| <= ||z_0|| tau(P^n) + ||E|| sum_{i=0}^{n-1} tau(P^i).
  - Theorem 3.1 (eq. (3.1)): ||z_n|| <= ||z_0|| + n ||E|| for n <= n^, and ||z_n|| <= C rho^n ||z_0|| + ( n^ + C (rho^{n^} - rho^n)/(1 - rho) ) ||E|| for n >= n^ + 1, with n^ = ceil(log_rho C^{-1}) (the ceiling bracket was lost in extraction; Alquier et al. write lambda = ceil(log(1/C)/log rho)).
  - Corollary 3.1: sup_n ||z_n|| <= ||z_0|| + ( n^ + C rho^{n^}/(1-rho) ) ||E|| (3.7); if P~ has an invariant measure pi~, ||pi~ - pi|| <= ( n^ + C rho^{n^}/(1-rho) ) ||E|| (3.8).
  - Proof of Theorem 3.2, case tau_1 := tau(P) < 1: sup_n ||z_n|| <= tau_1 ||z_0|| + ||E|| / (1 - tau_1), and ||pi~ - pi|| <= ||E|| / (1 - tau_1). Theorem 3.2 itself states the m-skeleton versions (3.9)-(3.11).
  - So the form asked about, with rho a one-step contraction coefficient (tau(P) <= rho), follows directly from (3.3) and tau(P^i) <= rho^i: ||z_n|| <= rho^n ||z_0|| + ||E|| (1 - rho^n)/(1 - rho). Mitrophanov does not print this exact line; he prints (3.3) and the two consequences above. With general (C, rho) from (2.2) the constants are those of (3.1), not eta/(1-rho).
- J. E. Johndrow, J. C. Mattingly, S. Mukherjee, D. Dunson (2015). "Optimal approximating Markov chains for Bayesian inference." arXiv:1508.03387 (v3, 2017; no journal reference on arXiv). [READ: Sec. 2, v3]
  - Assumption 2.1 (Doeblin): sup_{x,y} ||P(x,.) - P(y,.)||_TV < 1 - alpha. Assumption 2.2: sup_x ||P_eps(x,.) - P(x,.)||_TV < eps, with 0 < eps < alpha. TV here is the sup_A convention (values in [0,1]).
  - Theorem 2.3: if eps < alpha/2 then ||mu - mu_eps||_TV <= eps/alpha. With rho = 1 - alpha this is exactly eta/(1 - rho).
  - Eq. (3) in the proof of Theorem 2.4: ||nu P_eps^n - nu* P^n||_TV <= (1-alpha)^n ||nu* - nu||_TV + eps (1 - (1-alpha)^n)/alpha. With nu* = mu this is exactly TV(nu Q^n, pi) <= rho^n TV(nu, pi) + eta (1 - rho^n)/(1 - rho).
  - Theorem 2.4 (eq. (2)) is the time-averaged version: ||mu - (1/n) sum_{k<n} nu P_eps^k||_TV <= (1-(1-alpha)^n) ||mu - nu||_TV/(n alpha) + eps/alpha - eps (1-(1-alpha)^n)/(n alpha^2). The paper says this bound is sharp (citing Johndrow & Mattingly).
- P. Alquier, N. Friel, R. Everitt, A. Boland (2016). "Noisy Monte Carlo: convergence of Markov chains with approximate transition kernels." Statistics and Computing 26(1-2), 29-47. DOI 10.1007/s11222-014-9521-x. arXiv:1403.5496. [READ via ar5iv]
  - Theorem 2.1, attributed to Mitrophanov (2005) Corollary 3.1: under (H1) sup_{theta_0} ||delta_{theta_0} P^n - pi|| <= C rho^n, for all n and theta_0, ||delta_{theta_0} P^n - delta_{theta_0} P^^n|| <= ( lambda + C rho^lambda/(1-rho) ) ||P - P^||, lambda = ceil(log(1/C)/log rho), ||P - P^|| = sup_theta ||delta_theta P - delta_theta P^||.
  - Corollary 2.3 applies it to MH with a noisy acceptance ratio. No explicit stationary-distribution bound is stated there.

Answer. Both displayed bounds are in the literature with exactly those constants in Johndrow et al. (eq. (3) and Theorem 2.3, rho = 1 - alpha, Dobrushin/Doeblin one-step contraction). Mitrophanov gives the general (C, rho) versions and the tau_1 versions.

## 9. Existing Lean 4 formalizations (GitHub search, 2026-11-29)

"sorry" counts are word matches in the named files, or GitHub code-search totals for the repository; none of the repositories was built or fully audited.

- facebookresearch/atlas-lean ("Large scale formalized mathematics", 350 stars, pushed 2026-11-28). Licence: GitHub reports "Other"; LICENSE is Apache-2.0 text preceded by a line saying the codebase is not intended for training, fine-tuning, distilling, evaluating or developing ML models. Files read, each with 0 `sorry`:
  - CSLibExt/MachineLearning/Sequence/ForwardBackward.lean (327 lines): `stateMarg_eq` (joint weight = forward * backward), `likelihood_eq_sum_forward_mul_backward`, `smoothed_eq`, `sum_smoothed`, over a semiring/semifield; cites Rabiner 1989. Also HiddenMarkov.lean, HiddenMarkovFilter.lean (`posterior_prediction_match`, measure-theoretic filter posterior), BaumWelch*.lean, PosteriorDecoding.lean.
  - CSLibExt/MachineLearning/Sampling/GibbsSampling.lean (197 lines): `gibbs_detailedBalance`, `isReversible_gibbsKernel`, `invariant_gibbsKernel`, `invariant_gibbsSweep` (any list of sites), for a strictly positive PMF on ι → S. Invariance only, no convergence theorem seen.
  - CSLibExt/MachineLearning/GraphicalModels/BeliefPropagation.lean (329 lines): `marginal_eq_belief` (exact marginals on tree models), max-product decoding. MarkovRandomField.lean (462 lines): `globalMarkov_of_gibbsFactorization`, `localMarkov_of_globalMarkov`, `pairwiseMarkov_of_localMarkov`; a HammersleyClifford test file and blueprint entries exist. No file named for general factor graphs was found.
  - MathlibExt/InformationTheory/DobrushinContraction.lean (213 lines): `dobrushinCoeff`, `totalVariationDist_comp_le` (TV contraction under a Markov kernel). No perturbation bound (Mitrophanov-type) was found by code search.
- xukai92/mcmc-lean (MIT, pushed 2026-09-29): formal/Mcmc/Finite/Gibbs.lean has `randomScan_stationary`, `systematicScan_stationary` for two-block finite Gibbs; also particle Gibbs. Code-search total for `sorry`: 0.
- brianyu43/lean-metro (MIT, pushed 2026-08-31): finite-state MH detailed balance and Peskun ordering of asymptotic variance. Code-search `sorry`: 0. Relevant to topic 4 (Peskun), no factorized acceptance seen in the README.
- ywatanabex/gaussian-bp-jacobi-lean (MIT, pushed 2026-11-22): Gaussian belief propagation on trees. Code-search `sorry`: 0.
- YaelDillies/gibbs-measure (Apache-2.0, pushed 2026-11-20): Gibbs measures / specifications (DLR), not Gibbs sampling. Code-search `sorry`: 5.
- snu-causality-lab/open-causal-science (no licence file detected): Papers/Tian2004/FactorGraph.lean (104 lines, 0 `sorry`) is a reachability construction for causal identification, not sum-product; Papers/Grimmett1973/CliqueFactorization.lean exists (not read).
- chirprush/lean-markov-chains (MIT): finite Markov chain basics. Code-search `sorry`: 0.
- mathlib4: code search for "hidden Markov" hit only docs/references.bib; no hit for a Gibbs sampler. I did not browse the mathlib docs site.
- Markov chain perturbation bounds: no repository or file found (searches "Mitrophanov", "perturbed kernel stationary totalVariation", "markov chain perturbation lean4").

## Summary of what is existing mathematics

1. Product acceptance prod_i min(1, r_i), its reversibility for the product target, and alpha_FMH <= alpha_MH with the Peskun consequence: known (Cornish et al. 2019; Banterle et al. 2019; Michel et al. 2014).
2. Unanimous per-factor Bernoulli acceptance as an implementation: known (Cornish et al.; LocalMetropolis for the distributed-computing setting).
3. N-agent MHNG in the published literature is recursive/sequential (Inukai et al. 2023), not unanimous.
4. Fusion p_1 p_2 / p_common, exactness on trees, pedigree for general graphs: known (Chong et al.; Liggins et al. 1997; Grime & Durrant-Whyte 1994).
5. Forward-backward identities: known, and already formalized in Lean (atlas-lean).
6. Gibbs invariance for arbitrary sweeps: known, and already formalized in Lean (atlas-lean, mcmc-lean); Geman-Geman convergence (Theorem A) was not found formalized.
7. Perturbation bounds rho^n TV + eta (1-rho^n)/(1-rho) and eta/(1-rho): known with exactly these constants (Johndrow et al. 2015; Mitrophanov 2005 in tau_1 form). No Lean formalization found.
