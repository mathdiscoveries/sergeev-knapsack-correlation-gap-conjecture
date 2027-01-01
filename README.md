# Sergeev’s knapsack correlation gap conjecture

A Lean 4 formalization. All 11 statements in `Challenge.lean` are proved, without extra hypotheses.

Let c = (1 − e⁻²)/2, about 0.4323.

**Knapsack testing.** Items i = 1, …, n have independent random bits Xᵢ with P(Xᵢ = 1) = pᵢ and sizes aᵢ, all in (0,1]. An
adaptive tree tests items one after another, and each choice may depend on the earlier outcomes. A test of item i
needs the free capacity aᵢ before the outcome is known, and uses it if the outcome is 1. The capacity at the start is 1.
If x lies in [0,1]ⁿ and Σ aᵢpᵢxᵢ ≤ 1, then one random tree, drawn independently of the bits, tests every item i with
probability at least c·xᵢ.

**The offline knapsack.** Let the sizes lie in [0,1], let the values vᵢ be nonnegative, and let z in [0,1]ⁿ satisfy
Σ aᵢzᵢ ≤ 1. The random set R contains each item i independently with probability zᵢ. The expected largest value of a
subset of R of total size at most 1 is at least c Σ vᵢzᵢ. For positive values this says that the correlation gap is at least
c at every point of the fractional knapsack polytope, which is Conjecture 4.2 of Ivan Sergeev
([arXiv:2404.00041](https://arxiv.org/abs/2404.00041)).

**The constant is sharp** in both models, also for equal sizes and equal probabilities.

**Split budgets.** An S-split tree has at most S internal nodes in the entire tree, tests no item twice on a path, and has
no capacity constraint. It predicts f = Σ wᵢXᵢ, where all pᵢ lie strictly between 0 and 1. Let h be the entropy of a bit in
base two and L = log₂(S + 1). The entropy linear program maximizes Σ wᵢ²pᵢ(1 − pᵢ)xᵢ over the points x of [0,1]ⁿ with Σ xᵢ ≤ S and
Σ h(pᵢ)xᵢ ≤ L. For all large S and every feasible x, one random S-split tree tests every item i with probability at
least xᵢ(1 − 32 log₂L/L)(c − 2/L²) ≥ xᵢ(c − 16 log₂L/L). Let c_S be the infimum, over all n, p and w with positive
optimum, of the largest explained variance of an S-split tree divided by the optimum of the program. Then
|c_S − c| = O(log log S / log S).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## What is proved

| Theorem in `Challenge.lean` | Content | Proof in `AdaptiveDecisionTreesProveSergeevSharpKnapsack/` |
|---|---|---|
| `sharp_testing_offline_and_split_rate` | the whole result: knapsack testing, the offline bound with Conjecture 4.2, the sharpness of c in both models, the split budget, and the rate for c_S | `Main.lean` |
| `knapsack_testing` | if Σ aᵢpᵢxᵢ ≤ 1, one distribution on adaptive trees tests every item i with probability at least c·xᵢ | `Knapsack.lean` |
| `knapsack_testing_sharp` | no larger constant works, even for equal sizes, equal means and all xᵢ = 1 | `Sharpness.lean` |
| `offline_knapsack` | E V(R) ≥ c Σ vᵢzᵢ for every point z of the fractional knapsack polytope and all vᵢ ≥ 0 | `Offline.lean` |
| `offline_knapsack_sharp` | no larger constant works, even for unit values, equal sizes and equal probabilities | `Sharpness.lean` |
| `sergeev_conjecture` | Sergeev’s Conjecture 4.2: the correlation gap is at least c at every point z, for positive values | `Offline.lean` |
| `split_testing` | for S ≥ S₀ and every feasible point x of the entropy linear program, one distribution on S-split trees tests every i with probability at least xᵢ(1 − 32 log₂L/L)(c − 2/L²) ≥ xᵢ(c − 16 log₂L/L) | `SplitBudget.lean` |
| `splitRatio_rate` | \|c_S − c\| ≤ C log₂log₂S / log₂S for all S ≥ S₀ | `Rate.lean` |
| `maxima_attained` | the suprema in the definitions are maxima, and for S ≥ 1 c_S is the greatest lower bound of a nonempty set | `Maxima.lean` |
| `testProb_eq_probability` | `testProb` is the probability that a random tree, independent of the bits, tests an item | `Setting.lean` |
| `explainedVariance_eq_variance` | `explainedVariance` is Var f − E Var(f given the leaf) | `Setting.lean` |

## How the proof goes

* **Prices.** By linear programming duality it is enough to find, for every choice of nonnegative prices of the items, one
  tree whose expected total price of the tested items is at least c times the target.
* **A chain and blocks.** The tree starts with a chain of tests at full capacity. A success of item i leads to
  a block of tests of items of size at most 1/2 within the remaining capacity 1 - a_i. The chain can also end before any
  success, even before the first test, and then continues with such a block at full capacity. In the written proof random
  clocks cause these earlier exits, and some of them leave only the capacity 1 - a_i, as if item i had succeeded. The bound in
  `Game.chain_value` counts the tests in the chain, the blocks after exits before the time 1, and the block at the time 1.
  Items of size above 1/2 are tested only in the chain. Within a block the items of
  size in (1/3, 1/2] are tested until one or two successes, and the smaller ones while the mean consumption is under control.
* **One inequality for each item.** A differential inequality in the probabilities with which items take part gives a
  lower bound for the value of the chain. What remains is an inequality in the size of one item, its success probability and
  the total loads of the two classes of small items.
* **A finite cover.** The kernel checks this inequality on 779 cells that cover all pairs of loads. The
  checker works with natural numbers and is proved correct.
* **Applications.** The items that are tested with the outcome 1 form a feasible subset, which gives the offline theorem. For a
  split budget let D = L − 32 log₂L, which is positive for large S. If q is the probability of the less probable outcome of
  an item, the size of the item is min(1, log₂(1/q)/D), as in (13) of `sources/proof.md` (`bitSize` in `Counting.lean`). The number of
  splits then follows from the information along the paths, outside two unlikely events.
* **Upper bounds.** Many equal items of size just above 1/2 show that c is sharp. Many equal items with a small mean give the
  upper bound for c_S.

No external result is assumed. The proofs use theorems from Mathlib. `sources/lean-proof.md` compares the Lean proof with
the written one step by step. Section 7 of `sources/proof.md` reports exact computations for small trees. They are not
part of the proof and are not formalized.

## Files

* `Challenge.lean`: the definitions and the 11 statements, importing only Mathlib.
* `Solution.lean`: imports the library, to be compared with `Challenge.lean`.
* `AdaptiveDecisionTreesProveSergeevSharpKnapsack/`: the library. `Defs.lean` has the definitions.
* `AdaptiveDecisionTreesProveSergeevSharpKnapsack/Sanity.lean`: tests of the definitions, and values that satisfy the
  hypotheses of the theorems.
* `AdaptiveDecisionTreesProveSergeevSharpKnapsack/Verify.lean`: prints the axioms of each declaration explicitly listed in
  that file, among them the 11 proved library theorems that correspond to the statements in `Challenge.lean`.
* `sources/`: the statement, the written proof with its program, the search log, the claims, and an account of how the
  Lean proof differs from the written one.

## Corrections to the search log

`sources/litsearch.md` is kept as it was written. Two of its entries need a correction.

* **Restatement A.** The word “Equivalently” is wrong there. The testing guarantee implies the offline guarantee: take
  pᵢ = zᵢ and xᵢ = 1, and treat zero sizes and zero probabilities by a limit. In the other direction, a factor for the offline
  problem need not hold for testing. The quotient CG(a,v,z) has no meaning where
  v·z = 0. The bound to read is E V(R) ≥ c Σ vᵢzᵢ, without a division, as in `offline_knapsack`. It holds there as well.
* **Candidate C8.** The word “only” is wrong there. For a knapsack with arbitrary sizes, Lemma 4.15 of Chekuri, Vondrák, and
  Zenklusen ([arXiv:1105.4593](https://arxiv.org/abs/1105.4593)) gives a monotone (b, 1 − 2b)-balanced scheme for every b with
  0 < b < 1/2. Corollary 4.16 gives the reduction to a residual instance with (1 − ε, 1 − ε)-balanced schemes.

## Build

Lean and Mathlib are both at `v4.35.0`.

```
lake exe cache get
lake build
lake build AdaptiveDecisionTreesProveSergeevSharpKnapsack.Verify
```

The proved theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`. The only uses of `sorry` are the
statements in `Challenge.lean`.

## Author and license

Tyler B. Hughes. Apache License 2.0, see `LICENSE`. Archive page: [sergeev-knapsack-correlation-gap-conjecture](https://mathdiscoveries.org/results/sergeev-knapsack-correlation-gap-conjecture)

## Prior Work and Antecedents

- **Sergeev** (2024), *"On contention resolution for the hypergraph matching, knapsack, and k-column sparse packing problems"* ([arXiv:2404.00041](https://arxiv.org/abs/2404.00041)). Conjecture 4.2 (p. 24) states the lower bound (1-e^-2)/2 for the correlation gap of the fractional knapsack for all item sizes. sergeev_conjecture proves it. Theorem 4.1 (p. 20) proves the uniform lower bound (1-e^-2)/2, the same for every k, when all sizes lie in one interval (1/(k+1), 1/k]. The value F(k, k+1), which depends on k, is the limit of the correlation gap in Example 4.1 (p. 20). As a lower bound it is derived there only from Conjecture 4.1 (p. 24). offline_knapsack extends the uniform guarantee of Theorem 4.1 to arbitrary sizes, by another proof, and says nothing about F(k, k+1). Example 4.1 with k = 1 has many equal items of size just above 1/2. offline_knapsack_sharp and knapsack_testing_sharp adapt this family. Sergeev proves the bound for sizes above 1/2 and gives the larger factor 4/9 for sizes at most 1/2.
- **Jiang, Ma, and Zhang** (2021), *"Tight Guarantees for Multi-unit Prophet Inequalities and Online Stochastic Knapsack"* ([arXiv:2107.02058](https://arxiv.org/abs/2107.02058)). Proposition 3 shows that no online algorithm for a single knapsack with unit density has a guarantee better than (1-e^-2)/2 against its linear program. Its proof uses equal items of size just above 1/2, of which at most one can be served. knapsack_testing_sharp adapts this argument to adaptive testing.
- **Hughes** (2026), *"Constant-factor size-limited decision trees for additive Bernoulli models via an entropy-budget linear program"* (`mathdisc:entropy-budget-lp-integrality-and-mass-first-tre-prove`). An earlier result of ours, which has no public address yet. The id names it, and the location is the page of the present result. It has the same split trees and the same entropy linear program, and proves that c_S tends to (1-e^-2)/2, without a rate, and c_S >= (1-e^-2)/(3-e^-2) for every S >= 1. splitRatio_rate gives a rate for this limit. Its upper bound adapts the instance with equal items of that work.
- **Barman, Fawzi, Ghoshal, and Gürpınar** (2019), *"Tight Approximation Bounds for Maximum Multi-Coverage"* ([arXiv:1905.00640](https://arxiv.org/abs/1905.00640)). Lemma 2.6 bounds the weighted number of the first l successes, in the order of decreasing weight, by 1 - l^l e^(-l)/l! times the value of a linear program. Game.one_success and Game.two_successes adapt this result for l = 1 and l = 2 only. By their own induction they bound the value of a testing game, with a further term for the value of what follows. Their factors depend on a general bound for the sum of the success probabilities. If this bound is l, they are the factors of Lemma 2.6.
- **Agarwal, Ben-David, and Blais** (2026), *"The Information Complexity of Decision Trees"* ([arXiv:2609.12164](https://arxiv.org/abs/2609.12164)). Proposition 2.15 states that the information cost of a deterministic decision tree equals the expected surprisal of its leaves. The written proof derives this for independent bits and bounds the sum of h(p_i) times the testing probabilities by the logarithm of the number of leaves. treeValue_entropy_le proves the same bound by induction over the tree, without the identity.
- **Böcherer** (2013), *"Rooted Trees with Probabilities Revisited"* ([arXiv:1302.0753](https://arxiv.org/abs/1302.0753)). Proposition 3 states that the entropy of the leaf of a rooted tree with probabilities is the sum over the branching nodes of the probability of the node times the entropy of its branching. The written proof uses this for independent bits. treeValue_entropy_le proves the resulting bound by induction over the tree, without the identity.
- **Chekuri, Vondrák, and Zenklusen** (2011), *"Submodular Function Maximization via the Multilinear Relaxation and Contention Resolution Schemes"* ([arXiv:1105.4593](https://arxiv.org/abs/1105.4593)). Relates contention resolution schemes to the correlation gap. For matroids it gives the balance 1-(1-1/n)^n, and for a knapsack with arbitrary sizes a monotone (b, 1-2b)-balanced scheme for every b in (0, 1/2). For knapsack constraints it also gives (1-eps, 1-eps)-balanced schemes for a residual instance, after a bounded number of elements is fixed and the remaining large ones are removed.
- **Adamczyk and Włodarczyk** (2018), *"Random Order Contention Resolution Schemes"* ([arXiv:1804.02584](https://arxiv.org/abs/1804.02584)). Gives a random-order scheme with balance 1/3 for a knapsack with item sizes at most 1/2.
- **Lee and Singla** (2018), *"Optimal Online Contention Resolution Schemes via Ex-Ante Prophet Inequalities"* ([arXiv:1806.09251](https://arxiv.org/abs/1806.09251)). Gives online schemes with balance 1/2 for matroids. This covers knapsacks whose items all have the size 1/k.
- **Goemans and Pan** (2026), *"A Better-Than-3 Approximation Algorithm for Demand Matching via Knapsack Intersection LP and Contention Resolution"* ([arXiv:2609.17932](https://arxiv.org/abs/2609.17932)). For every q in [0,1] it gives a scheme with balance 1/(1+q) for the points of q times the convex hull of the feasible subsets. For the full hull, where q = 1, the balance is 1/2. The fractional knapsack polytope of the present theorems contains this hull and can be strictly larger.
- **Ma, MacRury, and Stein** (2025), *"Forward-backward Contention Resolution Schemes for Fair Rationing"* ([arXiv:2502.09521](https://arxiv.org/abs/2502.09521)). Studies schemes that see the items in a known order or in its reverse. For knapsack constraints the balance is 1/3.
- **Bhawalkar, Mertzanidis, Mohan, and Psomas** (2024), *"Mechanism Design via the Interim Relaxation"* ([arXiv:2407.12699](https://arxiv.org/abs/2407.12699)). Gives two-level online schemes with selectability 1/10 for knapsack constraints and 1/9 for multi-choice knapsack constraints.
- **Gupta and Nagarajan** (2013), *"A Stochastic Probing Problem with Applications"* ([arXiv:1302.5913](https://arxiv.org/abs/1302.5913)). Approximates the total reward of adaptive probing under constraints on the probed and on the chosen items. For the weighted problem it takes a (b, c_out)-balanced scheme for the constraint on the probed items and a monotone ordered (b, c_in)-balanced scheme for the constraint on the chosen items. Its rounding of a feasible point x of a linear program then chooses each item e with probability at least b(c_out+c_in-1)x_e. This factor depends on the two schemes. knapsack_testing instead bounds the probability of a test, with the sharp factor (1-e^-2)/2, for a knapsack in which each test needs free capacity in advance.
- **Yoshinaga and Kawase** (2023), *"Size-stochastic Knapsack Online Contention Resolution Schemes"* ([arXiv:2305.08622](https://arxiv.org/abs/2305.08622)). Online schemes for a knapsack with random sizes. The abstract gives the acceptance probability 1/3 under a hard capacity constraint. Only the abstract was read.
- **Feldman, Kehne, Levin, and Sarkar** (2026), *"Dynamic Contention Resolution Schemes"* ([arXiv:2609.21993](https://arxiv.org/abs/2609.21993)). Schemes that change few choices when the active set changes. The abstract gives a constant balance for knapsack constraints, without a value. Only the abstract was read.
- **Zhang, Li, and Huh** (2026), *"Multi-Capacity Online Assortment Optimization with Consecutive Stays under Markov Chain Choice"* ([arXiv:2610.27661](https://arxiv.org/abs/2610.27661)). Online assortment optimization with guarantees against a linear program. It cites the work of Sergeev as background.
- **Dean, Goemans, and Vondrák** (2008), *"Approximating the Stochastic Knapsack Problem: The Benefit of Adaptivity"* ([doi:10.1287/moor.1080.0330](https://doi.org/10.1287/moor.1080.0330)). Compares adaptive and nonadaptive policies for a knapsack whose items have random sizes that are seen only after an item is placed. It bounds the total value, and an item may be placed whenever some capacity is left. A preliminary version appeared at FOCS 2004, doi 10.1109/FOCS.2004.15.
- **Barak and Talgam-Cohen** (2026), *"Stochastic Knapsack: Semi-Adaptivity Gaps and Improved Approximation"* ([arXiv:2602.24042](https://arxiv.org/abs/2602.24042)). Compares the total value of policies for the stochastic knapsack with few adaptive queries and with full adaptivity.
- **Hellerstein, Kletenik, and Lin** (2015), *"Discrete Stochastic Submodular Maximization: Adaptive vs. Non-Adaptive vs. Offline"* ([arXiv:1504.02146](https://arxiv.org/abs/1504.02146)). Compares adaptive, nonadaptive and offline choices under a cardinality constraint, with a factor that depends on the smallest probability of an outcome.
- **Deshpande, Hellerstein, and Kletenik** (2013), *"Approximation Algorithms for Stochastic Boolean Function Evaluation and Stochastic Submodular Set Cover"* ([arXiv:1303.0726](https://arxiv.org/abs/1303.0726)). Approximates the least expected cost of evaluating a linear threshold function of independent bits.
- **Drmota, Reznik, Savari, and Szpankowski** (2006), *"Precise Asymptotic Analysis of the Tunstall Code"* ([doi:10.1109/ISIT.2006.261984](https://doi.org/10.1109/ISIT.2006.261984)). Studies parsing trees for a source with independent symbols, grown at a leaf of highest probability. Only the abstract was read.
- **Baer** (2008), *"Efficient Implementation of the Generalized Tunstall Code Generation Algorithm"* ([arXiv:0809.0949](https://arxiv.org/abs/0809.0949)). Gives fast algorithms for Tunstall codes, also for sources whose symbols are not identically distributed. Only the abstract was read.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
