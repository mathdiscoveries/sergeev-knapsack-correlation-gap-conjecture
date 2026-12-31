# How the Lean proof works

The Lean proof keeps the plan of `proof.md`: one chain, two kinds of blocks, one inequality for each item, a finite
cover of the load triangle, and the same two applications. The random procedures are organised differently. Lean fixes
nonnegative prices `g i` and shows that some tree earns at least `c` times the sum of the target prices. Linear
programming duality then gives one distribution on trees that is good for all items (`exists_testProb_ge`). With fixed
prices, averages over random choices become inequalities between the values of best trees. No random priorities,
private times or clocks occur. The table in Section 7 goes through the written proof and names the Lean theorem for each
step.

All names are in the namespace `AdaptiveTesting`. Here c = (1 - e^-2)/2, k and μ are the functions of `proof.md`, `kap`
and `mu` in Lean, and L = log2(S + 1).

## 1. The game (`Mix.lean`, `Duality.lean`, `Kappa.lean`, `Game.lean`)

`Game` lists what the construction needs: success probabilities `p`, sizes `a`, nominal loads `d` with
`a i p i ≤ d i` and total at most 1, gains `G`, and two value functions. `B J r` is the value of a block that may use
the items `J` within the capacity `r`, and `A J C` is the value of a chain that may test the items of `C`. The fields
`step`, `step_medium`, `stop` and `chain` are inequalities of a dynamic program. A test of a tiny item in a block may
consume one of three amounts, with mean at most `d i`. `mix` is the mean over independent choices for the items, and
`hasDerivAt_mix` is its derivative in the probabilities.

## 2. The blocks (`Game.lean`, `Loads.lean`, `Blocks.lean`)

**One or two successes.** The bounds concern the best block value. Before ordering the medium items by
nonincreasing `G i / p i`, the proof keeps only those whose ratio is at least the continuation price.
For `Game.one_success` this price is a lower bound y on the value of continuing after no success.
For `Game.two_successes` it is the slope magnitude β in the affine lower bound α − βN after N successes.
The factors k(λ) and μ(λ) apply to the sum of gains over the original set. The inequalities do not prescribe
a run that tests every item in that set.

**Unequal loads.** For m ≥ 0, `floorValue X r m` is the infimum of the expected block value `B X (r − C)`
over finitely supported laws of nonnegative consumption C with mean at most m. A minimizing law need
not exist. Markov's inequality controls one test (`Game.floor_step`). In
place of random priorities, each item waits with a probability that depends on a parameter t in [0,1]
(`waiting`), and the mean over these choices satisfies a differential inequality (`Game.floor_avg`).

**The two blocks.** `Game.block_rest` is the block for a remaining capacity r and `Game.block_full` the one for full capacity, with
the bounds `rowB` and `rowA` of Lemma 4.

## 3. The chain (`Chain.lean`, `Focal.lean`)

At the time t each item is absent, available, or available and eligible for the chain, with the probabilities
`chainWeight`. The written proof has the exact probability D_i(t) that an item is still available. Lean uses its lower
bound 1 - bt + u(t - bt²/2) from Lemma 6 from the start (`present`). The mean value of the chain, weighted with e^(-2t),
satisfies a differential inequality, and integrating it gives `Game.chain_value`. `Game.exitRate_ge` bounds the exits, and
`Game.value_ge` states that the final inequality `Covered s m` for all loads is enough.

## 4. The cover (`Certificate.lean` to `Cover.lean`)

`Certificate.lean` has a checker on natural numbers with 30 binary digits after the point, and `CertificateBounds.lean`,
`CertificateSound.lean` and `Cover.lean` prove that it is correct. The cover has 779 cells. It is not the cover of `verify.py`: the cells and
policies are different, sizes and capacities are multiples of 1/1440, and the tables of e^(-k/512) replace the series.
The kernel evaluates the checker on all cells (`CoverDataA.lean`, `CoverDataB.lean`), without `native_decide`.

## 5. The trees (`Trees.lean`, `Thinning.lean`, `Knapsack.lean`, `Offline.lean`, `Sharpness.lean`)

`Block` and `Chain` describe the deterministic trees of the construction, and `blockValue` and `chainValue` are the
largest values over them. Only enabled items are put into a tree. The mean over the enablements satisfies the axioms of
`Game` (`Thinned.game`). `Thinned.value_ge` bounds the mean of the largest values over the enablements and the eligible
items. Some choice is at least as good as the mean (`exists_mix_le`), so a tree is good. For the knapsack this gives
`exists_knapsack_tree`, and duality gives `knapsack_testing`. Points with zero coordinates follow by moving the point
slightly towards the constant vector 1/(n+1).

For the offline theorem Lean uses the tree for the prices v_i z_i, so no distribution is needed. Its tested items with
the outcome 1 fit together. Zero sizes and zero probabilities are treated by a limit.

## 6. The split budget (`Counting.lean`, `Tails.lean`, `SplitBudget.lean`, `Information.lean`, `Rate.lean`)

The splits of a tree are counted by an induction over the tree: a block has at most 2^(D r + M) leaves, since the two
outcomes of a test share this bound in the ratio of their probabilities (`block_splits`, `chain_splits`). The two
exceptional events are bounded by exponential moments (`many_enabled_le`, `much_information_le`). Outside these
events the tree has at most S splits (`splits_le`), so its value is at most that of the best S-split tree. On these
events its value is at most the sum of the prices of the enabled items (`treeValue_le`), where the written proof uses the
empty tree. `split_tree_pos` combines the two cases.

For the upper bound Lean takes ⌊B/q⌋ equal items with B = 2/(1 + 2(log2 L + 2)/L). The written proof takes ⌊L/h(q)⌋.

## 7. The written proof step by step

"Proved" means that the Lean theorem has the content of the written step. "Replaced" means that Lean proves something
else, stated in the last column, which is enough for the results.

| Written step | Status | Lean theorem | What Lean proves |
|---|---|---|---|
| k and μ are 1 at zero and nonincreasing | proved | `kap_zero`, `mu_zero`, `kap_anti`, `mu_anti` | these facts for x ≥ 0 |
| Lemma 1, testing an item is independent of its own bit | proved | `expect_selected` | for a fixed tree, P(i is tested and X_i = 1) = p_i P(i is tested) |
| Lemma 1, hidden enablements | replaced | `Thinned.step`, `Thinned.chain`, `Thinned.game` | the mean of the best value over the enablements satisfies the inequalities of the dynamic program with the probabilities e_i q_i |
| Lemma 2, one success | replaced | `Game.one_success` | for fixed gains, the value of a block is at least k(λ) times the gains of a set of medium items that fit, with success probabilities of sum at most λ, plus e^(-λ) times the value of the other items. The proof orders only the items meeting the continuation price y, by nonincreasing gain per success probability |
| Lemma 2, two successes | replaced | `Game.two_successes` | at full capacity, the lower bound is μ(λ) times the sum of gains over the medium set plus α − βλμ(λ), using an affine continuation bound α − βN for N = 0, 1, 2 and filtering at price β |
| Lemma 2, a mixture of orders with exact marginals (convex hull) | replaced | `exists_testProb_ge` | duality is used once, for whole trees |
| Lemma 3, first version | replaced | `Game.floor_step`, `Game.floor_avg`, `Game.tiny_block` | `Game.tiny_block`: for fixed gains, the value of a block of items of size at most 1/3 is at least the sum of the gains times G(s, r, a_i). The other two theorems are steps towards it |
| Lemma 3, second version and the final mean consumption | replaced | `Game.floor_avg`, `Game.block_full_loads` | For disjoint I and X, take R > 0, 0 ≤ U ≤ R and total nominal load of I at most s. Each i in I must satisfy aᵢ ≤ 1/2, 0 < κᵢ ≤ R and κᵢ + aᵢ ≤ r. Then `Game.floor_avg` bounds `floorValue (I ∪ X) r U` from below by the sum over I of Gᵢ times the integral of `share R U s κᵢ` from 0 to 1, plus the infimum of the expected value of X at capacity r − C over finitely supported laws of C ≥ 0 with mean at most R − (R − U)e^(−s/R). `Game.block_full_loads` needs only two cases with the cutoff R for all items. There the integral is k(s/R) for R = 2/3 and U = 0, and (1 - U/R) k(s/R) for R = 1/2, and for U > 1/2 the factor 0 is used |
| Lemma 4, residual capacity | proved | `Game.block_rest` | the first column of (2), as a bound for the sum over the items with their gains |
| Lemma 4, full capacity | proved | `Game.block_full`, `Game.block_full_loads`, `Game.block_full_two` | the second column of (2), in the same form |
| Lemma 4, the chord and the envelope V | proved | `exists_affine`, `affine_le_envelope` | V is the value of an affine function below the three heights, and no such function is larger |
| Lemma 5, no exit up to t has probability e^(-2t), and b_i c on the chain | replaced | `Game.chain_value` | a lower bound for the mean value of the chain. For each item it has the term b_i c for the tests on the chain, a term with `presentMean` for the blocks before the time 1, and a term with the factor e^(-2) for the block after it |
| Lemma 5, the conditional law of the unexamined items | replaced | `Game.chain_value`, `hasDerivAt_chainWeight` | a product law with the lower bound `present` for D_i(t), whose derivative gives the inequality |
| Lemma 6, the exit rates and H | proved | `Game.exitRate_ge` | the weighted exit rate is at least H - uB |
| Lemma 6, D_i(t) ≥ 1 - bt + u(t - bt²/2) | replaced | `present`, `present_facts` | the right side is a probability and is used in place of D_i(t) |
| Lemma 6, the moments | replaced | `hasDerivAt_expAnti`, `presentMean_eq`, `mom_facts` | no integral is stated. `hasDerivAt_expAnti`: `expAnti x y z` is an antiderivative of e^(-2t)(x + yt + zt²). `presentMean_eq`: the difference `presentMean` of the values at 1 and 0 of the antiderivative of e^(-2t) `present b u t`, written with the closed forms `mom0`, `mom1` and `mom2`. `mom_facts`: 0 < `mom2` < `mom1` < `mom0` |
| Lemma 6, inequality (6) for each item suffices | proved | `Game.value_ge` | if `Covered s m` holds for all loads s, m ≥ 0 with s + m ≤ 1, then for suitable eligibilities the mean value of the chain is at least c times the sum of the gains |
| Lemma 6, only u = 0 and u = u_* | proved | `Cert.surplus_concave` | for exits that shrink linearly with u: if the inequality holds at u = 0 and at u = t, it holds for all u between them |
| Lemma 7, monotonicity of G and of the envelope | proved | `roomBound_mono`, `envelope_mono` | the monotonicity in every argument |
| Lemma 7, monotonicity of A, B and W | replaced | `kap_anti`, `mu_anti`, `roomBound_mono`, `envelope_mono`, `Cert.cellOK_spec` | monotonicity of k, μ, G and of the envelope. `Cert.cellOK_spec`: if the checker accepts a cell, `Covered s m` holds for all loads of the cell with s + m ≤ 1. Its proof uses bounds at the upper corner |
| Lemma 7, (7) and (8) | replaced | `Cert.medium_rest`, `Cert.restLo_spec` | only the lower bounds for the mean of the exits caused by big items, with the rounded numbers of the checker. The equality in (7) is not stated |
| Lemma 8 | proved | `Cert.low_load` | the policy (1, 1, 1, 1) for s + m ≤ 1/8 and all medium sizes |
| The bound (11) | proved | `roomBound_ge` | the bound without the positive part, for every admissible cutoff |
| Lemma 9 and its certificate with 878 cells | replaced | `Cert.coverOK_spec`, `Cert.triangle_ok`, `covered` | the statement of Lemma 9, from a cover of 779 other cells |
| Arithmetic of `verify.py` | replaced | `Cert.exp_spec`, `Cert.room_le`, `Cert.sizeOK_spec` | the correctness of another checker |
| Section 5, knapsack testing | proved | `knapsack_testing` | the statement in `Challenge.lean`; zero coordinates by a limit |
| Section 5, offline bound | proved | `offline_knapsack` | the statement in `Challenge.lean`; zero sizes and probabilities by a limit |
| Section 5, Conjecture 4.2 | proved | `sergeev_conjecture` | the statement in `Challenge.lean`, with the value 1 where v . z = 0 |
| Section 5, sharpness | proved | `exists_family`, `knapsack_testing_sharp`, `offline_knapsack_sharp` | both statements, with the same family |
| Lemma 10, explained variance | proved | `explainedVariance_eq` | it is the sum of g_i times the probability of testing i |
| Lemma 10, the point is feasible | proved | `treeTestProb_mem_lpFeasible` | the statement; the information bound by an induction over the tree (`treeValue_entropy_le`) in place of the entropy of the leaf |
| Lemma 11, sizes, loads and capacity | proved | `splitGame` | the conditions on sizes, costs and loads, with the nominal loads x_i h_i / L |
| Lemma 11, the examination probability | replaced | `Thinned.value_ge` | the mean of the largest values of the chains is at least c times the sum of e_i times the gains |
| Lemma 11, a rare outcome with λ_i > D ends the tree | replaced | `chain_splits` | the bound for the number of splits of a chain. That a block after a success of size 1 has no split is a step inside its proof and not stated separately |
| (15) | proved | `likelyBits_mul_rareBits_le` | the inequality for the less probable outcome of an item |
| Lemma 12, first event | proved | `many_enabled_le` | P(first event and E_i = 1) ≤ e_i / L² |
| Lemma 12, second event | proved | `much_information_le` | P(second event and E_i = 1) ≤ e_i / L², where eligibility replaces T_i ≤ 1 |
| Lemma 13 | proved | `splits_le`, `chain_splits`, `block_splits` | at most S splits outside the two events, by an induction over the tree in place of the masses of the leaves |
| Section 6, simultaneous lower bound | proved | `split_testing_of_large`, `split_testing` | both inequalities of the statement; zero coordinates by a limit |
| Section 6, c_S ≥ c - 16 log2 L / L | proved | `splitRatio_ge` | the same bound |
| Section 6, reverse bound | proved | `ratio_equal_le`, `splitRatio_le` | c_S ≤ c + 18 log2 L / L, with a slightly different number of equal items |
| Section 6, the rate | proved | `splitRatio_rate` | the statement in `Challenge.lean`, which says that some C > 0 exists. The proof takes C = 36 |
| Section 7, exact computations for small trees | not formalized | none | the proof does not use them, and no claim rests on them |
