/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Sergeev's knapsack correlation gap conjecture

Let `c = (1 - e⁻²) / 2`, about `0.4323`. Items `i` have independent random bits with means `p i`. An adaptive
tree tests items one after another, where each choice may depend on the earlier outcomes.

* **Knapsack testing.** Item `i` has a size `a i` and a mean `p i`, both in `(0,1]`. The capacity is `1` at the
  start. A test needs `a i` free capacity in advance and consumes it if the outcome is `1`. If
  `∑ i, a i * p i * x i ≤ 1` with `x` in `[0,1]ⁿ`, one random tree tests every item `i` with probability at least
  `c * x i`. The constant `c` is sharp.
* **Offline knapsack.** For sizes `a i` in `[0,1]`, nonnegative values `v i` and every point `z` of the fractional
  knapsack polytope, the expected best value is at least `c * ∑ i, v i * z i`. If all values are positive, this says
  that the correlation gap is at least `c`. This is Conjecture 4.2 of Ivan Sergeev, "On contention resolution for
  the hypergraph matching, knapsack, and k-column sparse packing problems" (arXiv:2404.00041). The constant is
  sharp. Example 4.1 of that paper already gives the sharpness.
* **Split budget.** Here all means `p i` lie in `(0,1)`. A tree with at most `S` splits predicts a weighted sum of
  the bits. For all large `S` one random `S`-split tree tests every item `i` with probability at least
  `x i * (c - o(1))`, for every feasible point `x` of an entropy linear program. The worst ratio `c_S` of the best
  explained variance to the optimum of this program, over all cases with a positive optimum, satisfies
  `|c_S - c| = O(log log S / log S)`.

This file states the results. Its proofs are placeholders.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open MeasureTheory ProbabilityTheory

/-! ## 1. Adaptive decision trees

The items are the indices `0, ..., n - 1`, and item `i` has a random bit `X i`. The value `true` stands for
the outcome `1`. -/

/-- A binary decision tree on `n` items. `leaf` stops. `node i one zero` tests item `i`, which reveals its bit,
and continues with `one` if the bit is `1` and with `zero` if it is `0`. So each test may depend on all
earlier outcomes. -/
inductive DTree (n : ℕ) where
  /-- Stop. -/
  | leaf : DTree n
  /-- Test item `i`, then follow the subtree for its outcome. -/
  | node (i : Fin n) (one zero : DTree n) : DTree n

namespace DTree

variable {n : ℕ}

/-- The number of internal nodes in the entire tree, over all its branches. Each of them is one split. -/
def splits : DTree n → ℕ
  | leaf => 0
  | node _ one zero => one.splits + zero.splits + 1

/-- For each root-to-leaf path of the tree, the list of the items tested along it. -/
def paths : DTree n → List (List (Fin n))
  | leaf => [[]]
  | node i one zero => (one.paths ++ zero.paths).map (fun l => i :: l)

/-- No item is tested twice on a path. -/
def Distinct (T : DTree n) : Prop := ∀ l ∈ T.paths, l.Nodup

/-- The items that the tree tests when the bits have the values `x`. -/
def tested : DTree n → (Fin n → Bool) → List (Fin n)
  | leaf, _ => []
  | node i one zero, x => i :: (if x i = true then one.tested x else zero.tested x)

/-- The leaf that is reached when the bits have the values `x`, given by the list of the outcomes on the path
to it. -/
def route : DTree n → (Fin n → Bool) → List Bool
  | leaf, _ => []
  | node i one zero, x => x i :: (if x i = true then one.route x else zero.route x)

/-- The tree respects the sizes `a` when it starts with the capacity `r`. A test of item `i` needs a remaining
capacity of at least `a i` before its outcome is known. The outcome `1` consumes `a i`, and the outcome `0`
consumes nothing. This is required on every path of the tree, also on paths of probability zero. -/
def Fits (a : Fin n → ℝ) : DTree n → ℝ → Prop
  | leaf, _ => True
  | node i one zero, r => a i ≤ r ∧ Fits a one (r - a i) ∧ Fits a zero r

/-- A tree of the knapsack model with the sizes `a`: it tests no item twice on a path and respects the sizes
with the initial capacity `1`. There is no bound on the number of its nodes. -/
def IsKnapsackTree (a : Fin n → ℝ) (T : DTree n) : Prop := T.Distinct ∧ T.Fits a 1

/-- An `S`-split tree: it has at most `S` internal nodes in the entire tree and tests no item twice on a path.
There is no capacity constraint. -/
def IsSplitTree (S : ℕ) (T : DTree n) : Prop := T.splits ≤ S ∧ T.Distinct

end DTree

/-! ## 2. Independent bits and testing probabilities -/

section Bits

variable {n : ℕ}

/-- The probability `∏ i, P(X i = x i)` of the values `x` for independent bits with `P(X i = 1) = p i`. -/
def outcomeProb (p : Fin n → ℝ) (x : Fin n → Bool) : ℝ := ∏ i, if x i = true then p i else 1 - p i

/-- The expectation of `F X` for independent bits `X` with `P(X i = 1) = p i`. -/
def expect (p : Fin n → ℝ) (F : (Fin n → Bool) → ℝ) : ℝ := ∑ x, outcomeProb p x * F x

/-- The probability that the fixed tree `T` tests item `i`. -/
def treeTestProb (p : Fin n → ℝ) (T : DTree n) (i : Fin n) : ℝ :=
  expect p fun x => if i ∈ T.tested x then 1 else 0

/-- The probability that item `i` is tested when a tree is drawn from the distribution `μ`, independently of the
bits. Both sources of randomness count, see `testProb_eq_probability`. -/
def testProb (p : Fin n → ℝ) (μ : PMF (DTree n)) (i : Fin n) : ℝ :=
  ∑' T, (μ T).toReal * treeTestProb p T i

end Bits

/-- The constant `c = (1 - e⁻²) / 2`. -/
def sharpConst : ℝ := (1 - Real.exp (-2)) / 2

/-! ## 3. The offline knapsack -/

section Offline

variable {n : ℕ}

/-- The random set `R` of the items whose bit is `1`. -/
def sampled (x : Fin n → Bool) : Finset (Fin n) := Finset.univ.filter fun i => x i = true

/-- The largest value `∑ i ∈ B, v i` of a set `B ⊆ R` with `∑ i ∈ B, a i ≤ 1`. The empty set is allowed. This
supremum is a maximum by `maxima_attained`. -/
def bestValue (a v : Fin n → ℝ) (R : Finset (Fin n)) : ℝ :=
  sSup ((fun B : Finset (Fin n) => ∑ i ∈ B, v i) '' {B | B ⊆ R ∧ ∑ i ∈ B, a i ≤ 1})

/-- The expectation of `bestValue a v R` when `R` contains each item `i` independently with probability `z i`. -/
def expectedBest (a v z : Fin n → ℝ) : ℝ := expect z fun x => bestValue a v (sampled x)

/-- The fractional knapsack polytope `P(a)`: the points `z` of `[0,1]ⁿ` with `∑ i, a i * z i ≤ 1`. -/
def fractionalPolytope (a : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧ ∑ i, a i * z i ≤ 1}

/-- The correlation gap at the fractional point `z`: the ratio of `expectedBest a v z` to `∑ i, v i * z i`, and
`1` if this sum is `0`. -/
def correlationGap (a v z : Fin n → ℝ) : ℝ :=
  if ∑ i, v i * z i = 0 then 1 else expectedBest a v z / ∑ i, v i * z i

end Offline

/-! ## 4. Explained variance and the entropy linear program -/

/-- The entropy `h(t) = -t log₂ t - (1 - t) log₂ (1 - t)` of a bit with the mean `t`, for `0 < t < 1`. -/
def entropy (t : ℝ) : ℝ := -(t * Real.logb 2 t) - (1 - t) * Real.logb 2 (1 - t)

/-- `L = log₂ (S + 1)`. -/
def budgetLog (S : ℕ) : ℝ := Real.logb 2 ((S : ℝ) + 1)

section Variance

variable {n : ℕ}

/-- The function `f(X) = ∑ i, w i * X i` that the trees predict. -/
def target (w : Fin n → ℝ) (x : Fin n → Bool) : ℝ := ∑ i, if x i = true then w i else 0

/-- The prediction of the tree `T` for the values `x`: the conditional mean of `f(X)` given that `X` reaches the
same leaf as `x`. -/
def prediction (p w : Fin n → ℝ) (T : DTree n) (x : Fin n → Bool) : ℝ :=
  (∑ y, if T.route y = T.route x then outcomeProb p y * target w y else 0) /
    ∑ y, if T.route y = T.route x then outcomeProb p y else 0

/-- The explained variance `Var f - E[Var(f | reached leaf)]`. The second term is the expected squared error of
the predictions, see `explainedVariance_eq_variance`. -/
def explainedVariance (p w : Fin n → ℝ) (T : DTree n) : ℝ :=
  expect p (fun x => (target w x - expect p (target w)) ^ 2) -
    expect p (fun x => (target w x - prediction p w T x) ^ 2)

/-- The largest explained variance of an `S`-split tree. This supremum is a maximum by `maxima_attained`. -/
def opt (p w : Fin n → ℝ) (S : ℕ) : ℝ := sSup (explainedVariance p w '' {T | T.IsSplitTree S})

/-- The variance `w i ^ 2 * p i * (1 - p i)` of the summand `w i * X i`. -/
def gain (p w : Fin n → ℝ) (i : Fin n) : ℝ := w i ^ 2 * (p i * (1 - p i))

/-- The feasible set of the entropy linear program: the points `x` of `[0,1]ⁿ` with `∑ i, x i ≤ S` and
`∑ i, h(p i) * x i ≤ log₂ (S + 1)`. -/
def lpFeasible (p : Fin n → ℝ) (S : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∑ i, x i ≤ S ∧ ∑ i, entropy (p i) * x i ≤ budgetLog S}

/-- The objective `∑ i, w i ^ 2 * p i * (1 - p i) * x i` of the entropy linear program. -/
def lpValue (p w x : Fin n → ℝ) : ℝ := ∑ i, gain p w i * x i

/-- The optimum of the entropy linear program. This supremum is a maximum by `maxima_attained`. -/
def optLP (p w : Fin n → ℝ) (S : ℕ) : ℝ := sSup (lpValue p w '' lpFeasible p S)

end Variance

/-- All ratios of the largest explained variance of an `S`-split tree to the optimum of the entropy linear
program, over all `n ≥ 1`, all `p` in `(0,1)ⁿ` and all real weights `w` for which this optimum is positive. -/
def splitRatios (S : ℕ) : Set ℝ :=
  {r | ∃ (n : ℕ) (p w : Fin n → ℝ), 1 ≤ n ∧ (∀ i, 0 < p i ∧ p i < 1) ∧ 0 < optLP p w S ∧
    r = opt p w S / optLP p w S}

/-- `c_S`, the infimum of `splitRatios S`. For `S ≥ 1` it is a greatest lower bound of a nonempty set, see
`maxima_attained`. -/
def splitRatio (S : ℕ) : ℝ := sInf (splitRatios S)

/-! ## 5. The main result -/

/-- **The whole result.** Let `c = (1 - e⁻²) / 2`.
1. Let `n ≥ 1`, let the sizes `a` and the means `p` lie in `(0,1]ⁿ` and `x` in `[0,1]ⁿ`, with
   `∑ i, a i * p i * x i ≤ 1`. Then one distribution on the trees of the knapsack model tests every item `i`
   with probability at least `c * x i`.
2. Let `n ≥ 1`, `a` in `[0,1]ⁿ`, `v` in `[0,∞)ⁿ` and `z` in `[0,1]ⁿ` with `∑ i, a i * z i ≤ 1`. Then the
   expected largest value of a feasible subset of the random set `R` is at least `c * ∑ i, v i * z i`. If all
   `v i` are positive, the correlation gap at `z` is at least `c`, which is Sergeev's Conjecture 4.2.
3. No larger constant `b` works. There are `n ≥ 1`, a common size `s` and a common mean `q` in `(0,1]` with
   `n * s * q ≤ 1` for which every distribution on the trees of the knapsack model tests some item with
   probability less than `b`, so 1 fails with `b` for `x = 1`. For the same `n`, `s`, `q` the inequality of 2 also
   fails with `b` for unit values and `z = q`.
4. There are absolute constants `S₀` and `C` such that the following holds for all `S ≥ S₀`, with
   `L = log₂ (S + 1)`. For all `n ≥ 1`, all `p` in `(0,1)ⁿ` and all feasible points `x` of the entropy linear
   program, one distribution on the `S`-split trees tests every item `i` with probability at least
   `x i * (1 - 32 * log₂ L / L) * (c - 2 / L ^ 2)`, which is at least `x i * (c - 16 * log₂ L / L)`. Moreover
   `|c_S - c| ≤ C * log₂ log₂ S / log₂ S`. -/
theorem sharp_testing_offline_and_split_rate :
    (∀ (n : ℕ), 1 ≤ n → ∀ (a p x : Fin n → ℝ), (∀ i, 0 < a i ∧ a i ≤ 1) → (∀ i, 0 < p i ∧ p i ≤ 1) →
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) → ∑ i, a i * p i * x i ≤ 1 →
      ∃ μ : PMF (DTree n), (∀ T ∈ μ.support, T.IsKnapsackTree a) ∧
        ∀ i, sharpConst * x i ≤ testProb p μ i) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (a v z : Fin n → ℝ), (∀ i, 0 ≤ a i ∧ a i ≤ 1) → (∀ i, 0 ≤ v i) →
      z ∈ fractionalPolytope a →
      sharpConst * ∑ i, v i * z i ≤ expectedBest a v z ∧
        ((∀ i, 0 < v i) → sharpConst ≤ correlationGap a v z)) ∧
    (∀ b : ℝ, sharpConst < b → ∃ (n : ℕ) (s q : ℝ), 1 ≤ n ∧ 0 < s ∧ s ≤ 1 ∧ 0 < q ∧ q ≤ 1 ∧
      (n : ℝ) * s * q ≤ 1 ∧
      (∀ μ : PMF (DTree n), (∀ T ∈ μ.support, T.IsKnapsackTree fun _ => s) →
        ∃ i, testProb (fun _ => q) μ i < b) ∧
      expectedBest (fun _ : Fin n => s) (fun _ => 1) (fun _ => q) < b * (n * q)) ∧
    ∃ S₀ : ℕ, 2 ≤ S₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ S : ℕ, S₀ ≤ S →
      (∀ (n : ℕ), 1 ≤ n → ∀ (p x : Fin n → ℝ), (∀ i, 0 < p i ∧ p i < 1) → x ∈ lpFeasible p S →
        ∃ μ : PMF (DTree n), (∀ T ∈ μ.support, T.IsSplitTree S) ∧ ∀ i,
          x i * (1 - 32 * Real.logb 2 (budgetLog S) / budgetLog S) * (sharpConst - 2 / budgetLog S ^ 2) ≤
            testProb p μ i ∧
          x i * (sharpConst - 16 * Real.logb 2 (budgetLog S) / budgetLog S) ≤
            x i * (1 - 32 * Real.logb 2 (budgetLog S) / budgetLog S) *
              (sharpConst - 2 / budgetLog S ^ 2)) ∧
      |splitRatio S - sharpConst| ≤ C * Real.logb 2 (Real.logb 2 S) / Real.logb 2 S := by
  sorry

/-! ## 6. The parts of the main result -/

/-- **Knapsack testing.** Let the sizes `a` and the means `p` lie in `(0,1]ⁿ` and `x` in `[0,1]ⁿ`, with
`∑ i, a i * p i * x i ≤ 1`. Then one distribution on the trees of the knapsack model tests every item `i` with
probability at least `(1 - e⁻²) / 2 * x i`. -/
theorem knapsack_testing {n : ℕ} (a p x : Fin n → ℝ) (ha : ∀ i, 0 < a i ∧ a i ≤ 1)
    (hp : ∀ i, 0 < p i ∧ p i ≤ 1) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hload : ∑ i, a i * p i * x i ≤ 1) :
    ∃ μ : PMF (DTree n), (∀ T ∈ μ.support, T.IsKnapsackTree a) ∧
      ∀ i, sharpConst * x i ≤ testProb p μ i := by
  sorry

/-- **The testing constant is sharp.** For every `b > (1 - e⁻²) / 2` there are `n ≥ 1`, a common size `s` and a
common mean `q`, both in `(0,1]`, with `n * s * q ≤ 1`, so that the hypotheses of `knapsack_testing` hold with
`x i = 1` for all `i`. But every distribution on the trees of the knapsack model tests some item with
probability less than `b`. -/
theorem knapsack_testing_sharp (b : ℝ) (hb : sharpConst < b) :
    ∃ (n : ℕ) (s q : ℝ), 1 ≤ n ∧ 0 < s ∧ s ≤ 1 ∧ 0 < q ∧ q ≤ 1 ∧ (n : ℝ) * s * q ≤ 1 ∧
      ∀ μ : PMF (DTree n), (∀ T ∈ μ.support, T.IsKnapsackTree fun _ => s) →
        ∃ i, testProb (fun _ => q) μ i < b := by
  sorry

/-- **Offline knapsack.** Let the sizes `a` lie in `[0,1]ⁿ` and the values `v` in `[0,∞)ⁿ`, and let `z` be a point
of the fractional knapsack polytope. Let `R` contain each item `i` independently with probability `z i`. Then
the expected largest value of a subset of `R` with total size at most `1` is at least
`(1 - e⁻²) / 2 * ∑ i, v i * z i`. -/
theorem offline_knapsack {n : ℕ} (a v z : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (hz : z ∈ fractionalPolytope a) : sharpConst * ∑ i, v i * z i ≤ expectedBest a v z := by
  sorry

/-- **The offline constant is sharp.** For every `b > (1 - e⁻²) / 2` there are `n ≥ 1`, a common size `s` and a
common inclusion probability `q`, both in `(0,1]`, with `n * s * q ≤ 1`, such that for unit values the expected
largest value is less than `b * (n * q)`. Here `n * q` is `∑ i, v i * z i`, so the correlation gap is less
than `b`. -/
theorem offline_knapsack_sharp (b : ℝ) (hb : sharpConst < b) :
    ∃ (n : ℕ) (s q : ℝ), 1 ≤ n ∧ 0 < s ∧ s ≤ 1 ∧ 0 < q ∧ q ≤ 1 ∧ (n : ℝ) * s * q ≤ 1 ∧
      expectedBest (fun _ : Fin n => s) (fun _ => 1) (fun _ => q) < b * (n * q) ∧
      correlationGap (fun _ : Fin n => s) (fun _ => 1) (fun _ => q) < b := by
  sorry

/-- **Sergeev's Conjecture 4.2.** For sizes `a` in `[0,1]ⁿ` and positive values `v`, the correlation gap is at least
`(1 - e⁻²) / 2` at every point `z` of the fractional knapsack polytope. -/
theorem sergeev_conjecture {n : ℕ} (a v z : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hv : ∀ i, 0 < v i)
    (hz : z ∈ fractionalPolytope a) : sharpConst ≤ correlationGap a v z := by
  sorry

/-- **Split budget.** There is an absolute integer `S₀ ≥ 1` such that the following holds for all `S ≥ S₀`, with
`c = (1 - e⁻²) / 2` and `L = log₂ (S + 1)`. For all `n`, all `p` in `(0,1)ⁿ` and all feasible points `x` of the
entropy linear program, one distribution on the `S`-split trees tests every item `i` with probability at least
`x i * (1 - 32 * log₂ L / L) * (c - 2 / L ^ 2)`, and this bound is at least `x i * (c - 16 * log₂ L / L)`. -/
theorem split_testing :
    ∃ S₀ : ℕ, 1 ≤ S₀ ∧ ∀ S : ℕ, S₀ ≤ S → ∀ (n : ℕ) (p x : Fin n → ℝ), (∀ i, 0 < p i ∧ p i < 1) →
      x ∈ lpFeasible p S →
      ∃ μ : PMF (DTree n), (∀ T ∈ μ.support, T.IsSplitTree S) ∧ ∀ i,
        x i * (1 - 32 * Real.logb 2 (budgetLog S) / budgetLog S) * (sharpConst - 2 / budgetLog S ^ 2) ≤
          testProb p μ i ∧
        x i * (sharpConst - 16 * Real.logb 2 (budgetLog S) / budgetLog S) ≤
          x i * (1 - 32 * Real.logb 2 (budgetLog S) / budgetLog S) *
            (sharpConst - 2 / budgetLog S ^ 2) := by
  sorry

/-- **The worst ratio for a split budget.** There are absolute constants `C > 0` and `S₀ ≥ 2` with
`|c_S - (1 - e⁻²) / 2| ≤ C * log₂ log₂ S / log₂ S` for all `S ≥ S₀`. -/
theorem splitRatio_rate :
    ∃ S₀ : ℕ, 2 ≤ S₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ S : ℕ, S₀ ≤ S →
      |splitRatio S - sharpConst| ≤ C * Real.logb 2 (Real.logb 2 S) / Real.logb 2 S := by
  sorry

/-! ## 7. The definitions mean what they should -/

/-- **The suprema are maxima.** The largest value of a feasible subset of `R`, the largest explained variance of
an `S`-split tree and the optimum of the entropy linear program are attained, for all real parameters. For
`S ≥ 1` the set `splitRatios S` is not empty, and `splitRatio S` is its greatest lower bound. -/
theorem maxima_attained :
    (∀ (n : ℕ) (a v : Fin n → ℝ) (R : Finset (Fin n)),
      IsGreatest ((fun B : Finset (Fin n) => ∑ i ∈ B, v i) '' {B | B ⊆ R ∧ ∑ i ∈ B, a i ≤ 1})
        (bestValue a v R)) ∧
    (∀ (n : ℕ) (p w : Fin n → ℝ) (S : ℕ),
      IsGreatest (explainedVariance p w '' {T | T.IsSplitTree S}) (opt p w S) ∧
      IsGreatest (lpValue p w '' lpFeasible p S) (optLP p w S)) ∧
    ∀ S : ℕ, 1 ≤ S → (splitRatios S).Nonempty ∧ IsGLB (splitRatios S) (splitRatio S) := by
  sorry

/-- **`testProb` is a probability.** On any probability space let `X 0, ..., X (n - 1)` be independent bits with
`P(X i = 1) = p i`, and let `R` be a random tree with the distribution `μ` that is independent of the vector of
these bits. Then `testProb p μ i` is the probability that the tree `R` tests item `i` on the bits `X`. -/
theorem testProb_eq_probability.{u} {n : ℕ} (p : Fin n → ℝ) (μ : PMF (DTree n)) (i : Fin n) (Ω : Type u)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin n → Ω → Bool) (R : Ω → DTree n)
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X P) (hp : ∀ j, P.real {ω | X j ω = true} = p j)
    (hR : ∀ T, MeasurableSet {ω | R ω = T}) (hlaw : ∀ T, P {ω | R ω = T} = μ T)
    (hRX : ∀ (T : DTree n) (x : Fin n → Bool),
      P {ω | R ω = T ∧ ∀ j, X j ω = x j} = P {ω | R ω = T} * P {ω | ∀ j, X j ω = x j}) :
    P.real {ω | i ∈ (R ω).tested fun j => X j ω} = testProb p μ i := by
  sorry

/-- **`explainedVariance` is the explained variance.** For `p` in `(0,1)ⁿ`, real weights `w`, a tree `T` and
independent bits `X 0, ..., X (n - 1)` with `P(X i = 1) = p i` on any probability space, it is
`Var f - E[Var(f | leaf)]` with `f = ∑ i, w i * X i`. The conditional variance is taken given the σ-algebra
generated by the leaf that `X` reaches. -/
theorem explainedVariance_eq_variance.{u} {n : ℕ} (p w : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (T : DTree n) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Ω → Bool) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.real {ω | X i ω = true} = p i) :
    Var[fun ω => target w (fun i => X i ω); P] -
        ∫ ω, (Var[fun ω => target w (fun i => X i ω); P |
          MeasurableSpace.comap (fun ω => T.route (fun i => X i ω)) ⊤]) ω ∂P =
      explainedVariance p w T := by
  sorry

end AdaptiveTesting
