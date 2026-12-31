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
# Definitions

Adaptive decision trees, testing probabilities, the offline knapsack with its correlation gap, and the
explained variance of trees with a split budget together with the entropy linear program. `Challenge.lean`
contains the same definitions with the same text.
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

end AdaptiveTesting
