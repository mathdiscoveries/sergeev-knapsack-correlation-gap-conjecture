/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Examples
public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Main
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests of the definitions and witnesses for the hypotheses

Part 1 has, for each definition of `Challenge.lean`, a test that holds and a test that fails. Part 2 has, for each
compared theorem with hypotheses, values that satisfy all its hypotheses together. The examples are described in
`Examples.lean`.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting.Sanity

open AdaptiveTesting Finset MeasureTheory ProbabilityTheory

/-! ## 1. Tests of the definitions -/

/-! ### Trees -/

/-- **`DTree`, test that holds.** Splitting and stopping are different trees. -/
theorem dtree_example : ∃ T : DTree 1, T = DTree.node 0 DTree.leaf DTree.leaf ∧ T ≠ DTree.leaf :=
  ⟨_, rfl, by simp⟩

/-- **`DTree`, test that fails.** The two outcomes are not interchangeable. -/
theorem dtree_example_ne : (DTree.node 0 (DTree.node 1 DTree.leaf DTree.leaf) DTree.leaf : DTree 2) ≠
    DTree.node 0 DTree.leaf (DTree.node 1 DTree.leaf DTree.leaf) := by simp

/-- **`DTree.splits`, test that holds.** Both branches count. -/
theorem splits_example : DTree.splits (DTree.node 0 (DTree.node 1 DTree.leaf DTree.leaf)
    (DTree.node 1 DTree.leaf DTree.leaf) : DTree 2) = 3 := rfl

/-- **`DTree.splits`, test that fails.** It is not the depth. -/
theorem splits_example_ne : DTree.splits (DTree.node 0 (DTree.node 1 DTree.leaf DTree.leaf)
    (DTree.node 1 DTree.leaf DTree.leaf) : DTree 2) ≠ 2 := by decide

/-- **`DTree.paths`, test that holds.** -/
theorem paths_example : DTree.paths afterOne = [[0, 1], [0, 1], [0]] := rfl

/-- **`DTree.paths`, test that fails.** -/
theorem paths_example_ne : DTree.paths afterOne ≠ DTree.paths afterZero := by decide

/-- **`DTree.Distinct`, test that holds.** Item `1` may stand in both branches. -/
theorem distinct_example : DTree.Distinct (DTree.node 0 (DTree.node 1 DTree.leaf DTree.leaf)
    (DTree.node 1 DTree.leaf DTree.leaf) : DTree 2) := by
  simp [DTree.Distinct, DTree.paths]

/-- **`DTree.Distinct`, test that fails.** An item is tested twice on a path. -/
theorem distinct_example_not :
    ¬ DTree.Distinct (DTree.node 0 (DTree.node 0 DTree.leaf DTree.leaf) DTree.leaf : DTree 1) := by
  simp [DTree.Distinct, DTree.paths]

/-- **`DTree.tested`, test that holds.** -/
theorem tested_example : DTree.tested afterZero ![false, true] = [0, 1] := rfl

/-- **`DTree.tested`, test that fails.** After the outcome `1` of item `0` the tree stops. -/
theorem tested_example_ne : DTree.tested afterZero ![true, true] ≠ [0, 1] := by decide

/-- **`DTree.route`, test that holds.** -/
theorem route_example : DTree.route afterZero ![false, true] = [false, true] := rfl

/-- **`DTree.route`, test that fails.** -/
theorem route_example_ne : DTree.route afterZero ![true, true] ≠ [true, true] := by decide

/-- **`DTree.Fits`, test that holds.** The outcome `0` consumes nothing, so a second item of size `3/5` fits. -/
theorem fits_example : DTree.Fits (fun _ => 3 / 5) afterZero 1 := by
  norm_num [DTree.Fits, afterZero]

/-- **`DTree.Fits`, test that fails.** After the outcome `1` only `2/5` is left, and a test of an item of size
`3/5` is not allowed, whatever its outcome would be. -/
theorem fits_example_not : ¬ DTree.Fits (fun _ => 3 / 5) afterOne 1 := by
  norm_num [DTree.Fits, afterOne]

/-- **`DTree.IsKnapsackTree`, test that holds.** -/
theorem isKnapsackTree_example : DTree.IsKnapsackTree (fun _ => 3 / 5) afterZero :=
  ⟨by simp [DTree.Distinct, DTree.paths, afterZero], fits_example⟩

/-- **`DTree.IsKnapsackTree`, test that fails.** -/
theorem isKnapsackTree_example_not : ¬ DTree.IsKnapsackTree (fun _ => 3 / 5) afterOne :=
  fun h => fits_example_not h.2

/-- **`DTree.IsSplitTree`, test that holds.** -/
theorem isSplitTree_example : DTree.IsSplitTree 3 (DTree.node 0 (DTree.node 1 DTree.leaf DTree.leaf)
    (DTree.node 1 DTree.leaf DTree.leaf) : DTree 2) := ⟨le_rfl, distinct_example⟩

/-- **`DTree.IsSplitTree`, test that fails.** The three splits of the whole tree exceed the budget `2`. -/
theorem isSplitTree_example_not : ¬ DTree.IsSplitTree 2 (DTree.node 0 (DTree.node 1 DTree.leaf DTree.leaf)
    (DTree.node 1 DTree.leaf DTree.leaf) : DTree 2) := fun h => absurd h.1 (by decide)

/-! ### Probabilities -/

/-- **`outcomeProb`, test that holds.** `1/2 · 3/4`. -/
theorem outcomeProb_example : outcomeProb pairMean ![true, false] = 3 / 8 := by
  norm_num [outcomeProb, pairMean, Fin.prod_univ_two]

/-- **`outcomeProb`, test that fails.** -/
theorem outcomeProb_example_ne : outcomeProb pairMean ![true, true] ≠ 3 / 8 := by
  norm_num [outcomeProb, pairMean, Fin.prod_univ_two]

/-- **`expect`, test that holds.** `8 · 1/2 + 4 · 1/4`. -/
theorem expect_example : expect pairMean (target ![8, 4]) = 5 := by
  rw [expect_target, Fin.sum_univ_two]
  norm_num [pairMean]

/-- **`expect`, test that fails.** -/
theorem expect_example_ne : expect pairMean (target ![8, 4]) ≠ 6 := by
  rw [expect_example]; norm_num

/-- **`treeTestProb`, test that holds.** Item `1` is tested only if the fair bit of item `0` is `1`. -/
theorem treeTestProb_example : treeTestProb pairMean afterOne 1 = 1 / 2 := by
  rw [afterOne, treeTestProb_node_ne _ (by decide), treeTestProb_node_self, treeTestProb_leaf]
  norm_num [pairMean]

/-- **`treeTestProb`, test that fails.** The root is always tested. -/
theorem treeTestProb_example_ne : treeTestProb pairMean afterOne 0 ≠ 1 / 2 := by
  rw [afterOne, treeTestProb_node_self]; norm_num

/-- **`testProb`, test that holds.** The tree `afterOne` or no test at all, each with probability `1/2`: item `1` is
tested with probability `1/2 · 1/2`. -/
theorem testProb_example :
    testProb pairMean (fairMix afterOne DTree.leaf (by simp [afterOne])) 1 = 1 / 4 := by
  rw [testProb_fairMix, treeTestProb_example, treeTestProb_leaf]; norm_num

/-- **`testProb`, test that fails.** The draw of the tree counts, also for the item of the root. -/
theorem testProb_example_ne :
    testProb pairMean (fairMix afterOne DTree.leaf (by simp [afterOne])) 0 ≠ 1 := by
  rw [testProb_fairMix, treeTestProb_leaf, afterOne, treeTestProb_node_self]; norm_num

/-- **`sharpConst`, test that holds.** -/
theorem sharpConst_example : 0.4323 ≤ sharpConst ∧ sharpConst ≤ 0.43235 := by
  have := exp_neg_two_bounds
  unfold sharpConst
  constructor <;> linarith

/-- **`sharpConst`, test that fails.** -/
theorem sharpConst_example_ne : sharpConst ≠ 1 / 2 := by
  intro h
  linarith [sharpConst_example.2]

/-! ### The offline knapsack -/

/-- **`sampled`, test that holds.** -/
theorem sampled_example : sampled ![true, false] = {0} := by decide

/-- **`sampled`, test that fails.** -/
theorem sampled_example_ne : sampled ![true, false] ≠ {1} := by decide

/-- **`bestValue`, test that holds.** Of two items of size `3/5` only one fits. -/
theorem bestValue_example : bestValue (fun _ : Fin 2 => 3 / 5) (fun _ => 1) univ = 1 := by
  rw [bestValue_big (fun _ => by norm_num) fun _ => by norm_num, ite_eq_right (by decide)]

/-- **`bestValue`, test that fails.** -/
theorem bestValue_example_ne : bestValue (fun _ : Fin 2 => 3 / 5) (fun _ => 1) univ ≠ 2 := by
  rw [bestValue_example]; norm_num

/-- **`expectedBest`, test that holds.** The probability that at least one of two fair bits is `1`. -/
theorem expectedBest_example :
    expectedBest (fun _ : Fin 2 => 3 / 5) (fun _ => 1) (fun _ => 1 / 2) = 3 / 4 := expectedBest_two

/-- **`expectedBest`, test that fails.** It is not `∑ i, v i * z i`. -/
theorem expectedBest_example_ne :
    expectedBest (fun _ : Fin 2 => 3 / 5) (fun _ => 1) (fun _ => 1 / 2) ≠ 1 := by
  rw [expectedBest_two]; norm_num

/-- **`fractionalPolytope`, test that holds.** -/
theorem fractionalPolytope_example :
    (fun _ => 1 / 2) ∈ fractionalPolytope (fun _ : Fin 2 => 3 / 5) :=
  ⟨fun _ => by norm_num, by norm_num⟩

/-- **`fractionalPolytope`, test that fails.** The total size is `6/5`. -/
theorem fractionalPolytope_example_not :
    ¬ (fun _ => 1) ∈ fractionalPolytope (fun _ : Fin 2 => 3 / 5) := by
  intro h
  have := h.2
  norm_num at this

/-- **`correlationGap`, test that holds.** At `z = 0` it is `1`, also for sizes that do not fit together. -/
theorem correlationGap_example : correlationGap (fun _ : Fin 2 => 3 / 5) (fun _ => 1) (fun _ => 0) = 1 := by
  simp [correlationGap]

/-- **`correlationGap`, test that fails.** At `z = (1/2, 1/2)` it is `3/4`. -/
theorem correlationGap_example_ne :
    correlationGap (fun _ : Fin 2 => 3 / 5) (fun _ => 1) (fun _ => 1 / 2) ≠ 1 := by
  rw [correlationGap, expectedBest_two]
  norm_num

/-! ### Explained variance and the linear program -/

/-- **`entropy`, test that holds.** -/
theorem entropy_example : entropy (1 / 2) = 1 := entropy_half

/-- **`entropy`, test that fails.** -/
theorem entropy_example_ne : entropy (1 / 4) ≠ 1 := entropy_quarter_lt.ne

/-- **`budgetLog`, test that holds.** `log₂ 4`. -/
theorem budgetLog_example : budgetLog 3 = 2 := by
  have h : ((3 : ℕ) + 1 : ℝ) = 2 ^ 2 := by norm_num
  rw [budgetLog, h, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
  norm_num

/-- **`budgetLog`, test that fails.** For one split it is `log₂ 2`. -/
theorem budgetLog_example_ne : budgetLog 1 ≠ 0 := by rw [budgetLog_one]; norm_num

/-- **`target`, test that holds.** -/
theorem target_example : target ![3, 5] ![true, false] = 3 := by
  norm_num [target, Fin.sum_univ_two]

/-- **`target`, test that fails.** -/
theorem target_example_ne : target ![3, 5] ![true, true] ≠ 5 := by
  norm_num [target, Fin.sum_univ_two]

/-- **`prediction`, test that holds.** After the outcome `1` of item `0` it is `4 + 4 · 1/4`. -/
theorem prediction_example :
    prediction pairMean pairWeight (DTree.node 0 DTree.leaf DTree.leaf) ![true, false] = 5 := by
  rw [prediction_node _ _ _ _ _ (by norm_num [pairMean]) (by norm_num [pairMean]), prediction_leaf,
    Fin.sum_univ_two, fixTo_ne pairMean true (show (1 : Fin 2) ≠ 0 by decide)]
  norm_num [fixTo, pairMean, pairWeight]

/-- **`prediction`, test that fails.** Without a test it is the mean `4 · 1/2 + 4 · 1/4`. -/
theorem prediction_example_ne : prediction pairMean pairWeight DTree.leaf ![true, false] ≠ 5 := by
  rw [prediction_leaf, Fin.sum_univ_two]
  norm_num [pairMean, pairWeight]

/-- **`explainedVariance`, test that holds.** One split on item `0` explains `4² · 1/2 · 1/2`. -/
theorem explainedVariance_example :
    explainedVariance pairMean pairWeight (DTree.node 0 DTree.leaf DTree.leaf) = 4 := by
  rw [explainedVariance_split pairMean_mem, gain_pair_zero]

/-- **`explainedVariance`, test that fails.** Without a split nothing is explained. -/
theorem explainedVariance_example_ne : explainedVariance pairMean pairWeight DTree.leaf ≠ 4 := by
  rw [explainedVariance_leaf]; norm_num

/-- **`gain`, test that holds.** `4² · 1/4 · 3/4`. -/
theorem gain_example : gain pairMean pairWeight 1 = 3 := gain_pair_one

/-- **`gain`, test that fails.** -/
theorem gain_example_ne : gain pairMean pairWeight 0 ≠ 3 := by rw [gain_pair_zero]; norm_num

/-- **`opt`, test that holds.** With one split the best tree explains the larger gain. -/
theorem opt_example : opt pairMean pairWeight 1 = 4 := by
  rw [(opt_one pairMean_mem _ gain_pair_le).1, gain_pair_zero]

/-- **`opt`, test that fails.** One split does not explain the whole variance. -/
theorem opt_example_ne : opt pairMean pairWeight 1 ≠ 7 := by rw [opt_example]; norm_num

/-- **`lpFeasible`, test that holds.** For three splits both budgets allow all items. -/
theorem lpFeasible_example : (fun _ => 1) ∈ lpFeasible pairMean 3 := by
  refine ⟨fun _ => by norm_num, by norm_num, ?_⟩
  rw [budgetLog_example, Fin.sum_univ_two]
  linarith [entropy_le_one (pairMean 0), entropy_le_one (pairMean 1)]

/-- **`lpFeasible`, test that fails.** For two splits and two fair bits the entropy `2` exceeds `log₂ 3`. -/
theorem lpFeasible_example_not : ¬ (fun _ => 1) ∈ lpFeasible (fun _ : Fin 2 => 1 / 2) 2 := by
  intro h
  have h1 := h.2.2
  have h2 : budgetLog 2 < budgetLog 3 :=
    Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)
  rw [budgetLog_example] at h2
  rw [Fin.sum_univ_two, entropy_half] at h1
  linarith

/-- **`lpFeasible`, second test that fails.** For one split the sum `2` exceeds the budget `1`. -/
theorem lpFeasible_count_not : ¬ (fun _ => 1) ∈ lpFeasible pairMean 1 := by
  intro h
  have := h.2.1
  norm_num at this

/-- **`lpValue`, test that holds.** `4 · 1 + 3 · 1/2`. -/
theorem lpValue_example : lpValue pairMean pairWeight ![1, 1 / 2] = 11 / 2 := by
  rw [lpValue, Fin.sum_univ_two, gain_pair_zero, gain_pair_one]
  norm_num

/-- **`lpValue`, test that fails.** -/
theorem lpValue_example_ne : lpValue pairMean pairWeight ![1 / 2, 1] ≠ 11 / 2 := by
  rw [lpValue, Fin.sum_univ_two, gain_pair_zero, gain_pair_one]
  norm_num

/-- **`optLP`, test that holds.** -/
theorem optLP_example : optLP pairMean pairWeight 1 = 4 := by
  rw [(opt_one pairMean_mem _ gain_pair_le).2, gain_pair_zero]

/-- **`optLP`, test that fails.** -/
theorem optLP_example_ne : optLP pairMean pairWeight 1 ≠ 7 := by rw [optLP_example]; norm_num

/-- **`splitRatios`, test that holds.** -/
theorem splitRatios_example : 1 ∈ splitRatios 1 := by rw [splitRatios_one]; rfl

/-- **`splitRatios`, test that fails.** For one split the best tree always reaches the optimum of the program. -/
theorem splitRatios_example_not : ¬ 1 / 2 ∈ splitRatios 1 := by
  rw [splitRatios_one, Set.mem_singleton_iff]; norm_num

/-- **`splitRatio`, test that holds.** `c_1 = 1`. -/
theorem splitRatio_example : splitRatio 1 = 1 := splitRatio_one

/-- **`splitRatio`, test that fails.** It is not `0`, the default value of an empty infimum. -/
theorem splitRatio_example_ne : splitRatio 1 ≠ 0 := by rw [splitRatio_one]; norm_num

/-! ## 2. Values that satisfy the hypotheses of the compared theorems

`sharp_testing_offline_and_split_rate`, `split_testing`, `splitRatio_rate` and `maxima_attained` have no hypotheses
before their conclusions. -/

/-- Two items of size `3/5` with the means `5/6`: the load is `1`. -/
theorem knapsack_testing_nonvacuous : ∃ (n : ℕ) (a p x : Fin n → ℝ) (_ : ∀ i, 0 < a i ∧ a i ≤ 1)
    (_ : ∀ i, 0 < p i ∧ p i ≤ 1) (_ : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (_ : ∑ i, a i * p i * x i ≤ 1), True :=
  ⟨2, fun _ => 3 / 5, fun _ => 5 / 6, fun _ => 1, fun _ => by norm_num, fun _ => by norm_num,
    fun _ => by norm_num, by norm_num, trivial⟩

theorem knapsack_testing_sharp_nonvacuous : ∃ (b : ℝ) (_ : sharpConst < b), True :=
  ⟨1 / 2, by linarith [sharpConst_example.2], trivial⟩

/-- Two items of size `3/5` and the point `(1/2, 1/2)`. -/
theorem offline_knapsack_nonvacuous : ∃ (n : ℕ) (a v z : Fin n → ℝ) (_ : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (_ : ∀ i, 0 ≤ v i) (_ : z ∈ fractionalPolytope a), True :=
  ⟨2, fun _ => 3 / 5, fun _ => 1, fun _ => 1 / 2, fun _ => by norm_num, fun _ => by norm_num,
    fractionalPolytope_example, trivial⟩

theorem offline_knapsack_sharp_nonvacuous : ∃ (b : ℝ) (_ : sharpConst < b), True :=
  ⟨1 / 2, by linarith [sharpConst_example.2], trivial⟩

/-- Two items of size `3/5` with unit values and the point `(1/2, 1/2)`. -/
theorem sergeev_conjecture_nonvacuous : ∃ (n : ℕ) (a v z : Fin n → ℝ) (_ : ∀ i, 0 ≤ a i ∧ a i ≤ 1)
    (_ : ∀ i, 0 < v i) (_ : z ∈ fractionalPolytope a), True :=
  ⟨2, fun _ => 3 / 5, fun _ => 1, fun _ => 1 / 2, fun _ => by norm_num, fun _ => by norm_num,
    fractionalPolytope_example, trivial⟩

/-- One fair bit, and the tree that always tests it. -/
theorem testProb_eq_probability_nonvacuous.{u} : ∃ (n : ℕ) (p : Fin n → ℝ) (μ : PMF (DTree n)) (_ : Fin n)
    (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (X : Fin n → Ω → Bool) (R : Ω → DTree n) (_ : ∀ j, Measurable (X j)) (_ : iIndepFun X P)
    (_ : ∀ j, P.real {ω | X j ω = true} = p j) (_ : ∀ T, MeasurableSet {ω | R ω = T})
    (_ : ∀ T, P {ω | R ω = T} = μ T)
    (_ : ∀ (T : DTree n) (x : Fin n → Bool),
      P {ω | R ω = T ∧ ∀ j, X j ω = x j} = P {ω | R ω = T} * P {ω | ∀ j, X j ω = x j}), True := by
  classical
  refine ⟨1, fun _ => 1 / 2, PMF.pure (DTree.node 0 DTree.leaf DTree.leaf), 0, ULift.{u} Bool,
    inferInstance, coinLaw, inferInstance, fun _ ω => ω.down, fun _ => DTree.node 0 DTree.leaf DTree.leaf,
    fun _ => measurable_coin, iIndepFun.of_subsingleton, fun _ => coinLaw_true,
    fun T => MeasurableSet.const _, fun T => ?_, fun T x => ?_, trivial⟩
  · by_cases h : DTree.node 0 DTree.leaf DTree.leaf = T
    · subst h; simp
    · simp [h, Ne.symm h]
  · by_cases h : DTree.node 0 DTree.leaf DTree.leaf = T
    · subst h; simp
    · simp [h]

/-- One fair bit with the weight `1`, and one split. -/
theorem explainedVariance_eq_variance_nonvacuous.{u} : ∃ (n : ℕ) (p _w : Fin n → ℝ)
    (_ : ∀ i, 0 < p i ∧ p i < 1) (_ : DTree n) (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (X : Fin n → Ω → Bool) (_ : ∀ i, Measurable (X i)) (_ : iIndepFun X P)
    (_ : ∀ i, P.real {ω | X i ω = true} = p i), True :=
  ⟨1, fun _ => 1 / 2, fun _ => 1, fun _ => by norm_num, DTree.node 0 DTree.leaf DTree.leaf, ULift.{u} Bool,
    inferInstance, coinLaw, inferInstance, fun _ ω => ω.down, fun _ => measurable_coin,
    iIndepFun.of_subsingleton, fun _ => coinLaw_true, trivial⟩

end AdaptiveTesting.Sanity
