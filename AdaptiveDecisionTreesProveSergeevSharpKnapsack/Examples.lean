/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.BigItems
public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Setting
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Examples for the tests

Two items with the means `1/2`, `1/4` and the weights `4`, `4`, a fair mixture of two trees, two items of size
`3/5`, and a fair coin on a probability space in any universe. `Sanity.lean` uses them.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset MeasureTheory ProbabilityTheory

/-- The means `1/2` and `1/4` of two items. -/
def pairMean : Fin 2 → ℝ := ![1 / 2, 1 / 4]

/-- The weights `4` and `4`. -/
def pairWeight : Fin 2 → ℝ := ![4, 4]

theorem pairMean_mem (i : Fin 2) : 0 < pairMean i ∧ pairMean i < 1 := by
  fin_cases i <;> norm_num [pairMean]

theorem gain_pair_zero : gain pairMean pairWeight 0 = 4 := by norm_num [gain, pairMean, pairWeight]

theorem gain_pair_one : gain pairMean pairWeight 1 = 3 := by norm_num [gain, pairMean, pairWeight]

theorem gain_pair_le (j : Fin 2) : gain pairMean pairWeight j ≤ gain pairMean pairWeight 0 := by
  fin_cases j
  · exact le_rfl
  · exact (gain_pair_one.trans_le (by norm_num)).trans gain_pair_zero.ge

/-- Test item `0`, and test item `1` only after the outcome `1`. -/
def afterOne : DTree 2 := DTree.node 0 (DTree.node 1 DTree.leaf DTree.leaf) DTree.leaf

/-- Test item `0`, and test item `1` only after the outcome `0`. -/
def afterZero : DTree 2 := DTree.node 0 DTree.leaf (DTree.node 1 DTree.leaf DTree.leaf)

/-- A leaf predicts the mean of the target. -/
theorem prediction_leaf {n : ℕ} (p w : Fin n → ℝ) (x : Fin n → Bool) :
    prediction p w DTree.leaf x = ∑ i, w i * p i := by
  rw [← expect_target]
  simp [prediction, DTree.route, sum_outcomeProb, expect]

open Classical in
/-- The distribution that takes each of two different trees with probability `1/2`. -/
def fairMix {n : ℕ} (T U : DTree n) (h : T ≠ U) : PMF (DTree n) :=
  PMF.ofFinset (fun V => if V = T ∨ V = U then 2⁻¹ else 0) {T, U}
    (by rw [sum_pair h]; simp [ENNReal.inv_two_add_inv_two])
    (by intro V hV; simp at hV; simp [hV])

theorem testProb_fairMix {n : ℕ} (p : Fin n → ℝ) (T U : DTree n) (h : T ≠ U) (i : Fin n) :
    testProb p (fairMix T U h) i = (treeTestProb p T i + treeTestProb p U i) / 2 := by
  classical
  rw [testProb, tsum_eq_sum (s := {T, U}), sum_pair h]
  · simp [fairMix]
    ring
  · intro V hV
    simp at hV
    simp [fairMix, hV]

/-- Two items of size `3/5` never fit together. -/
theorem expectedBest_two : expectedBest (fun _ : Fin 2 => 3 / 5) (fun _ => 1) (fun _ => 1 / 2) = 3 / 4 := by
  rw [expectedBest_big (fun _ => by norm_num) fun _ => by norm_num]
  norm_num

theorem exp_neg_two_bounds : 0.1353 < Real.exp (-2) ∧ Real.exp (-2) < 0.1354 := by
  have h : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_neg_one_gt_d9
  have h2 := Real.exp_neg_one_lt_d9
  rw [h]
  constructor <;> nlinarith

theorem entropy_quarter_lt : entropy (1 / 4) < 1 := by
  rw [entropy_eq, div_lt_one (Real.log_pos one_lt_two)]
  exact Real.binEntropy_lt_log_two.2 (by norm_num)

universe u

/-- A fair coin in any universe. -/
def coinLaw : Measure (ULift.{u} Bool) :=
  (2⁻¹ : ENNReal) • Measure.dirac ⟨true⟩ + (2⁻¹ : ENNReal) • Measure.dirac ⟨false⟩

instance : IsProbabilityMeasure coinLaw.{u} :=
  ⟨by simp [coinLaw, ENNReal.inv_two_add_inv_two]⟩

theorem measurable_coin : Measurable fun ω : ULift.{u} Bool => ω.down := measurable_down

theorem coinLaw_true : coinLaw.{u}.real {ω | ω.down = true} = 1 / 2 := by
  have h : MeasurableSet {ω : ULift.{u} Bool | ω.down = true} :=
    measurable_coin (measurableSet_singleton true)
  rw [measureReal_def, coinLaw, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply' _ h, Measure.dirac_apply' _ h]
  simp

end AdaptiveTesting
