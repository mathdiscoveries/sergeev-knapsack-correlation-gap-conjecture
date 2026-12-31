/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.BigItems
public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Offline
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The constant is sharp

This is the part of Section 5 of the written proof on sharpness. It uses `n` equal items with a size `s` just above
`1 / 2` and the mean `q = 1 / (n * s)`, the family of Sergeev's Example 4.1. At most one selected item fits, so the
offline optimum is the probability `1 - (1 - q) ^ n` that some bit is `1`, and it also bounds the expected number of
tested items with the outcome `1`. Relative to `n * q` this tends to `s * (1 - exp (-(1 / s)))`, which tends to
`(1 - e⁻²) / 2` for `s → 1 / 2`.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset Filter Topology

/-- The parameters of the family for a given `b` above the constant. -/
theorem exists_family {b : ℝ} (hb : sharpConst < b) : ∃ (n : ℕ) (s q : ℝ), 1 ≤ n ∧ 1 / 2 < s ∧ s ≤ 1 ∧ 0 < q ∧
    q ≤ 1 ∧ (n : ℝ) * s * q ≤ 1 ∧ 1 - (1 - q) ^ n < b * (n * q) := by
  have h1 : ∃ s : ℝ, 1 / 2 < s ∧ s ≤ 1 ∧ s * (1 - Real.exp (-(1 / s))) < b := by
    have hcont : ContinuousAt (fun s : ℝ => s * (1 - Real.exp (-(1 / s)))) (1 / 2) :=
      continuousAt_id.mul (continuousAt_const.sub (Real.continuous_exp.continuousAt.comp
        (continuousAt_const.div continuousAt_id (by norm_num)).neg))
    have hval : (1 / 2 : ℝ) * (1 - Real.exp (-(1 / (1 / 2)))) < b := by
      have : (1 / 2 : ℝ) * (1 - Real.exp (-(1 / (1 / 2)))) = sharpConst := by
        unfold sharpConst
        norm_num
        ring
      rwa [this]
    obtain ⟨u, hu, hsub⟩ := (mem_nhdsGE_iff_exists_Ico_subset).1
      (mem_nhdsWithin_of_mem_nhds (hcont.eventually (gt_mem_nhds hval)))
    refine ⟨min 1 ((1 / 2 + u) / 2), lt_min (by norm_num) ?_, min_le_left _ _, hsub ⟨?_, ?_⟩⟩
    · linarith [Set.mem_Ioi.1 hu]
    · exact le_min (by norm_num) (by linarith [Set.mem_Ioi.1 hu])
    · exact (min_le_right _ _).trans_lt (by linarith [Set.mem_Ioi.1 hu])
  obtain ⟨s, hs, hs1, h⟩ := h1
  have hs0 : 0 < s := by linarith
  have hlim : Tendsto (fun n : ℕ => s * (1 - (1 + -(1 / s) / (n : ℝ)) ^ n)) atTop
      (𝓝 (s * (1 - Real.exp (-(1 / s))))) :=
    (tendsto_const_nhds.sub (Real.tendsto_one_add_div_pow_exp _)).const_mul s
  obtain ⟨n, hn, hn2⟩ := ((hlim.eventually (gt_mem_nhds h)).and (eventually_ge_atTop 2)).exists
  have hn0 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hns : 1 ≤ (n : ℝ) * s := by nlinarith
  have hpos : 0 < (n : ℝ) * s := by linarith
  refine ⟨n, s, 1 / (n * s), by omega, hs, hs1, by positivity, (div_le_one hpos).2 hns, ?_, ?_⟩
  · rw [mul_one_div, div_self hpos.ne']
  · have h2 : (n : ℝ) * (1 / (n * s)) = 1 / s := by field_simp
    have h3 : 1 + -(1 / s) / (n : ℝ) = 1 - 1 / (n * s) := by field_simp; ring
    rw [h3] at hn
    rw [h2, mul_one_div, lt_div_iff₀ hs0]
    linarith

theorem expectedBest_family {n : ℕ} {s q : ℝ} (h0 : 1 / 2 < s) (h1 : s ≤ 1) :
    expectedBest (fun _ : Fin n => s) (fun _ => 1) (fun _ => q) = 1 - (1 - q) ^ n := by
  rw [expectedBest_big (fun _ => h0) (fun _ => h1), prod_const, card_univ, Fintype.card_fin]

/-- For the family no distribution on the trees tests every item with probability at least `b`. -/
theorem family_testing {b : ℝ} {n : ℕ} {s q : ℝ} (hs : 1 / 2 < s) (hs1 : s ≤ 1) (hq : 0 < q) (hq1 : q ≤ 1)
    (h : 1 - (1 - q) ^ n < b * (n * q)) (μ : PMF (DTree n)) (hμ : ∀ T ∈ μ.support, T.IsKnapsackTree fun _ => s) :
    ∃ i, testProb (fun _ => q) μ i < b := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  have h1 := sum_testProb_le (fun _ : Fin n => q) (finite_knapsackTree fun _ => s) (g := fun _ => q)
    (V := 1 - (1 - q) ^ n) hμ fun T hT => by
      have h2 := tree_le_expectedBest (a := fun _ : Fin n => s) (z := fun _ => q) (fun _ => 1)
        (fun _ => by linarith) (fun _ => hq.le) (fun _ => hq1) hT.2
      rw [expectedBest_family hs hs1] at h2
      simpa only [one_mul] using h2
  have h2 : ∑ _i : Fin n, q * b ≤ ∑ i, q * testProb (fun _ => q) μ i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcon i) hq.le
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  linarith

/-- **The testing constant is sharp.** For every `b > (1 - e⁻²) / 2` there are `n ≥ 1`, a common size `s` and a
common mean `q`, both in `(0,1]`, with `n * s * q ≤ 1`, so that the hypotheses of `knapsack_testing` hold with
`x i = 1` for all `i`. But every distribution on the trees of the knapsack model tests some item with
probability less than `b`. -/
theorem knapsack_testing_sharp (b : ℝ) (hb : sharpConst < b) :
    ∃ (n : ℕ) (s q : ℝ), 1 ≤ n ∧ 0 < s ∧ s ≤ 1 ∧ 0 < q ∧ q ≤ 1 ∧ (n : ℝ) * s * q ≤ 1 ∧
      ∀ μ : PMF (DTree n), (∀ T ∈ μ.support, T.IsKnapsackTree fun _ => s) →
        ∃ i, testProb (fun _ => q) μ i < b := by
  obtain ⟨n, s, q, hn, hs, hs1, hq, hq1, hload, h⟩ := exists_family hb
  exact ⟨n, s, q, hn, by linarith, hs1, hq, hq1, hload, family_testing hs hs1 hq hq1 h⟩

/-- **The offline constant is sharp.** For every `b > (1 - e⁻²) / 2` there are `n ≥ 1`, a common size `s` and a
common inclusion probability `q`, both in `(0,1]`, with `n * s * q ≤ 1`, such that for unit values the expected
largest value is less than `b * (n * q)`. Here `n * q` is `∑ i, v i * z i`, so the correlation gap is less
than `b`. -/
theorem offline_knapsack_sharp (b : ℝ) (hb : sharpConst < b) :
    ∃ (n : ℕ) (s q : ℝ), 1 ≤ n ∧ 0 < s ∧ s ≤ 1 ∧ 0 < q ∧ q ≤ 1 ∧ (n : ℝ) * s * q ≤ 1 ∧
      expectedBest (fun _ : Fin n => s) (fun _ => 1) (fun _ => q) < b * (n * q) ∧
      correlationGap (fun _ : Fin n => s) (fun _ => 1) (fun _ => q) < b := by
  obtain ⟨n, s, q, hn, hs, hs1, hq, hq1, hload, h⟩ := exists_family hb
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : expectedBest (fun _ : Fin n => s) (fun _ => 1) (fun _ => q) < b * (n * q) := by
    rwa [expectedBest_family hs hs1]
  refine ⟨n, s, q, hn, by linarith, hs1, hq, hq1, hload, h1, ?_⟩
  have h2 : ∑ _i : Fin n, (1 : ℝ) * q = n * q := by simp
  have h3 : 0 < (n : ℝ) * q := by positivity
  unfold correlationGap
  rw [h2, ite_eq_right h3.ne', div_lt_iff₀ h3]
  exact h1

end AdaptiveTesting
