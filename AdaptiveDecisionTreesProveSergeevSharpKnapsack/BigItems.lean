/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Maxima
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The offline knapsack with unit values and sizes above one half

If every size lies in `(1/2, 1]`, a feasible set has at most one item. With unit values the largest value is then `1`
if the random set `R` is not empty and `0` otherwise, so its expectation is `1 - ∏ i, (1 - z i)`. The sharpness
examples of the written proof use this.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset

variable {n : ℕ}

theorem bestValue_big {a : Fin n → ℝ} (h0 : ∀ i, 1 / 2 < a i) (h1 : ∀ i, a i ≤ 1) (R : Finset (Fin n)) :
    bestValue a (fun _ => 1) R = if R = ∅ then 0 else 1 := by
  obtain ⟨⟨B, ⟨hB, ha⟩, h⟩, hmax⟩ := bestValue_isGreatest a (fun _ => 1) R
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  have hcard : B.card ≤ 1 := by
    refine card_le_one.2 fun i hi j hj => ?_
    by_contra hij
    have h2 : ∑ k ∈ {i, j}, a k ≤ ∑ k ∈ B, a k :=
      sum_le_sum_of_subset_of_nonneg (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> assumption)
        fun k _ _ => by linarith [h0 k]
    rw [sum_pair hij] at h2
    linarith [h0 i, h0 j]
  split_ifs with hR
  · subst hR
    rw [← h, subset_empty.1 hB]
    simp
  · obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hR
    refine le_antisymm ?_ (hmax ⟨{i}, ⟨by simpa using hi, by simpa using h1 i⟩, by simp⟩)
    rw [← h]
    exact_mod_cast hcard

theorem expectedBest_big {a : Fin n → ℝ} (h0 : ∀ i, 1 / 2 < a i) (h1 : ∀ i, a i ≤ 1) (z : Fin n → ℝ) :
    expectedBest a (fun _ => 1) z = 1 - ∏ i, (1 - z i) := by
  have h2 : (fun x : Fin n → Bool => bestValue a (fun _ => 1) (sampled x)) =
      fun x => 1 + -1 * ∏ i, (if x i = true then 0 else 1) := by
    funext x
    rw [bestValue_big h0 h1]
    by_cases h : ∃ i, x i = true
    · obtain ⟨i, hi⟩ := h
      rw [prod_eq_zero (mem_univ i) (by simp [hi]), ite_eq_right]
      · simp
      · exact ne_empty_of_mem (by simpa [sampled] using hi : i ∈ sampled x)
    · simp only [not_exists] at h
      simp [sampled, h]
  have h3 := expect_prod z fun _ b => if b = true then 0 else 1
  rw [expectedBest, h2, expect_add, expect_const, expect_const_mul, h3]
  simp
  ring

end AdaptiveTesting
