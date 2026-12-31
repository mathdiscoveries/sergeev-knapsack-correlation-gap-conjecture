/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Counting
public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Thinning
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two exceptional events

This is Lemma 12 of the written proof. Too many enabled items, see `many_enabled_le`, and too much uncounted
information, see `much_information_le`, are both unlikely, also under the condition that a given item is enabled. Both
bounds come from exponential moments of sums of independent terms.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset

variable {n : ℕ}

theorem bern_mem {e : Fin n → ℝ} (h0 : ∀ i, 0 ≤ e i) (h1 : ∀ i, e i ≤ 1) (i : Fin n) (k : Bool) : 0 ≤ bern e i k := by
  cases k
  · simpa [bern] using h1 i
  · simpa [bern] using h0 i

/-- The exponential moment of a sum over the enabled items, on the event that item `i` is enabled. -/
theorem mix_enabled_le {e : Fin n → ℝ} (h0 : ∀ i, 0 ≤ e i) (h1 : ∀ i, e i ≤ 1) {V : Fin n → ℝ} (hV : ∀ i, 0 ≤ V i)
    (i : Fin n) : mix (bern e) (fun ρ => if ρ i = true then Real.exp (∑ j, if ρ j = true then V j else 0) else 0) ≤
      e i * Real.exp (V i) * Real.exp (∑ j, e j * (Real.exp (V j) - 1)) := by
  have h2 : (fun ρ : Fin n → Bool => if ρ i = true then Real.exp (∑ j, if ρ j = true then V j else 0) else 0) =
      fun ρ => ∏ j, (if ρ j = true then Real.exp (V j) else if j = i then 0 else 1) := by
    funext ρ
    by_cases h : ρ i = true
    · rw [ite_eq_left h, Real.exp_sum]
      refine prod_congr rfl fun j _ => ?_
      by_cases hj : ρ j = true
      · rw [ite_eq_left hj, ite_eq_left hj]
      · have : j ≠ i := fun h' => hj (h' ▸ h)
        rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right this, Real.exp_zero]
    · rw [ite_eq_right h, prod_eq_zero (mem_univ i)]
      rw [ite_eq_right h, ite_eq_left rfl]
  rw [h2, mix_prod (bern e) fun j k => if k = true then Real.exp (V j) else if j = i then 0 else 1]
  rw [← mul_prod_erase univ _ (mem_univ i)]
  have h3 : ∑ k, bern e i k * (if k = true then Real.exp (V i) else if i = i then 0 else 1) =
      e i * Real.exp (V i) := by simp [bern]
  rw [h3]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (h0 i) (Real.exp_pos _).le)
  have h4 : ∀ j, 0 ≤ e j * (Real.exp (V j) - 1) := fun j =>
    mul_nonneg (h0 j) (sub_nonneg.2 (Real.one_le_exp (hV j)))
  calc ∏ j ∈ univ.erase i, ∑ k, bern e j k * (if k = true then Real.exp (V j) else if j = i then 0 else 1)
      ≤ ∏ j ∈ univ.erase i, Real.exp (e j * (Real.exp (V j) - 1)) := by
        refine prod_le_prod₀ (fun j _ => sum_nonneg fun k _ => mul_nonneg (bern_mem h0 h1 j k) ?_) fun j hj => ?_
        · split_ifs
          · exact (Real.exp_pos _).le
          · exact le_rfl
          · exact zero_le_one
        · have h5 : ∑ k, bern e j k * (if k = true then Real.exp (V j) else if j = i then 0 else 1) =
              e j * (Real.exp (V j) - 1) + 1 := by
            simp [bern, ne_of_mem_erase hj]
            ring
          rw [h5]
          exact Real.add_one_le_exp _
    _ = Real.exp (∑ j ∈ univ.erase i, e j * (Real.exp (V j) - 1)) := (Real.exp_sum _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => h4 j)

theorem LargeBudget.sixty_four_le {S : ℕ} (h : LargeBudget S) : 64 ≤ budgetLog S := by
  linarith [h.two_le_log, h.log_lt]

/-- The probabilities of the enablements. -/
def thin (S : ℕ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i * ((budgetLog S - 32 * Real.logb 2 (budgetLog S)) / budgetLog S)

theorem thin_mem {S : ℕ} (hS : LargeBudget S) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (i : Fin n) :
    0 ≤ thin S x i ∧ thin S x i ≤ 1 := by
  have hL : 0 < budgetLog S := by linarith [hS.four_le]
  have h1 : (budgetLog S - 32 * Real.logb 2 (budgetLog S)) / budgetLog S ≤ 1 := by
    rw [div_le_one hL]
    linarith [hS.two_le_log]
  have h2 : 0 ≤ (budgetLog S - 32 * Real.logb 2 (budgetLog S)) / budgetLog S :=
    div_nonneg (by linarith [hS.log_lt]) hL.le
  exact ⟨mul_nonneg (hx i).1 h2, (mul_le_mul (hx i).2 h1 h2 zero_le_one).trans_eq (one_mul 1)⟩

/-- Too many items are enabled. -/
def Many (S : ℕ) (ρ : Fin n → Bool) : Prop :=
  (S : ℝ) - (S + 1) / budgetLog S < ∑ j, if ρ j = true then (1 : ℝ) else 0

open scoped Classical in
/-- The first exceptional event, on the event that item `i` is enabled. -/
theorem many_enabled_le {S : ℕ} (hS : LargeBudget S) {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hsum : ∑ i, x i ≤ S) (i : Fin n) :
    mix (bern (thin S x)) (fun ρ => if ρ i = true then (if Many S ρ then 1 else 0) else 0) ≤
      thin S x i * (1 / budgetLog S ^ 2) := by
  set ℓ := budgetLog S with hℓ
  have h64 : 64 ≤ ℓ := hS.sixty_four_le
  have hL : 0 < ℓ := by linarith
  set t : ℝ := 1 / (2 * ℓ) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by linarith)]; linarith
  have htL : t * ℓ = 1 / 2 := by rw [ht]; field_simp
  set B : ℝ := S - (S + 1) / ℓ with hB
  have he := thin_mem hS hx
  have hS1 : ℓ ^ 3 ≤ S := hS.cube_le
  have hS0 : (0 : ℝ) < S := (pow_pos hL 3).trans_le hS1
  have h1 : mix (bern (thin S x)) (fun ρ => if ρ i = true then (if Many S ρ then 1 else 0) else 0) ≤
      mix (bern (thin S x)) fun ρ => Real.exp (-(t * B)) *
        (if ρ i = true then Real.exp (∑ j, if ρ j = true then t else 0) else 0) := by
    refine mix_mono (bern_mem (fun j => (he j).1) fun j => (he j).2) fun ρ => ?_
    by_cases h : ρ i = true
    · rw [ite_eq_left h, ite_eq_left h, ← Real.exp_add]
      by_cases h2 : Many S ρ
      · rw [ite_eq_left h2]
        refine Real.one_le_exp ?_
        have h3 : ∑ j, (if ρ j = true then t else 0) = t * ∑ j, if ρ j = true then (1 : ℝ) else 0 := by
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by rw [mul_ite, mul_one, mul_zero]
        have h4 := mul_le_mul_of_nonneg_left (le_of_lt h2) ht0.le
        rw [h3]
        linarith
      · rw [ite_eq_right h2]
        exact (Real.exp_pos _).le
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  refine h1.trans ?_
  rw [mix_const_mul]
  have h2 := mix_enabled_le (fun j => (he j).1) (fun j => (he j).2) (V := fun _ => t) (fun _ => ht0.le) i
  refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans ?_
  have h3 : Real.exp (-(t * B)) * (thin S x i * Real.exp t * Real.exp (∑ j, thin S x j * (Real.exp t - 1))) =
      thin S x i * Real.exp (-(t * B) + t + ∑ j, thin S x j * (Real.exp t - 1)) := by
    rw [Real.exp_add, Real.exp_add]
    ring
  rw [h3]
  refine mul_le_mul_of_nonneg_left ?_ (he i).1
  have h4 : 1 / ℓ ^ 2 = Real.exp (-(2 * Real.log ℓ)) := by
    rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hL, one_div, sq]
  rw [h4]
  refine Real.exp_le_exp.2 ?_
  rw [← sum_mul]
  have h5 : ∑ j, thin S x j ≤ S - 64 * (S / ℓ) := by
    unfold thin
    rw [← sum_mul, ← hℓ]
    have h6 : (ℓ - 32 * Real.logb 2 ℓ) / ℓ ≤ 1 - 64 / ℓ := by
      rw [sub_div, div_self hL.ne']
      have : 64 / ℓ ≤ 32 * Real.logb 2 ℓ / ℓ :=
        div_le_div_of_nonneg_right (by linarith [hS.two_le_log]) hL.le
      linarith
    have h7 : 0 ≤ 1 - 64 / ℓ := by rw [sub_nonneg, div_le_one hL]; exact h64
    refine (mul_le_mul_of_nonneg_left h6 (sum_nonneg fun j _ => (hx j).1)).trans ?_
    refine (mul_le_mul_of_nonneg_right hsum h7).trans_eq ?_
    ring
  have h6 : Real.exp t - 1 ≤ t + t ^ 2 := by
    have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (abs_le.2 ⟨by linarith, ht1⟩))).2
    linarith
  have h7 : 0 ≤ Real.exp t - 1 := sub_nonneg.2 (Real.one_le_exp ht0.le)
  have h8 : (∑ j, thin S x j) * (Real.exp t - 1) ≤ (S - 64 * (S / ℓ)) * (t + t ^ 2) := by
    have h9 : 0 ≤ ∑ j, thin S x j := sum_nonneg fun j _ => (he j).1
    exact mul_le_mul h5 h6 h7 (h9.trans h5)
  set y : ℝ := S / ℓ with hy
  have hy0 : 0 < y := div_pos hS0 hL
  have hSy : (S : ℝ) = y * ℓ := by rw [hy]; field_simp
  have hB' : B = S - (y + 1 / ℓ) := by rw [hB, add_div]
  have hℓ1 : 1 / ℓ ≤ 1 := by rw [div_le_one hL]; linarith
  have hyL : ℓ ^ 2 ≤ y := by
    rw [hy, le_div_iff₀ hL]
    exact (show ℓ ^ 2 * ℓ = ℓ ^ 3 by ring).trans_le hS1
  have h10 : t ^ 2 * S = t * y / 2 := by
    rw [hSy]
    calc t ^ 2 * (y * ℓ) = t * y * (t * ℓ) := by ring
      _ = t * y / 2 := by rw [htL]; ring
  have h11 : Real.log ℓ ≤ ℓ := (Real.log_le_sub_one_of_pos hL).trans (by linarith)
  have h12 : t * ℓ ^ 2 = ℓ / 2 := by
    calc t * ℓ ^ 2 = (t * ℓ) * ℓ := by ring
      _ = ℓ / 2 := by rw [htL]; ring
  have h13 := mul_le_mul_of_nonneg_left hyL ht0.le
  have h14 : 0 ≤ t ^ 2 * y := by positivity
  have h15 : (S - 64 * y) * (t + t ^ 2) = t * S + t ^ 2 * S - 64 * (t * y) - 64 * (t ^ 2 * y) := by ring
  have h16 : t * B = t * S - t * y - t * (1 / ℓ) := by rw [hB']; ring
  have h17 : t * (1 / ℓ) ≤ t := mul_le_of_le_one_right ht0.le hℓ1
  rw [h15, h10] at h8
  rw [h16]
  linarith

theorem four_rpow_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 2) : (2 : ℝ) ^ y ≤ 1 + 3 / 2 * y := by
  have h2 := rpow_one_add_le_one_add_mul_self (s := 3) (by norm_num) (p := y / 2) (by linarith) (by linarith)
  have h3 : (2 : ℝ) ^ y = (1 + 3) ^ (y / 2) := by
    rw [show (1 + 3 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
    congr 1
    ring
  rw [h3]
  linarith

open scoped Classical in
/-- The uncounted information of the enabled items for the given eligibility. -/
def freeBits (p : Fin n → ℝ) (D : ℝ) (σ : Fin n → Fin 3) (ρ : Fin n → Bool) : ℝ :=
  ∑ j, if ρ j = true then likelyBits p j * ((if Medium p D j then 1 else 0) + if σ j = 2 then 1 else 0) else 0

open scoped Classical in
/-- The second exceptional event, on the event that item `i` is enabled. -/
theorem much_information_le {S : ℕ} (hS : LargeBudget S) {p x : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hx : x ∈ lpFeasible p S) {b : Fin n → ℝ} {D : ℝ} (hD : D = budgetLog S - 32 * Real.logb 2 (budgetLog S))
    (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1 ∧ b i ≤ 2 * bitSize p D i) (i : Fin n) :
    mix (fun i => ![0, 1 - b i, b i]) (fun σ => mix (bern (thin S x)) fun ρ =>
      if ρ i = true then (if 16 * Real.logb 2 (budgetLog S) < freeBits p D σ ρ then 1 else 0) else 0) ≤
      thin S x i * (1 / budgetLog S ^ 2) := by
  set ℓ := budgetLog S with hℓ
  have h64 : 64 ≤ ℓ := hS.sixty_four_le
  have hL : 0 < ℓ := by linarith
  have hD0 : 0 < D := by rw [hD]; linarith [hS.log_lt]
  have he := thin_mem hS hx.1
  have hl2 := Real.log_pos one_lt_two
  have hl2' : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  let m : Fin n → ℝ := fun j => if Medium p D j then 1 else 0
  let y : (Fin n → Fin 3) → Fin n → ℝ := fun σ j => likelyBits p j * (m j + if σ j = 2 then 1 else 0)
  have hβ := likelyBits_mem hp
  have hm0 : ∀ j, 0 ≤ m j ∧ m j ≤ 1 := fun j => by
    change 0 ≤ (if Medium p D j then (1 : ℝ) else 0) ∧ (if Medium p D j then (1 : ℝ) else 0) ≤ 1
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hs0 : ∀ (σ : Fin n → Fin 3) j, 0 ≤ (if σ j = 2 then (1 : ℝ) else 0) ∧ (if σ j = 2 then (1 : ℝ) else 0) ≤ 1 :=
    fun σ j => by
      split_ifs
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨le_rfl, zero_le_one⟩
  have hy0 : ∀ σ j, 0 ≤ y σ j ∧ y σ j ≤ 2 := fun σ j => by
    have h1 := add_nonneg (hm0 j).1 (hs0 σ j).1
    exact ⟨mul_nonneg (hβ j).1.le h1, (mul_le_mul (hβ j).2 (add_le_add (hm0 j).2 (hs0 σ j).2) h1 zero_le_one).trans
      (by norm_num)⟩
  have hexp : ∀ σ j, Real.exp (Real.log 2 * y σ j) ≤ 1 + 3 / 2 * y σ j := fun σ j => by
    rw [← Real.rpow_def_of_pos two_pos]
    exact four_rpow_le (hy0 σ j).1 (hy0 σ j).2
  let c : Fin n → ℝ := fun j => thin S x j * (3 / 2 * likelyBits p j)
  have hc0 : ∀ j, 0 ≤ c j ∧ c j ≤ 2 := fun j => by
    have h1 : 0 ≤ 3 / 2 * likelyBits p j := by linarith [(hβ j).1]
    exact ⟨mul_nonneg (he j).1 h1, (mul_le_mul (he j).2 (show _ ≤ (2 : ℝ) by linarith [(hβ j).2]) h1
      zero_le_one).trans_eq (one_mul 2)⟩
  -- the moment for a fixed eligibility
  have h1 : ∀ σ, mix (bern (thin S x)) (fun ρ =>
      if ρ i = true then (if 16 * Real.logb 2 ℓ < freeBits p D σ ρ then (1 : ℝ) else 0) else 0) ≤
      1 / ℓ ^ 16 * (thin S x i * 4 * Real.exp (∑ j, c j * (m j + if σ j = 2 then 1 else 0))) := fun σ => by
    have h2 : mix (bern (thin S x)) (fun ρ =>
        if ρ i = true then (if 16 * Real.logb 2 ℓ < freeBits p D σ ρ then (1 : ℝ) else 0) else 0) ≤
        mix (bern (thin S x)) fun ρ => 1 / ℓ ^ 16 *
          (if ρ i = true then Real.exp (∑ j, if ρ j = true then Real.log 2 * y σ j else 0) else 0) := by
      refine mix_mono (bern_mem (fun j => (he j).1) fun j => (he j).2) fun ρ => ?_
      by_cases h : ρ i = true
      · rw [ite_eq_left h, ite_eq_left h]
        by_cases h3 : 16 * Real.logb 2 ℓ < freeBits p D σ ρ
        · rw [ite_eq_left h3]
          have h4 : ∑ j, (if ρ j = true then Real.log 2 * y σ j else 0) = Real.log 2 * freeBits p D σ ρ := by
            unfold freeBits
            rw [mul_sum]
            exact sum_congr rfl fun j _ => by rw [mul_ite, mul_zero]
          have h5 : ℓ ^ 16 = Real.exp (Real.log 2 * (16 * Real.logb 2 ℓ)) := by
            rw [show Real.log 2 * (16 * Real.logb 2 ℓ) = (16 : ℕ) * Real.log ℓ by
              rw [Real.logb]; push_cast; field_simp, Real.exp_nat_mul, Real.exp_log hL]
          rw [h4, one_div, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hL 16), one_mul, h5]
          exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h3.le hl2.le)
        · rw [ite_eq_right h3]
          positivity
      · rw [ite_eq_right h, ite_eq_right h, mul_zero]
    refine h2.trans ?_
    rw [mix_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (mix_enabled_le (fun j => (he j).1) (fun j => (he j).2)
      (fun j => mul_nonneg hl2.le (hy0 σ j).1) i).trans ?_
    refine mul_le_mul (mul_le_mul_of_nonneg_left ((hexp σ i).trans (by linarith [(hy0 σ i).2])) (he i).1)
      (Real.exp_le_exp.2 (sum_le_sum fun j _ => ?_)) (Real.exp_pos _).le (mul_nonneg (he i).1 (by norm_num))
    refine (mul_le_mul_of_nonneg_left (show Real.exp (Real.log 2 * y σ j) - 1 ≤ 3 / 2 * y σ j by
      linarith [hexp σ j]) (he j).1).trans_eq ?_
    change thin S x j * (3 / 2 * (likelyBits p j * (m j + if σ j = 2 then 1 else 0))) =
      thin S x j * (3 / 2 * likelyBits p j) * (m j + if σ j = 2 then 1 else 0)
    ring
  -- the mean over the eligibility
  have hw0 : ∀ j k, 0 ≤ (![0, 1 - b j, b j] : Fin 3 → ℝ) k := fun j k => by
    fin_cases k
    · exact le_rfl
    · exact sub_nonneg.2 (hb j).2.1
    · exact (hb j).1
  refine (mix_mono hw0 h1).trans ?_
  rw [mix_const_mul, mix_const_mul (c := thin S x i * 4)]
  have hprod : (fun σ : Fin n → Fin 3 => Real.exp (∑ j, c j * (m j + if σ j = 2 then 1 else 0))) =
      fun σ => ∏ j, Real.exp (c j * (m j + if σ j = 2 then 1 else 0)) := by
    funext σ
    rw [Real.exp_sum]
  have hexp9 : ∀ j, Real.exp (c j) ≤ 1 + 9 * c j := fun j => by
    have h2 : Real.exp (c j) ≤ 9 := by
      have h3 : Real.exp (c j) ≤ Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith [(hc0 j).2])
      have h4 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h5 := mul_le_mul h4 h4 (Real.exp_pos 1).le (by norm_num)
      linarith
    have h3 : Real.exp (c j) - 1 ≤ c j * Real.exp (c j) := by
      have h4 := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg (c j)) (Real.exp_pos (c j)).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h4
      linarith
    linarith [mul_le_mul_of_nonneg_left h2 (hc0 j).1]
  have hmean : mix (fun i => ![0, 1 - b i, b i])
      (fun σ => Real.exp (∑ j, c j * (m j + if σ j = 2 then 1 else 0))) ≤
      Real.exp (∑ j, c j * (m j + 9 * b j)) := by
    rw [hprod, mix_prod (fun i => ![0, 1 - b i, b i]) fun j k => Real.exp (c j * (m j + if k = 2 then 1 else 0)),
      Real.exp_sum]
    refine prod_le_prod₀ (fun j _ => sum_nonneg fun k _ => mul_nonneg (hw0 j k) (Real.exp_pos _).le) fun j _ => ?_
    have h2 : ∑ k, (![0, 1 - b j, b j] : Fin 3 → ℝ) k * Real.exp (c j * (m j + if k = 2 then 1 else 0)) =
        Real.exp (c j * m j) * (1 + b j * (Real.exp (c j) - 1)) := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_mul, zero_add,
        show ((0 : Fin 3) = 2) = False by decide, show ((1 : Fin 3) = 2) = False by decide, ite_true, ite_false,
        add_zero, mul_add, mul_one, Real.exp_add]
      ring
    rw [h2, show c j * (m j + 9 * b j) = c j * m j + c j * (9 * b j) by ring, Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have h3 := mul_le_mul_of_nonneg_left (show Real.exp (c j) - 1 ≤ 9 * c j by linarith [hexp9 j]) (hb j).1
    linarith [Real.add_one_le_exp (c j * (9 * b j))]
  have hexpo : ∑ j, c j * (m j + 9 * b j) ≤ 46 := by
    have h2 : ∀ j, c j * (m j + 9 * b j) ≤ 46 / ℓ * (entropy (p j) * x j) := fun j => by
      have hr := rareBits_ge hp j
      have h3 : m j + 9 * b j ≤ 21 * (rareBits p j / D) := by
        have h4 : bitSize p D j ≤ rareBits p j / D := min_le_right _ _
        have h5 : m j ≤ 3 * (rareBits p j / D) := by
          change (if Medium p D j then (1 : ℝ) else 0) ≤ _
          split_ifs with h
          · linarith [h.1]
          · have := div_nonneg (zero_le_one.trans hr) hD0.le
            linarith
        linarith [(hb j).2.2]
      refine (mul_le_mul_of_nonneg_left h3 (hc0 j).1).trans ?_
      have h6 := likelyBits_mul_rareBits_le hp j
      have h7 : 0 ≤ likelyBits p j * rareBits p j := mul_nonneg (hβ j).1.le (zero_le_one.trans hr)
      have h8 : c j * (21 * (rareBits p j / D)) = 63 / 2 / ℓ * (likelyBits p j * rareBits p j * x j) := by
        change x j * ((ℓ - 32 * Real.logb 2 ℓ) / ℓ) * (3 / 2 * likelyBits p j) * (21 * (rareBits p j / D)) = _
        rw [← hD]
        field_simp
        ring
      have h9 : 63 / 2 * (likelyBits p j * rareBits p j) ≤ 46 * entropy (p j) := by
        have h10 := mul_le_mul_of_nonneg_right hl2'.le h7
        linarith
      rw [h8]
      calc 63 / 2 / ℓ * (likelyBits p j * rareBits p j * x j)
          = 1 / ℓ * (63 / 2 * (likelyBits p j * rareBits p j) * x j) := by ring
        _ ≤ 1 / ℓ * (46 * entropy (p j) * x j) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h9 (hx.1 j).1) (by positivity)
        _ = _ := by ring
    refine (sum_le_sum fun j _ => h2 j).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hx.2.2 (by positivity)).trans_eq ?_
    rw [← hℓ]
    field_simp
  have hlast : 1 / ℓ ^ 16 * (4 * Real.exp 46) ≤ 1 / ℓ ^ 2 := by
    have h2 : Real.exp 46 ≤ 3 ^ 46 := by
      rw [show (46 : ℝ) = (46 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) 46
    have h3 : (4 * 3 ^ 46 : ℝ) ≤ 64 ^ 14 := by norm_num
    have h4 : (64 : ℝ) ^ 14 ≤ ℓ ^ 14 := pow_le_pow_left₀ (by norm_num) h64 14
    rw [one_div, ← div_eq_inv_mul, div_le_div_iff₀ (pow_pos hL 16) (pow_pos hL 2), one_mul]
    calc 4 * Real.exp 46 * ℓ ^ 2 ≤ ℓ ^ 14 * ℓ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ℓ)
      _ = ℓ ^ 16 := by ring
  have h2 := hmean.trans (Real.exp_le_exp.2 hexpo)
  calc 1 / ℓ ^ 16 * (thin S x i * 4 * mix (fun i => ![0, 1 - b i, b i])
        (fun σ => Real.exp (∑ j, c j * (m j + if σ j = 2 then 1 else 0))))
      ≤ 1 / ℓ ^ 16 * (thin S x i * 4 * Real.exp 46) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h2 (mul_nonneg (he i).1 (by norm_num))) (by positivity)
    _ = thin S x i * (1 / ℓ ^ 16 * (4 * Real.exp 46)) := by ring
    _ ≤ thin S x i * (1 / ℓ ^ 2) := mul_le_mul_of_nonneg_left hlast (he i).1

end AdaptiveTesting
