/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Product mixtures

`mix w F` is the sum of `F σ` over all states `σ : ι → κ`, weighted by the products `∏ i, w i (σ i)`. If every row
`w i` is a probability vector, this is the mean of `F` when the coordinates of `σ` are independent. The weights
may depend on a time. The derivative of the mixture changes one coordinate at a time, see `hasDerivAt_mix`. The
written proof has random clocks and priorities at the places where this file is used.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The sum of `F` over all states, weighted by the product of the weights `w i (σ i)`. -/
def mix (w : ι → κ → ℝ) (F : (ι → κ) → ℝ) : ℝ := ∑ σ, (∏ i, w i (σ i)) * F σ

theorem mix_prod (w f : ι → κ → ℝ) :
    mix w (fun σ => ∏ i, f i (σ i)) = ∏ i, ∑ k, w i k * f i k := by
  classical
  have h := Finset.prod_univ_sum (fun _ : ι => (univ : Finset κ)) (fun i k => w i k * f i k)
  rw [Fintype.piFinset_univ] at h
  rw [h]
  exact sum_congr rfl fun σ _ => prod_mul_distrib.symm

theorem mix_one {w : ι → κ → ℝ} (h : ∀ i, ∑ k, w i k = 1) : mix w (fun _ => 1) = 1 := by
  have := mix_prod w fun _ _ => 1
  simpa [h] using this

theorem mix_add (w : ι → κ → ℝ) (F G : (ι → κ) → ℝ) :
    mix w (fun σ => F σ + G σ) = mix w F + mix w G := by
  simp only [mix, mul_add, sum_add_distrib]

theorem mix_const_mul (w : ι → κ → ℝ) (c : ℝ) (F : (ι → κ) → ℝ) :
    mix w (fun σ => c * F σ) = c * mix w F := by
  simp only [mix, mul_sum]
  exact sum_congr rfl fun σ _ => by ring

theorem mix_sub (w : ι → κ → ℝ) (F G : (ι → κ) → ℝ) :
    mix w (fun σ => F σ - G σ) = mix w F - mix w G := by
  simp only [mix, mul_sub, sum_sub_distrib]

theorem mix_sum {τ : Type*} (s : Finset τ) (w : ι → κ → ℝ) (F : τ → (ι → κ) → ℝ) :
    mix w (fun σ => ∑ x ∈ s, F x σ) = ∑ x ∈ s, mix w (F x) := by
  simp only [mix, mul_sum]
  exact sum_comm

theorem mix_const {w : ι → κ → ℝ} (h : ∀ i, ∑ k, w i k = 1) (c : ℝ) : mix w (fun _ => c) = c := by
  have := mix_const_mul w c fun _ => 1
  rw [mix_one h, mul_one] at this
  simpa using this

theorem mix_mono {w : ι → κ → ℝ} (h : ∀ i k, 0 ≤ w i k) {F G : (ι → κ) → ℝ} (hFG : ∀ σ, F σ ≤ G σ) :
    mix w F ≤ mix w G :=
  sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hFG σ) (prod_nonneg fun i _ => h i _)

theorem mix_nonneg {w : ι → κ → ℝ} (h : ∀ i k, 0 ≤ w i k) {F : (ι → κ) → ℝ} (hF : ∀ σ, 0 ≤ F σ) :
    0 ≤ mix w F :=
  sum_nonneg fun σ _ => mul_nonneg (prod_nonneg fun i _ => h i _) (hF σ)

/-- A mixture is at most the largest value. -/
theorem exists_mix_le {w : ι → κ → ℝ} (h : ∀ i k, 0 ≤ w i k) (h1 : ∀ i, ∑ k, w i k = 1)
    (F : (ι → κ) → ℝ) : ∃ σ, mix w F ≤ F σ := by
  by_contra hc
  push Not at hc
  have hne : ∃ σ : ι → κ, 0 < ∏ i, w i (σ i) := by
    by_contra hz
    push Not at hz
    have : mix w (fun _ => 1) ≤ 0 := sum_nonpos fun σ _ => by simpa using hz σ
    rw [mix_one h1] at this
    linarith
  obtain ⟨σ, hσ⟩ := hne
  have h2 : mix w F < mix w fun _ => mix w F :=
    sum_lt_sum (fun τ _ => mul_le_mul_of_nonneg_left (hc τ).le (prod_nonneg fun i _ => h i _))
      ⟨σ, mem_univ _, mul_lt_mul_of_pos_left (hc σ) hσ⟩
  rw [mix_const h1] at h2
  exact lt_irrefl _ h2

/-- Replacing one row of the weights is the same as drawing that coordinate again from the new row. -/
theorem mix_update (w : ι → κ → ℝ) (i : ι) (v : κ → ℝ) (h : ∑ k, w i k = 1) (F : (ι → κ) → ℝ) :
    mix (Function.update w i v) F = mix w fun σ => ∑ k, v k * F (Function.update σ i k) := by
  have hr : ∀ (u : ι → κ → ℝ) (σ : ι → κ),
      ∏ j, u j (σ j) = u i (σ i) * ∏ j ∈ univ.erase i, u j (σ j) :=
    fun u σ => (mul_prod_erase univ _ (mem_univ i)).symm
  have hrest : ∀ σ k, ∏ j ∈ univ.erase i, w j (Function.update σ i k j) =
      ∏ j ∈ univ.erase i, w j (σ j) := fun σ k => prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  let e : κ × (ι → κ) ≃ κ × (ι → κ) :=
    { toFun := fun x => (x.2 i, Function.update x.2 i x.1)
      invFun := fun x => (x.2 i, Function.update x.2 i x.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp }
  have h1 : mix (Function.update w i v) F =
      ∑ x : κ × (ι → κ), w i x.1 * (v (x.2 i) * (∏ j ∈ univ.erase i, w j (x.2 j)) * F x.2) := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum]
    rw [← sum_mul, h, one_mul]
    refine sum_congr rfl fun σ _ => ?_
    rw [hr, Function.update_self]
    congr 2
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [h1, ← Equiv.sum_comp e, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [e, Equiv.coe_fn_mk, Function.update_self]
  rw [hrest, hr]
  ring

/-- Averaging over one coordinate first. -/
theorem mix_split (w : ι → κ → ℝ) (i : ι) (h : ∑ k, w i k = 1) (F : (ι → κ) → ℝ) :
    mix w F = mix w fun σ => ∑ k, w i k * F (Function.update σ i k) := by
  have := mix_update w i (w i) h F
  rwa [Function.update_eq_self] at this

/-- The mean of a function of one coordinate. -/
theorem mix_coord {w : ι → κ → ℝ} (h : ∀ i, ∑ k, w i k = 1) (i : ι) (f : κ → ℝ) :
    mix w (fun σ => f (σ i)) = ∑ k, w i k * f k := by
  rw [mix_split w i (h i)]
  simp only [Function.update_self]
  exact mix_const h _

/-- The derivative of a mixture whose weights depend on the time. -/
theorem hasDerivAt_mix {w : ℝ → ι → κ → ℝ} {w' : ι → κ → ℝ} {t : ℝ}
    (hw : ∀ i k, HasDerivAt (fun x => w x i k) (w' i k) t) (h : ∀ i, ∑ k, w t i k = 1)
    (F : (ι → κ) → ℝ) :
    HasDerivAt (fun x => mix (w x) F)
      (∑ i, mix (w t) fun σ => ∑ k, w' i k * F (Function.update σ i k)) t := by
  have h1 : HasDerivAt (fun x => mix (w x) F)
      (∑ σ : ι → κ, (∑ i, (∏ j ∈ univ.erase i, w t j (σ j)) • w' i (σ i)) * F σ) t := by
    refine HasDerivAt.fun_sum fun σ _ => HasDerivAt.mul_const ?_ _
    exact HasDerivAt.fun_finsetProd fun i _ => hw i (σ i)
  refine h1.congr_deriv ?_
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mix_update _ _ _ (h i), mix]
  refine sum_congr rfl fun σ _ => ?_
  rw [← mul_prod_erase univ (fun j => Function.update (w t) i (w' i) j (σ j)) (mem_univ i),
    Function.update_self, smul_eq_mul, mul_comm (w' i (σ i))]
  congr 2
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- A mixture whose weights are concentrated on one state. -/
theorem mix_pure [DecidableEq κ] {w : ι → κ → ℝ} (σ : ι → κ) (h : ∀ i k, w i k = if k = σ i then 1 else 0)
    (F : (ι → κ) → ℝ) : mix w F = F σ := by
  rw [mix, sum_eq_single σ]
  · simp [h]
  · intro τ _ hτ
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hτ
    rw [prod_eq_zero (mem_univ i) (by rw [h, ite_eq_right hi]), zero_mul]
  · intro hσ
    exact absurd (mem_univ σ) hσ

/-- A function on `[0,1]` whose derivative is nowhere positive does not end above its start. -/
theorem end_le_start {Φ Φ' : ℝ → ℝ} (h : ∀ t, 0 ≤ t → t ≤ 1 → HasDerivAt Φ (Φ' t) t)
    (h' : ∀ t, 0 ≤ t → t ≤ 1 → Φ' t ≤ 0) : Φ 1 ≤ Φ 0 := by
  have hanti : AntitoneOn Φ (Set.Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun t ht => (h t ht.1 ht.2).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · rw [interior_Icc] at ht
      exact (h t ht.1.le ht.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(h t ht.1.le ht.2.le).deriv]
      exact h' t ht.1.le ht.2.le
  exact hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one

end AdaptiveTesting
