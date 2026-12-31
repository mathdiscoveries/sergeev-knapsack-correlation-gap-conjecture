/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Game
public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Mix
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The initial chain

This file replaces Lemma 5 and the first half of Lemma 6 of the written proof. Every item `i` is eligible for the
chain with probability `b i`, independently. The private times and the clocks of the written proof are replaced by a
differential inequality for the mean value of the chain when each item is absent, present or eligible with the
probabilities `chainWeight`. In this law an item is available at time `t` with probability exactly
`present`. This is the lower bound for `D_i(t)` in Lemma 6, used here in place of `D_i(t)`.
The result is `Game.chain_value`.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset

/-- The probability, in the law `chainWeight`, that an item with the eligibility `b` and the exit rate `u` is still
available at time `t`, for `0 ≤ u ≤ b ≤ 1` and `0 ≤ t ≤ 1`. In Lemma 6 of the written proof it is a lower bound for
`D_i(t)`. -/
def present (b u t : ℝ) : ℝ := 1 - b * t + u * (t - b * t ^ 2 / 2)

/-- The probabilities that the item is absent (`0`), available but not eligible (`1`), and available and eligible (`2`)
at time `t`. -/
def chainWeight (b u t : ℝ) : Fin 3 → ℝ :=
  ![1 - present b u t, (1 - b) * (1 + u * t), b * (1 - t + u * (t - t ^ 2 / 2))]

/-- The derivatives of `chainWeight`. -/
def chainWeight' (b u t : ℝ) : Fin 3 → ℝ :=
  ![-((1 - b) * u) - b * (-1 + u * (1 - t)), (1 - b) * u, b * (-1 + u * (1 - t))]

theorem chainWeight_zero (b u t : ℝ) : chainWeight b u t 0 = 1 - present b u t := rfl

theorem chainWeight_one (b u t : ℝ) : chainWeight b u t 1 = (1 - b) * (1 + u * t) := rfl

theorem chainWeight_two (b u t : ℝ) : chainWeight b u t 2 = b * (1 - t + u * (t - t ^ 2 / 2)) := rfl

theorem chainWeight'_zero (b u t : ℝ) :
    chainWeight' b u t 0 = -((1 - b) * u) - b * (-1 + u * (1 - t)) := rfl

theorem chainWeight'_one (b u t : ℝ) : chainWeight' b u t 1 = (1 - b) * u := rfl

theorem chainWeight'_two (b u t : ℝ) : chainWeight' b u t 2 = b * (-1 + u * (1 - t)) := rfl

theorem chainWeight_sum (b u t : ℝ) : ∑ k, chainWeight b u t k = 1 := by
  rw [Fin.sum_univ_three, chainWeight_zero, chainWeight_one, chainWeight_two, present]
  ring

theorem hasDerivAt_chainWeight (b u t : ℝ) (k : Fin 3) :
    HasDerivAt (fun x => chainWeight b u x k) (chainWeight' b u t k) t := by
  have h1 := hasDerivAt_id' t
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  fin_cases k
  · refine ((((h1.const_mul b).const_sub 1).fun_add
      ((h1.fun_sub ((h2.const_mul b).div_const 2)).const_mul u)).const_sub 1).congr_deriv ?_
    simp [chainWeight']
    ring
  · refine (((h1.const_mul u).const_add 1).const_mul (1 - b)).congr_deriv ?_
    simp [chainWeight']
  · refine ((((h1.const_sub 1).fun_add ((h1.fun_sub (h2.div_const 2)).const_mul u))).const_mul b).congr_deriv ?_
    simp [chainWeight']

theorem present_facts {b u t : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hu0 : 0 ≤ u) (hub : u ≤ b) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ present b u t ∧ ∀ k, 0 ≤ chainWeight b u t k := by
  have h2 : 0 ≤ t - t ^ 2 / 2 := by nlinarith
  have h3 : 0 ≤ (1 - b) * (1 + u * t) := mul_nonneg (by linarith) (by positivity)
  have h4 : 0 ≤ b * (1 - t + u * (t - t ^ 2 / 2)) :=
    mul_nonneg hb0 (add_nonneg (by linarith) (mul_nonneg hu0 h2))
  have h5 : 0 ≤ 1 - present b u t := by
    have h6 : 1 - present b u t = (b - u) * t + u * b * t ^ 2 / 2 := by unfold present; ring
    rw [h6]
    exact add_nonneg (mul_nonneg (by linarith) h0) (by positivity)
  refine ⟨?_, fun k => ?_⟩
  · have h6 : present b u t = (1 - b) * (1 + u * t) + b * (1 - t + u * (t - t ^ 2 / 2)) := by
      unfold present; ring
    rw [h6]
    exact add_nonneg h3 h4
  · fin_cases k
    · exact h5
    · exact h3
    · exact h4

/-- An antiderivative of `e^(-2 t) (x + y t + z t²)`. -/
def expAnti (x y z t : ℝ) : ℝ :=
  -(Real.exp (-(2 * t)) * (x / 2 + y / 4 + z / 4 + (y / 2 + z / 2) * t + z / 2 * t ^ 2))

theorem hasDerivAt_exp_two (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-(2 * t))) (-2 * Real.exp (-(2 * t))) t := by
  have h1 : HasDerivAt (fun t : ℝ => -(2 * t)) (-2) t := by
    simpa using ((hasDerivAt_id' t).const_mul 2).fun_neg
  exact h1.exp.congr_deriv (by ring)

theorem hasDerivAt_expAnti (x y z t : ℝ) :
    HasDerivAt (expAnti x y z) (Real.exp (-(2 * t)) * (x + y * t + z * t ^ 2)) t := by
  have h1 := hasDerivAt_id' t
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  refine ((hasDerivAt_exp_two t).fun_mul (((h1.const_mul (y / 2 + z / 2)).const_add
    (x / 2 + y / 4 + z / 4)).fun_add (h2.const_mul (z / 2)))).fun_neg.congr_deriv ?_
  ring

/-- The integral of `present b u t * e^(-2 t)` over `t` in `[0,1]`, written with the antiderivative `expAnti`. -/
def presentMean (b u : ℝ) : ℝ := expAnti 1 (u - b) (-(u * b / 2)) 1 - expAnti 1 (u - b) (-(u * b / 2)) 0

namespace Game

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Game ι)

/-- The items that are not absent. -/
def available (σ : ι → Fin 3) : Finset ι := univ.filter fun i => σ i ≠ 0

/-- The items that are eligible. -/
def eligible (σ : ι → Fin 3) : Finset ι := univ.filter fun i => σ i = 2

theorem available_update (σ : ι → Fin 3) (i : ι) : available (Function.update σ i 0) = (available σ).erase i := by
  ext j
  by_cases h : j = i
  · subst h; simp [available]
  · simp [available, h]

theorem eligible_update (σ : ι → Fin 3) (i : ι) : eligible (Function.update σ i 0) = (eligible σ).erase i := by
  ext j
  by_cases h : j = i
  · subst h; simp [eligible]
  · simp [eligible, h]

variable {g} in
/-- The mean of a sum over the available items. -/
theorem mix_available {b u : ι → ℝ} {t : ℝ} (x : ι → ℝ) :
    mix (fun i => chainWeight (b i) (u i) t) (fun σ => ∑ j ∈ available σ, x j) =
      ∑ j, present (b j) (u j) t * x j := by
  simp only [available, sum_filter]
  rw [mix_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mix_coord (fun i => chainWeight_sum _ _ _) j fun k => if k ≠ 0 then x j else 0]
  simp [Fin.sum_univ_three, chainWeight_one, chainWeight_two, present]
  ring

/-- The rate at which the chain leads to blocks, weighted by the bounds for item `j` in these blocks. -/
def exitRate (b : ι → ℝ) (ρ : ι → ℝ → ℝ) (ρ' : ι → ℝ) (j : ι) : ℝ :=
  ∑ i, b i * g.d i / g.a i * ρ j (1 - g.a i) - g.p j * b j * ρ j (1 - g.a j) +
    (∑ i, (2 - b i / g.a i) * g.d i + 2 * (1 - ∑ i, g.d i)) * ρ' j

/-- **The value of the chain.** Suppose that for every set `J` the sum of `G i * ρ i r` over `J` is at most the
block value `B J r` for all `r ≥ 0`, and the sum of `G i * ρ' i` over `J` is at most the block value `B J 1`. If each
item is eligible with probability `b i ≤ min 1 (2 a i)`, then the
mean value of the chain is at least the sum over all items of the gain times: the term `b j (1 - e⁻²) / 2` for
the tests in the chain, the integral over the exits before the time `1`, and the contribution of the block after the
time `1`. -/
theorem chain_value {b : ι → ℝ} (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1) (hb2 : ∀ i, b i ≤ 2 * g.a i)
    {ρ : ι → ℝ → ℝ} {ρ' : ι → ℝ} (hρ : ∀ J r, 0 ≤ r → ∑ i ∈ J, g.G i * ρ i r ≤ g.B J r)
    (hρ' : ∀ J, ∑ i ∈ J, g.G i * ρ' i ≤ g.B J 1) :
    ∑ j, g.G j * (b j * ((1 - Real.exp (-2)) / 2) + g.exitRate b ρ ρ' j * presentMean (b j) (g.p j * b j) +
        Real.exp (-2) * (ρ' j * present (b j) (g.p j * b j) 1)) ≤
      mix (fun i => chainWeight (b i) (g.p i * b i) 0) fun σ => g.A (available σ) (eligible σ) := by
  set u : ι → ℝ := fun i => g.p i * b i with hu
  have hu0 : ∀ i, 0 ≤ u i := fun i => mul_nonneg (g.p_pos i).le (hb0 i)
  have hub : ∀ i, u i ≤ b i := fun i => mul_le_of_le_one_left (hb0 i) (g.p_le i)
  let w : ℝ → ι → Fin 3 → ℝ := fun t i => chainWeight (b i) (u i) t
  let F : (ι → Fin 3) → ℝ := fun σ => g.A (available σ) (eligible σ)
  have hw1 : ∀ t i, ∑ k, w t i k = 1 := fun t i => chainWeight_sum _ _ _
  have hwf := fun t (h0 : 0 ≤ t) (h1 : t ≤ 1) i => present_facts (hb0 i) (hb1 i) (hu0 i) (hub i) h0 h1
  have hw0 : ∀ t, 0 ≤ t → t ≤ 1 → ∀ i k, 0 ≤ w t i k := fun t h0 h1 i => (hwf t h0 h1 i).2
  let M : ℝ → ℝ := fun t => mix (w t) F
  let M' : ℝ → ℝ := fun t => ∑ i, mix (w t) fun σ => ∑ k, chainWeight' (b i) (u i) t k * F (Function.update σ i k)
  have hM : ∀ t, HasDerivAt M (M' t) t := fun t =>
    hasDerivAt_mix (fun i k => hasDerivAt_chainWeight (b i) (u i) t k) (hw1 t) F
  let P : ℝ → ι → ℝ := fun t j => present (b j) (u j) t
  -- the change of one item
  have hone : ∀ t, 0 ≤ t → t ≤ 1 → ∀ i,
      mix (w t) (fun σ => ∑ k, chainWeight' (b i) (u i) t k * F (Function.update σ i k)) ≤
        u i * M t - b i * g.G i - u i * (∑ j, P t j * (g.G j * ρ j (1 - g.a i)) -
          P t i * (g.G i * ρ i (1 - g.a i))) := by
    intro t h0 h1 i
    have hpt : ∀ σ, ∑ k, chainWeight' (b i) (u i) t k * F (Function.update σ i k) ≤
        u i * (∑ k, w t i k * F (Function.update σ i k)) +
          (-(b i * g.G i) + -(u i) * (∑ j ∈ available σ, g.G j * ρ j (1 - g.a i) -
            (if σ i ≠ 0 then g.G i * ρ i (1 - g.a i) else 0))) := by
      intro σ
      have e0 : available (Function.update σ i 0) = (available (Function.update σ i 2)).erase i := by
        rw [← available_update]; simp
      have e1 : eligible (Function.update σ i 0) = (eligible (Function.update σ i 2)).erase i := by
        rw [← eligible_update]; simp
      have e2 : available (Function.update σ i 0) = (available (Function.update σ i 1)).erase i := by
        rw [← available_update]; simp
      have e3 : eligible (Function.update σ i 0) = (eligible (Function.update σ i 1)).erase i := by
        rw [← eligible_update]; simp
      have h2 := g.chain (J := available (Function.update σ i 2)) (C := eligible (Function.update σ i 2)) (i := i)
        (by simp [available]) (by simp [eligible])
      have h3 := g.A_mono (available (Function.update σ i 1)) (eligible (Function.update σ i 1)) i
      have h4 := g.A_mono (available (Function.update σ i 2)) (eligible (Function.update σ i 2)) i
      rw [← e0, ← e1] at h2 h4
      rw [← e2, ← e3] at h3
      have h5 := hρ (available (Function.update σ i 0)) (1 - g.a i) (by linarith [g.a_le i])
      have h6 : ∑ j ∈ available (Function.update σ i 0), g.G j * ρ j (1 - g.a i) =
          ∑ j ∈ available σ, g.G j * ρ j (1 - g.a i) - (if σ i ≠ 0 then g.G i * ρ i (1 - g.a i) else 0) := by
        rw [available_update]
        by_cases hi : i ∈ available σ
        · have h7 : σ i ≠ 0 := by simpa [available] using hi
          rw [ite_eq_left h7, ← add_sum_erase _ _ hi]
          ring
        · have h7 : ¬ σ i ≠ 0 := by simpa [available] using hi
          rw [ite_eq_right h7, erase_eq_of_notMem hi, sub_zero]
      rw [h6] at h5
      have h8 := mul_le_mul_of_nonneg_left h5 (hu0 i)
      have h9 := mul_le_mul_of_nonneg_left h2 (hb0 i)
      -- the weights
      have w1 : (1 - b i) * u i ≤ u i * ((1 - b i) * (1 + u i * t)) := by
        have := mul_nonneg (mul_nonneg (sub_nonneg.2 (hb1 i)) (hu0 i)) (mul_nonneg (hu0 i) h0)
        linarith
      have w2 : b i * (-1 + u i * (1 - t)) ≤ -b i + u i * (b i * (1 - t + u i * (t - t ^ 2 / 2))) := by
        have h10 : 0 ≤ t - t ^ 2 / 2 := by nlinarith
        have := mul_nonneg (mul_nonneg (hu0 i) (hb0 i)) (mul_nonneg (hu0 i) h10)
        linarith
      have k1 := mul_le_mul_of_nonneg_right w1 (sub_nonneg.2 h3)
      have k2 := mul_le_mul_of_nonneg_right w2 (sub_nonneg.2 h4)
      have k3 : u i = g.p i * b i := rfl
      simp only [w, F, Fin.sum_univ_three, chainWeight_zero, chainWeight_one, chainWeight_two, chainWeight'_zero,
        chainWeight'_one, chainWeight'_two, present] at k1 k2 h8 h9 ⊢
      set F0 := g.A (available (Function.update σ i 0)) (eligible (Function.update σ i 0))
      set F1 := g.A (available (Function.update σ i 1)) (eligible (Function.update σ i 1))
      set F2 := g.A (available (Function.update σ i 2)) (eligible (Function.update σ i 2))
      set S := ∑ j ∈ available σ, g.G j * ρ j (1 - g.a i) - (if σ i ≠ 0 then g.G i * ρ i (1 - g.a i) else 0)
      have h11 : b i * (g.G i + (g.p i * g.B (available (Function.update σ i 0)) (1 - g.a i) + (1 - g.p i) * F0)) =
          b i * g.G i + (u i * g.B (available (Function.update σ i 0)) (1 - g.a i) + (b i - u i) * F0) := by
        rw [k3]; ring
      rw [h11] at h9
      linarith
    refine (mix_mono (hw0 t h0 h1) hpt).trans (le_of_eq ?_)
    rw [mix_add, mix_const_mul, ← mix_split (w t) i (hw1 t i), mix_add, mix_const (hw1 t), mix_const_mul, mix_sub,
      mix_available, mix_coord (hw1 t) i fun k => if k ≠ 0 then g.G i * ρ i (1 - g.a i) else 0]
    have h7 : ∑ k, w t i k * (if k ≠ 0 then g.G i * ρ i (1 - g.a i) else 0) =
        P t i * (g.G i * ρ i (1 - g.a i)) := by
      simp [Fin.sum_univ_three, w, P, chainWeight_one, chainWeight_two, present]
      ring
    rw [h7]
    simp only [M, P]
    ring
  -- blocks inside the chain
  have hblock : ∀ t, 0 ≤ t → t ≤ 1 → ∀ i, ∑ j, P t j * (g.G j * ρ j (1 - g.a i)) ≤ M t := fun t h0 h1 i => by
    simp only [P]
    rw [← mix_available]
    refine mix_mono (hw0 t h0 h1) fun σ => (hρ _ _ (by linarith [g.a_le i])).trans ?_
    exact (g.B_cap _ (by linarith [g.a_pos i])).trans (g.stop _ _)
  have hfull : ∀ t, 0 ≤ t → t ≤ 1 → ∑ j, P t j * (g.G j * ρ' j) ≤ M t := fun t h0 h1 => by
    simp only [P]
    rw [← mix_available]
    exact mix_mono (hw0 t h0 h1) fun σ => (hρ' _).trans (g.stop _ _)
  have hrate : ∀ i, 0 ≤ b i * g.d i / g.a i - u i ∧ 0 ≤ (2 - b i / g.a i) * g.d i := fun i => by
    have ha := g.a_pos i
    constructor
    · have h2 := mul_le_mul_of_nonneg_left (g.load i) (hb0 i)
      rw [sub_nonneg, le_div_iff₀ ha]
      have h3 : u i * g.a i = b i * (g.a i * g.p i) := by simp only [hu]; ring
      rw [h3]; exact h2
    · refine mul_nonneg ?_ (g.d_pos i).le
      rw [sub_nonneg, div_le_iff₀ ha]
      exact hb2 i
  set X : ι → ℝ := g.exitRate b ρ ρ' with hX
  have hder : ∀ t, 0 ≤ t → t ≤ 1 → M' t - 2 * M t ≤ -∑ j, g.G j * (b j + X j * P t j) := by
    intro t h0 h1
    have h2 : M' t ≤ ∑ i, (u i * M t - b i * g.G i - u i * (∑ j, P t j * (g.G j * ρ j (1 - g.a i)) -
        P t i * (g.G i * ρ i (1 - g.a i)))) := sum_le_sum fun i _ => hone t h0 h1 i
    have h3 : ∑ i, (b i * g.d i / g.a i - u i) * ∑ j, P t j * (g.G j * ρ j (1 - g.a i)) ≤
        ∑ i, (b i * g.d i / g.a i - u i) * M t :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hblock t h0 h1 i) (hrate i).1
    have hK0 : 0 ≤ ∑ i, (2 - b i / g.a i) * g.d i + 2 * (1 - ∑ i, g.d i) :=
      add_nonneg (sum_nonneg fun i _ => (hrate i).2) (by linarith [g.sum_load])
    have h4 := mul_le_mul_of_nonneg_left (hfull t h0 h1) hK0
    set K := ∑ i, (2 - b i / g.a i) * g.d i + 2 * (1 - ∑ i, g.d i) with hK
    have h5 : (∑ i, u i) + ∑ i, (b i * g.d i / g.a i - u i) + K = 2 := by
      have : ∀ i, (2 - b i / g.a i) * g.d i = 2 * g.d i - b i * g.d i / g.a i := fun i => by ring
      rw [hK]
      simp only [this, sum_sub_distrib, ← mul_sum]
      ring
    have h6 : ∑ j, g.G j * (b j + X j * P t j) = ∑ j, b j * g.G j +
        (∑ i, b i * g.d i / g.a i * ∑ j, P t j * (g.G j * ρ j (1 - g.a i))) -
          ∑ i, u i * (P t i * (g.G i * ρ i (1 - g.a i))) + K * ∑ j, P t j * (g.G j * ρ' j) := by
      simp only [mul_sum]
      rw [sum_comm, ← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have h7 : ∑ i, b i * g.d i / g.a i * (P t j * (g.G j * ρ j (1 - g.a i))) =
          P t j * g.G j * ∑ i, b i * g.d i / g.a i * ρ j (1 - g.a i) := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
      rw [h7, hX, exitRate, ← hK]
      simp only [hu]
      ring
    rw [h6]
    simp only [mul_sub, sub_mul, sum_sub_distrib, ← sum_mul] at h2 h3
    have h8 : 2 * M t = ((∑ i, u i) + ∑ i, (b i * g.d i / g.a i - u i) + K) * M t := by rw [h5]
    rw [h8, sum_sub_distrib]
    linarith
  -- integration
  let Q : ℝ → ι → ℝ := fun t j => b j * expAnti 1 0 0 t + X j * expAnti 1 (u j - b j) (-(u j * b j / 2)) t
  let Φ : ℝ → ℝ := fun t => Real.exp (-(2 * t)) * M t + ∑ j, g.G j * Q t j
  have hΦ : ∀ t, HasDerivAt Φ (Real.exp (-(2 * t)) * ((M' t - 2 * M t) + ∑ j, g.G j * (b j + X j * P t j))) t := by
    intro t
    have h2 := ((hasDerivAt_exp_two t).fun_mul (hM t)).fun_add
      (HasDerivAt.fun_sum (u := univ) fun j _ => (((hasDerivAt_expAnti 1 0 0 t).const_mul (b j)).fun_add
        ((hasDerivAt_expAnti 1 (u j - b j) (-(u j * b j / 2)) t).const_mul (X j))).const_mul (g.G j))
    refine h2.congr_deriv ?_
    have h3 : ∑ j, g.G j * (b j * (Real.exp (-(2 * t)) * (1 + 0 * t + 0 * t ^ 2)) +
        X j * (Real.exp (-(2 * t)) * (1 + (u j - b j) * t + -(u j * b j / 2) * t ^ 2))) =
        Real.exp (-(2 * t)) * ∑ j, g.G j * (b j + X j * P t j) := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp only [P, present]
      ring
    rw [h3]
    ring
  have hend := end_le_start (fun t _ _ => hΦ t) fun t h0 h1 =>
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hder t h0 h1])
  have hlast := mul_le_mul_of_nonneg_left (hfull 1 zero_le_one le_rfl) (Real.exp_pos (-2)).le
  simp only [Φ] at hend
  rw [mul_one, mul_zero, neg_zero, Real.exp_zero, one_mul] at hend
  have hsum : ∑ j, g.G j * (b j * ((1 - Real.exp (-2)) / 2) + X j * presentMean (b j) (u j) +
      Real.exp (-2) * (ρ' j * present (b j) (u j) 1)) =
      ∑ j, g.G j * Q 1 j - ∑ j, g.G j * Q 0 j + Real.exp (-2) * ∑ j, P 1 j * (g.G j * ρ' j) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [Q, P, presentMean]
    have h2 : expAnti 1 0 0 1 - expAnti 1 0 0 0 = (1 - Real.exp (-2)) / 2 := by
      simp [expAnti]; ring
    rw [← h2]
    ring
  rw [hsum]
  linarith

end Game

end AdaptiveTesting
