/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Blocks
public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Chain
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From one inequality for each item to the value of the game

This is the second half of Lemma 6 of the written proof. `Covered s m` says that one policy `(l, v, y, w)` satisfies
the final inequality for all sizes of tiny and of medium items, when the total loads of these two classes are `s`
and `m`. The theorem `Game.value_ge` shows that this suffices: the mean value of the chain is at least
`(1 - e⁻²) / 2` times the sum of all gains. Lemma 9 of the written proof, that `Covered` holds for all loads, is in
`Cover.lean`.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset

/-! ## The inequality for one item -/

/-- The integral of `e^(-2 t)` over `[0,1]`. It is `(1 - e⁻²) / 2`. -/
def mom0 : ℝ := (1 - Real.exp (-2)) / 2

/-- The integral of `t e^(-2 t)` over `[0,1]`. -/
def mom1 : ℝ := (1 - 3 * Real.exp (-2)) / 4

/-- The integral of `t² e^(-2 t) / 2` over `[0,1]`. -/
def mom2 : ℝ := (1 - 5 * Real.exp (-2)) / 8

theorem exp_two_bounds : 135335 / 1000000 < Real.exp (-2) ∧ Real.exp (-2) < 135336 / 1000000 := by
  have h1 := Real.exp_one_gt_d9
  have h2 := Real.exp_one_lt_d9
  have h3 : Real.exp (-2) * (Real.exp 1 * Real.exp 1) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h4 := Real.exp_pos (-2)
  constructor <;> by_contra h <;> rw [not_lt] at h
  · have h5 : Real.exp 1 * Real.exp 1 ≤ 2.7182818286 * 2.7182818286 :=
      mul_le_mul h2.le h2.le (Real.exp_pos _).le (by norm_num)
    have h6 := mul_le_mul h h5 (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le (by norm_num)
    rw [h3] at h6
    norm_num at h6
  · have h5 : 2.7182818283 * 2.7182818283 ≤ Real.exp 1 * Real.exp 1 :=
      mul_le_mul h1.le h1.le (by norm_num) (Real.exp_pos _).le
    have h6 := mul_le_mul h h5 (by norm_num) h4.le
    rw [h3] at h6
    norm_num at h6

theorem mom_facts : 0 < mom2 ∧ mom2 < mom1 ∧ mom1 < mom0 := by
  have := exp_two_bounds
  unfold mom0 mom1 mom2
  refine ⟨by linarith, by linarith, by linarith⟩

theorem presentMean_eq (b u : ℝ) : presentMean b u = mom0 - b * mom1 + u * (mom1 - b * mom2) := by
  unfold presentMean expAnti mom0 mom1 mom2
  simp
  ring

theorem presentMean_nonneg {b u : ℝ} (hb1 : b ≤ 1) (hu : 0 ≤ u) : 0 ≤ presentMean b u := by
  obtain ⟨h1, h2, h3⟩ := mom_facts
  rw [presentMean_eq]
  have h4 : b * mom1 ≤ 1 * mom1 := mul_le_mul_of_nonneg_right hb1 (by linarith)
  have h5 : b * mom2 ≤ 1 * mom2 := mul_le_mul_of_nonneg_right hb1 h1.le
  have h6 := mul_nonneg hu (show 0 ≤ mom1 - b * mom2 by linarith)
  linarith

/-- The rate of the exits from the chain, weighted by the bounds `A`, `B` and `W` for the three kinds of blocks. -/
def exitLow (s m y w A B W : ℝ) : ℝ :=
  2 * (s * (1 - y) + m * (1 - w)) * A + 2 * (s * y + m * w) * B + (1 - s - m) * W

/-- The lower bound for the factor of the gain of one item in `Game.chain_value`. Its three terms belong to the tests in
the chain, to the blocks before the time `1`, and to the block after the time `1`. -/
def focal (b u H A B : ℝ) : ℝ :=
  b * mom0 + (H - u * B) * (mom0 - b * mom1 + u * (mom1 - b * mom2)) +
    Real.exp (-2) * (A * (1 - b + u * (1 - b / 2)))

/-- The final inequality for the items of size `a` in a class with the total load `x`, whose items are eligible with
probability `2 a c`. The number `W` bounds the mean of the exits caused by big items. -/
def SizeCovered (s m l v y w a c x : ℝ) : Prop :=
  ∃ W, (∀ r, 0 ≤ r → r < 1 / 2 → (1 - r) * W ≤ (1 - 2 * r) * rowA v s m a + rowB l s m a r) ∧
    ∀ u, 0 ≤ u → u ≤ 2 * a * c → u ≤ 2 * x * c →
      mom0 ≤ focal (2 * a * c) u (exitLow s m y w (rowA v s m a) (rowB l s m a (1 / 2)) W) (rowA v s m a)
        (rowB l s m a (1 / 2))

/-- One policy works for all sizes when the loads of the tiny and of the medium items are `s` and `m`. -/
def Covered (s m : ℝ) : Prop :=
  ∃ l v y w : ℝ, (0 ≤ l ∧ l ≤ 1) ∧ (0 ≤ v ∧ v ≤ 1) ∧ (0 ≤ y ∧ y ≤ 1) ∧ (0 ≤ w ∧ w ≤ 1) ∧
    (∀ a, 0 < a → a ≤ 1 / 3 → SizeCovered s m l v y w a y s) ∧
    ∀ a, 1 / 3 < a → a ≤ 1 / 2 → SizeCovered s m l v y w a w m

theorem envelope_nonneg {g h d : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) (h2 : d ≤ 2) : 0 ≤ envelope g h d := by
  unfold envelope
  rcases le_total (g / 2) h with h3 | h3
  · rw [max_eq_left (by linarith), zero_mul, sub_zero]
    exact mul_nonneg hg (by linarith)
  · rw [max_eq_right (by linarith)]
    have h4 : (g / 2 - h) * min d (2 - d) ≤ (g / 2 - h) * (2 - d) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
    have h5 := mul_nonneg hh (show 0 ≤ 2 - d by linarith)
    linarith

theorem mul_mu_mem {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x * mu x ∧ x * mu x ≤ 2 := by
  refine ⟨mul_nonneg hx (mu_nonneg hx), ?_⟩
  rw [mul_mu]
  linarith [mul_nonneg (show 0 ≤ 2 + x by linarith) (Real.exp_pos (-x)).le]

theorem rowA_nonneg {v s m : ℝ} (a : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hs : 0 ≤ s) (hm : 0 ≤ m) : 0 ≤ rowA v s m a := by
  have h1 : 0 ≤ 1 - v := by linarith
  have h2 := mul_mu_mem (show 0 ≤ 3 * m by linarith)
  unfold rowA
  split_ifs
  · exact add_nonneg (mul_nonneg h1 (kap_nonneg (by linarith))) (mul_nonneg hv0
      (envelope_nonneg (roomBound_nonneg _ _ _) (roomBound_nonneg _ _ _) h2.2))
  · exact add_nonneg (mul_nonneg h1 (mul_nonneg (le_max_left _ _) (kap_nonneg (by linarith))))
      (mul_nonneg hv0 (mu_nonneg (by linarith)))
  · exact le_rfl

/-- The coefficient of the tiny items in a block of residual capacity. -/
theorem tiny_factor_nonneg {l m : ℝ} (hl1 : l ≤ 1) (hm : 0 ≤ m) :
    0 ≤ 1 - l * (1 - Real.exp (-(3 * m))) := by
  have h1 := Real.exp_pos (-(3 * m))
  have h2 : Real.exp (-(3 * m)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have := mul_le_mul_of_nonneg_right hl1 (sub_nonneg.2 h2)
  linarith

theorem rowB_mono {l s m a r r' : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hs : 0 ≤ s) (hm : 0 ≤ m) (ha : 0 < a)
    (h : r ≤ r') : rowB l s m a r ≤ rowB l s m a r' := by
  unfold rowB
  split_ifs with h1 h2 h3 h4
  · refine mul_le_mul_of_nonneg_left ?_ (tiny_factor_nonneg hl1 hm)
    by_cases h5 : a < r
    · exact roomBound_mono hs le_rfl (ha.trans h5) h ha.le le_rfl
    · rw [roomBound, ite_eq_right h5]; exact roomBound_nonneg _ _ _
  · exact le_rfl
  · exact absurd ⟨h2.1, h2.2.trans h⟩ h3
  · exact mul_nonneg hl0 (kap_nonneg (by linarith))
  · exact le_rfl

namespace Game

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Game ι)

/-- The eligibility of the items under a policy. -/
def policyB (y w : ℝ) (i : ι) : ℝ :=
  if g.a i ≤ 1 / 3 then 2 * g.a i * y else if g.a i ≤ 1 / 2 then 2 * g.a i * w else 1

theorem policyB_facts {y w : ℝ} (hy : 0 ≤ y ∧ y ≤ 1) (hw : 0 ≤ w ∧ w ≤ 1) (i : ι) :
    0 ≤ g.policyB y w i ∧ g.policyB y w i ≤ 1 ∧ g.policyB y w i ≤ 2 * g.a i := by
  have ha := g.a_pos i
  unfold policyB
  split_ifs with h1 h2
  · have := mul_le_mul_of_nonneg_left hy.2 (show 0 ≤ 2 * g.a i by linarith)
    exact ⟨mul_nonneg (by linarith) hy.1, by linarith, by linarith⟩
  · have := mul_le_mul_of_nonneg_left hw.2 (show 0 ≤ 2 * g.a i by linarith)
    exact ⟨mul_nonneg (by linarith) hw.1, by linarith, by linarith⟩
  · exact ⟨zero_le_one, le_rfl, by linarith⟩

/-- A sum over all items with one factor for each class: tiny, medium and big. -/
theorem sum_classes (f : ι → ℝ) (c1 c2 c3 : ℝ) :
    ∑ i, (if g.a i ≤ 1 / 3 then f i * c1 else if g.a i ≤ 1 / 2 then f i * c2 else f i * c3) =
      (∑ i ∈ g.tiny univ, f i) * c1 + (∑ i ∈ g.medium univ, f i) * c2 +
        (∑ i, f i - ∑ i ∈ g.tiny univ, f i - ∑ i ∈ g.medium univ, f i) * c3 := by
  unfold tiny medium
  simp only [sum_filter, sub_mul, sum_mul]
  rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h1 : g.a i ≤ 1 / 3
  · simp [h1, not_lt.2 h1, -one_div]
  · by_cases h2 : g.a i ≤ 1 / 2
    · simp [h1, h2, not_le.1 h1, -one_div]
    · simp [h1, h2, -one_div]

/-- The exit rate of a small item `j` is at least `exitLow`, minus the rate of the successes of `j` itself. -/
theorem exitRate_ge {l v y w : ℝ} (hl : 0 ≤ l ∧ l ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hw : 0 ≤ w ∧ w ≤ 1) {s m : ℝ} (hs : ∑ i ∈ g.tiny univ, g.d i = s) (hm : ∑ i ∈ g.medium univ, g.d i = m)
    {j : ι} (hj : g.a j ≤ 1 / 2) {W : ℝ}
    (hW : ∀ r, 0 ≤ r → r < 1 / 2 → (1 - r) * W ≤ (1 - 2 * r) * rowA v s m (g.a j) + rowB l s m (g.a j) r) :
    exitLow s m y w (rowA v s m (g.a j)) (rowB l s m (g.a j) (1 / 2)) W -
      g.p j * g.policyB y w j * rowB l s m (g.a j) (1 / 2) ≤
      g.exitRate (g.policyB y w) (fun i r => rowB l s m (g.a i) r) (fun i => rowA v s m (g.a i)) j := by
  have hs0 : 0 ≤ s := hs ▸ sum_nonneg fun i _ => (g.d_pos i).le
  have hm0 : 0 ≤ m := hm ▸ sum_nonneg fun i _ => (g.d_pos i).le
  set A := rowA v s m (g.a j) with hA
  set B := rowB l s m (g.a j) (1 / 2) with hB
  let ρ : ℝ → ℝ := fun r => rowB l s m (g.a j) r
  have hA0 : 0 ≤ A := rowA_nonneg _ hv.1 hv.2 hs0 hm0
  have hρB : ∀ r, 1 / 2 ≤ r → B ≤ ρ r := fun r hr => rowB_mono hl.1 hl.2 hs0 hm0 (g.a_pos j) hr
  -- `W ≤ A`
  have hWA : W ≤ 2 * A := by
    have h1 := hW 0 le_rfl (by norm_num)
    have h2 : rowB l s m (g.a j) 0 = 0 := by
      have h3 := g.a_pos j
      unfold rowB roomBound
      rw [ite_eq_right (show ¬ g.a j < 0 by linarith), ite_eq_right (show ¬ (g.a j ≤ 1 / 2 ∧ g.a j ≤ 0) by
        rintro ⟨-, h⟩; linarith)]
      simp
    rw [h2] at h1
    linarith
  set b := g.policyB y w with hb
  have hrate : ∀ i, 0 ≤ b i * g.d i / g.a i := fun i =>
    div_nonneg (mul_nonneg (g.policyB_facts hy hw i).1 (g.d_pos i).le) (g.a_pos i).le
  -- one exit cause
  let low : ι → ℝ := fun i => if g.a i ≤ 1 / 3 then g.d i * (2 * (1 - y) * A + 2 * y * B)
    else if g.a i ≤ 1 / 2 then g.d i * (2 * (1 - w) * A + 2 * w * B) else g.d i * W
  have hone : ∀ i, low i ≤ b i * g.d i / g.a i * ρ (1 - g.a i) + (2 - b i / g.a i) * g.d i * A := by
    intro i
    have ha := g.a_pos i
    have ha' := ha.ne'
    have hd := (g.d_pos i).le
    simp only [low, hb, policyB]
    split_ifs with h1 h2
    · have h3 := mul_le_mul_of_nonneg_left (hρB (1 - g.a i) (by linarith)) (mul_nonneg hd hy.1)
      have e1 : 2 * g.a i * y * g.d i / g.a i = 2 * (g.d i * y) := by field_simp
      have e2 : 2 * g.a i * y / g.a i = 2 * y := by field_simp
      rw [e1, e2]
      linarith
    · have h3 := mul_le_mul_of_nonneg_left (hρB (1 - g.a i) (by linarith)) (mul_nonneg hd hw.1)
      have e1 : 2 * g.a i * w * g.d i / g.a i = 2 * (g.d i * w) := by field_simp
      have e2 : 2 * g.a i * w / g.a i = 2 * w := by field_simp
      rw [e1, e2]
      linarith
    · have h3 := hW (1 - g.a i) (by linarith [g.a_le i]) (by linarith)
      have h4 : W ≤ 1 / g.a i * ρ (1 - g.a i) + (2 - 1 / g.a i) * A := by
        have h5 : 1 / g.a i * ρ (1 - g.a i) + (2 - 1 / g.a i) * A =
            ((1 - 2 * (1 - g.a i)) * A + ρ (1 - g.a i)) / g.a i := by field_simp; ring
        rw [h5, le_div_iff₀ ha]
        linarith
      have h6 := mul_le_mul_of_nonneg_left h4 hd
      refine h6.trans (le_of_eq ?_)
      ring
  -- the extra term of the item `j`
  have hj1 : low j + g.p j * b j * (ρ (1 - g.a j) - B) ≤
      b j * g.d j / g.a j * ρ (1 - g.a j) + (2 - b j / g.a j) * g.d j * A := by
    have ha := g.a_pos j
    have ha' := ha.ne'
    have h0 : 0 ≤ ρ (1 - g.a j) - B := sub_nonneg.2 (hρB _ (by linarith))
    have h1 : g.p j * b j ≤ b j * g.d j / g.a j := by
      rw [le_div_iff₀ ha]
      have := mul_le_mul_of_nonneg_left (g.load j) (g.policyB_facts hy hw j).1
      rw [← hb] at this
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 h0
    have h3 : low j = b j * g.d j / g.a j * B + (2 - b j / g.a j) * g.d j * A := by
      simp only [low, hb, policyB]
      split_ifs with h1
      · field_simp; ring
      · field_simp; ring
    rw [h3]
    linarith
  have hsum : ∑ i, low i + g.p j * b j * (ρ (1 - g.a j) - B) ≤
      ∑ i, (b i * g.d i / g.a i * ρ (1 - g.a i) + (2 - b i / g.a i) * g.d i * A) := by
    rw [← add_sum_erase univ low (mem_univ j),
      ← add_sum_erase univ (fun i => b i * g.d i / g.a i * ρ (1 - g.a i) + (2 - b i / g.a i) * g.d i * A) (mem_univ j)]
    have := sum_le_sum fun i (_ : i ∈ univ.erase j) => hone i
    linarith
  have hlow : ∑ i, low i = s * (2 * (1 - y) * A + 2 * y * B) + m * (2 * (1 - w) * A + 2 * w * B) +
      (∑ i, g.d i - s - m) * W := by
    rw [← hs, ← hm]
    exact g.sum_classes g.d _ _ _
  rw [hlow, sum_add_distrib, ← sum_mul] at hsum
  have hrest := mul_le_mul_of_nonneg_left hWA (sub_nonneg.2 g.sum_load)
  unfold exitRate exitLow
  simp only [ρ] at hsum
  linarith

/-- **The value of the game.** If every pair of loads is covered, then for suitable eligibilities `b i ≤ 2 a i` the mean
value of the chain is at least `(1 - e⁻²) / 2` times the sum of all gains. -/
theorem value_ge (hc : ∀ s m : ℝ, 0 ≤ s → 0 ≤ m → s + m ≤ 1 → Covered s m) :
    ∃ b : ι → ℝ, (∀ i, 0 ≤ b i ∧ b i ≤ 1 ∧ b i ≤ 2 * g.a i) ∧
      mom0 * ∑ i, g.G i ≤ mix (fun i => ![0, 1 - b i, b i]) fun σ => g.A (available σ) (eligible σ) := by
  set s := ∑ i ∈ g.tiny univ, g.d i with hs
  set m := ∑ i ∈ g.medium univ, g.d i with hm
  have hs0 : 0 ≤ s := sum_nonneg fun i _ => (g.d_pos i).le
  have hm0 : 0 ≤ m := sum_nonneg fun i _ => (g.d_pos i).le
  have hsm : s + m ≤ 1 := by
    rw [hs, hm, ← sum_union (g.disjoint_tiny_medium univ)]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (g.d_pos i).le).trans g.sum_load
  obtain ⟨l, v, y, w, hl, hv, hy, hw, htiny, hmed⟩ := hc s m hs0 hm0 hsm
  have hb := g.policyB_facts hy hw
  refine ⟨g.policyB y w, hb, ?_⟩
  have hsub : ∀ J, ∑ i ∈ g.tiny J, g.d i ≤ s ∧ ∑ i ∈ g.medium J, g.d i ≤ m := fun J =>
    ⟨sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ J)) fun i _ _ => (g.d_pos i).le,
      sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ J)) fun i _ _ => (g.d_pos i).le⟩
  have hchain := g.chain_value (b := g.policyB y w) (fun i => (hb i).1) (fun i => (hb i).2.1) (fun i => (hb i).2.2)
    (ρ := fun i r => rowB l s m (g.a i) r) (ρ' := fun i => rowA v s m (g.a i))
    (fun J r _ => g.block_rest hl.1 hl.2 (hsub J).1 (hsub J).2) (fun J => g.block_full hv.1 hv.2 (hsub J).1 (hsub J).2)
  have hw0 : (fun i => chainWeight (g.policyB y w i) (g.p i * g.policyB y w i) 0) =
      fun i => ![0, 1 - g.policyB y w i, g.policyB y w i] := by
    funext i
    simp [chainWeight, present]
  rw [hw0] at hchain
  refine le_trans ?_ hchain
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (g.G_nonneg j)
  set u := g.p j * g.policyB y w j with hu
  have hu0 : 0 ≤ u := mul_nonneg (g.p_pos j).le (hb j).1
  have hfin : ∀ {c x : ℝ}, g.a j ≤ 1 / 2 → g.policyB y w j = 2 * g.a j * c → 0 ≤ c → g.d j ≤ x →
      SizeCovered s m l v y w (g.a j) c x →
      mom0 ≤ g.policyB y w j * ((1 - Real.exp (-2)) / 2) +
        g.exitRate (g.policyB y w) (fun i r => rowB l s m (g.a i) r) (fun i => rowA v s m (g.a i)) j *
          presentMean (g.policyB y w j) u + Real.exp (-2) * (rowA v s m (g.a j) * present (g.policyB y w j) u 1) := by
    intro c x hj hbj hc0 hdx hS
    obtain ⟨W, hW, hF⟩ := hS
    have h1 := g.exitRate_ge hl hv hy hw hs.symm hm.symm hj hW
    have h2 := mul_le_mul_of_nonneg_right h1 (presentMean_nonneg (hb j).2.1 hu0)
    have h3 := hF u hu0 (by rw [← hbj]; exact mul_le_of_le_one_left (hb j).1 (g.p_le j)) (by
      have h4 := mul_le_mul_of_nonneg_right ((g.load j).trans hdx) hc0
      rw [hu, hbj]
      linarith)
    refine h3.trans ?_
    rw [presentMean_eq] at h2 ⊢
    unfold focal present
    rw [← hbj, ← hu] at *
    have h5 : mom0 = (1 - Real.exp (-2)) / 2 := rfl
    rw [← h5]
    have h6 : 1 - g.policyB y w j * 1 + u * (1 - g.policyB y w j * 1 ^ 2 / 2) =
        1 - g.policyB y w j + u * (1 - g.policyB y w j / 2) := by ring
    rw [h6]
    linarith
  by_cases h1 : g.a j ≤ 1 / 3
  · refine hfin (c := y) (x := s) (by linarith) (by unfold policyB; rw [ite_eq_left h1]) hy.1 ?_
      (htiny _ (g.a_pos j) h1)
    exact single_le_sum (f := g.d) (fun i _ => (g.d_pos i).le) (mem_filter.2 ⟨mem_univ j, h1⟩)
  · by_cases h2 : g.a j ≤ 1 / 2
    · refine hfin (c := w) (x := m) h2 (by unfold policyB; rw [ite_eq_right h1, ite_eq_left h2]) hw.1 ?_
        (hmed _ (not_le.1 h1) h2)
      exact single_le_sum (f := g.d) (fun i _ => (g.d_pos i).le) (mem_filter.2 ⟨mem_univ j, not_le.1 h1, h2⟩)
    · have h3 : ∀ r, rowB l s m (g.a j) r = 0 := fun r => by
        unfold rowB; rw [ite_eq_right h1, ite_eq_right (fun h => h2 h.1)]
      have h4 : rowA v s m (g.a j) = 0 := by unfold rowA; rw [ite_eq_right h1, ite_eq_right h2]
      have h5 : g.policyB y w j = 1 := by unfold policyB; rw [ite_eq_right h1, ite_eq_right h2]
      unfold exitRate
      simp only [h3, h4, h5]
      simp [mom0]

end Game

end AdaptiveTesting
