/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Focal
public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Trees
import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Cover
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hidden enablements

Every item is enabled with probability `e i`, independently, and only enabled items are tested. This replaces the
hidden enablements of Lemma 1 of the written proof. The mean over the enablements of the largest values of chains and
blocks has all properties of a `Game` (`Thinned.game`), whose success probabilities and gains carry the factors `e i` and
whose loads are the nominal loads `d i`. With the cover of all pairs of loads this gives
`Thinned.value_ge`: the mean value of the chains, over the enablements and over the items eligible for the chain, is
at least `(1 - e⁻²) / 2 * ∑ i, e i * γ i`.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset

variable {n : ℕ}

/-- The weights of independent bits with the means `e i`. -/
def bern (e : Fin n → ℝ) (i : Fin n) (k : Bool) : ℝ := if k = true then e i else 1 - e i

theorem bern_sum (e : Fin n → ℝ) (i : Fin n) : ∑ k, bern e i k = 1 := by simp [bern]

/-- The items of `J` that are enabled. -/
def enabled (ρ : Fin n → Bool) (J : Finset (Fin n)) : Finset (Fin n) := J.filter fun i => ρ i = true

theorem enabled_erase_true (ρ : Fin n → Bool) (J : Finset (Fin n)) (i : Fin n) :
    (enabled (Function.update ρ i true) J).erase i = enabled ρ (J.erase i) := by
  ext j
  by_cases h : j = i
  · subst h; simp [enabled]
  · simp [enabled, h]

theorem enabled_false (ρ : Fin n → Bool) (J : Finset (Fin n)) (i : Fin n) :
    enabled (Function.update ρ i false) J = enabled ρ (J.erase i) := by
  ext j
  by_cases h : j = i
  · subst h; simp [enabled]
  · simp [enabled, h]

/-- The data of the construction: the means `p`, the outcomes `o` that count as successes, the gains `γ`, the sizes `a`,
the cost `z` of a failure in a block, the probabilities `e` of the enablements and the nominal loads `d`. -/
structure Thinned (n : ℕ) where
  /-- The means of the bits. -/
  p : Fin n → ℝ
  /-- The outcomes that count as successes. -/
  o : Fin n → Bool
  /-- The gains. -/
  γ : Fin n → ℝ
  /-- The sizes. -/
  a : Fin n → ℝ
  /-- The cost of a failure of a small item in a block. -/
  z : Fin n → ℝ
  /-- The probabilities of the enablements. -/
  e : Fin n → ℝ
  /-- The nominal loads. -/
  d : Fin n → ℝ
  p_nonneg : ∀ i, 0 ≤ p i
  p_le : ∀ i, p i ≤ 1
  q_pos : ∀ i, 0 < succProb p o i
  γ_nonneg : ∀ i, 0 ≤ γ i
  a_pos : ∀ i, 0 < a i
  a_le : ∀ i, a i ≤ 1
  z_nonneg : ∀ i, 0 ≤ z i
  z_medium : ∀ i, 1 / 3 < a i → z i = 0
  e_pos : ∀ i, 0 < e i
  e_le : ∀ i, e i ≤ 1
  load : ∀ i, a i * (e i * succProb p o i) ≤ d i
  load_small : ∀ i, a i ≤ 1 / 2 → e i * (succProb p o i * a i + (1 - succProb p o i) * z i) ≤ d i
  sum_load : ∑ i, d i ≤ 1

namespace Thinned

variable (t : Thinned n)

theorem q_le (i : Fin n) : succProb t.p t.o i ≤ 1 := by
  have := t.p_nonneg i
  have := t.p_le i
  unfold succProb
  split_ifs <;> linarith

theorem bern_nonneg (i : Fin n) (k : Bool) : 0 ≤ bern t.e i k := by
  have := t.e_pos i
  have := t.e_le i
  cases k <;> simp [bern] <;> linarith

/-- The value of an available set in a block, averaged over the enablements. -/
def B (J : Finset (Fin n)) (r : ℝ) : ℝ := mix (bern t.e) fun ρ => blockValue t.p t.γ t.o t.a t.z (enabled ρ J) r

/-- The value of a chain, averaged over the enablements. -/
def A (J C : Finset (Fin n)) : ℝ :=
  mix (bern t.e) fun ρ => chainValue t.p t.γ t.o t.a t.z (enabled ρ J) (enabled ρ C)

theorem step {J : Finset (Fin n)} {i : Fin n} {r : ℝ} (hi : i ∈ J) (h2 : t.a i ≤ 1 / 2) (hr : t.a i ≤ r) :
    t.e i * t.γ i + ((1 - t.e i) * t.B (J.erase i) r + t.e i * succProb t.p t.o i * t.B (J.erase i) (r - t.a i) +
      t.e i * (1 - succProb t.p t.o i) * t.B (J.erase i) (r - t.z i)) ≤ t.B J r := by
  unfold B
  rw [mix_split (bern t.e) i (bern_sum _ i) fun ρ => blockValue t.p t.γ t.o t.a t.z (enabled ρ J) r]
  simp only [← mix_const_mul, ← mix_add]
  rw [← mix_const (bern_sum t.e) (t.e i * t.γ i), ← mix_add]
  refine mix_mono t.bern_nonneg fun ρ => ?_
  have h1 := blockValue_step (o := t.o) (a := t.a) (z := t.z) t.p t.γ (J := enabled (Function.update ρ i true) J)
    (i := i) (r := r) (by simp [enabled, hi]) h2 hr
  rw [enabled_erase_true] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 (t.e_pos i).le
  simp only [Fintype.sum_bool, enabled_false]
  simp only [bern, ite_true, Bool.false_eq_true, ite_false]
  linarith

theorem chain {J C : Finset (Fin n)} {i : Fin n} (hi : i ∈ J) (hC : i ∈ C) :
    t.e i * t.γ i + (t.e i * succProb t.p t.o i * t.B (J.erase i) (1 - t.a i) +
      (1 - t.e i * succProb t.p t.o i) * t.A (J.erase i) (C.erase i)) ≤ t.A J C := by
  unfold A B
  rw [mix_split (bern t.e) i (bern_sum _ i) fun ρ =>
    chainValue t.p t.γ t.o t.a t.z (enabled ρ J) (enabled ρ C)]
  simp only [← mix_const_mul, ← mix_add]
  rw [← mix_const (bern_sum t.e) (t.e i * t.γ i), ← mix_add]
  refine mix_mono t.bern_nonneg fun ρ => ?_
  have h1 := chainValue_step (o := t.o) (a := t.a) (z := t.z) t.p t.γ (J := enabled (Function.update ρ i true) J)
    (C := enabled (Function.update ρ i true) C) (i := i) (by simp [enabled, hi]) (by simp [enabled, hC])
  rw [enabled_erase_true, enabled_erase_true] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 (t.e_pos i).le
  simp only [Fintype.sum_bool, enabled_false]
  simp only [bern, ite_true, Bool.false_eq_true, ite_false]
  linarith

theorem enabled_mono (ρ : Fin n → Bool) {J J' : Finset (Fin n)} (h : J ⊆ J') : enabled ρ J ⊆ enabled ρ J' :=
  filter_subset_filter _ h

/-- The averages form a game. -/
def game : Game (Fin n) where
  p i := t.e i * succProb t.p t.o i
  a := t.a
  d := t.d
  G i := t.e i * t.γ i
  π i := ![1 - t.e i, t.e i * succProb t.p t.o i, t.e i * (1 - succProb t.p t.o i)]
  cost i := ![0, t.a i, t.z i]
  B := t.B
  A := t.A
  p_pos i := mul_pos (t.e_pos i) (t.q_pos i)
  p_le i := (mul_le_mul (t.e_le i) (t.q_le i) (t.q_pos i).le zero_le_one).trans_eq (one_mul 1)
  a_pos := t.a_pos
  a_le := t.a_le
  load := t.load
  sum_load := t.sum_load
  G_nonneg i := mul_nonneg (t.e_pos i).le (t.γ_nonneg i)
  π_nonneg i k := by
    have h1 := t.e_pos i
    have h2 := t.q_pos i
    fin_cases k
    · exact sub_nonneg.2 (t.e_le i)
    · exact (mul_pos h1 h2).le
    · exact mul_nonneg h1.le (sub_nonneg.2 (t.q_le i))
  π_sum i := by simp [Fin.sum_univ_three]; ring
  cost_nonneg i k _ := by
    fin_cases k
    · exact le_rfl
    · exact (t.a_pos i).le
    · exact t.z_nonneg i
  cost_mean i h := by
    refine le_trans (le_of_eq ?_) (t.load_small i h)
    simp [Fin.sum_univ_three]; ring
  B_nonneg J r := mix_nonneg t.bern_nonneg fun ρ => blockValue_nonneg _ _ _ _
  B_mono r h := mix_mono t.bern_nonneg fun ρ => blockValue_mono _ _ (enabled_mono ρ h) le_rfl
  B_cap J _ _ h := mix_mono t.bern_nonneg fun ρ => blockValue_mono _ _ subset_rfl h
  step hi h2 hr := by
    refine le_trans (le_of_eq ?_) (t.step hi h2 hr)
    simp [Fin.sum_univ_three]
  step_medium {J i r} hi h3 h2 hr := by
    refine le_trans (le_of_eq ?_) (t.step hi h2 hr)
    rw [t.z_medium i h3, sub_zero]
    ring
  stop J C := mix_mono t.bern_nonneg fun ρ => blockValue_le_chainValue _ _ _ _
  chain hi hC := t.chain hi hC
  A_mono J C i := mix_mono t.bern_nonneg fun ρ =>
    chainValue_mono _ _ (enabled_mono ρ (erase_subset i J)) (enabled_mono ρ (erase_subset i C))

/-- **The construction.** For suitable probabilities `b i ≤ min 1 (2 a i)` of the eligibility, the mean of the largest
values of the chains is at least `(1 - e⁻²) / 2` times the expected sum of the enabled gains, which is `∑ i, e i * γ i`. -/
theorem value_ge : ∃ b : Fin n → ℝ, (∀ i, 0 ≤ b i ∧ b i ≤ 1 ∧ b i ≤ 2 * t.a i) ∧
    sharpConst * ∑ i, t.e i * t.γ i ≤ mix (fun i => ![0, 1 - b i, b i]) fun σ =>
      mix (bern t.e) fun ρ => chainValue t.p t.γ t.o t.a t.z (enabled ρ (Game.available σ))
        (enabled ρ (Game.eligible σ)) :=
  t.game.value_ge covered

end Thinned

end AdaptiveTesting
