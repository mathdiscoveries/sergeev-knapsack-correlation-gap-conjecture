/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Kappa
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The testing game and blocks with one or two successes

`Game` collects the properties of the value functions that the construction uses. An item `i` has the size `a i`,
the success probability `p i`, the nominal load `d i` and the gain `G i`. The value of an available set `J` is
`B J r` with the remaining capacity `r`, and `A J C` for a chain with full capacity in which only the items of `C`
may be tested. The two applications, to the knapsack and to split budgets, supply these functions.

The theorems `Game.one_success` and `Game.two_successes` replace Lemma 2 of the written proof. They give lower bounds
on the best block value `B J r` (respectively `B J 1`) by filtering a set of medium items at the continuation price
and running the kept items in nonincreasing order of `G i / p i` until the first or the second success.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset

/-- The properties of the value functions used by the construction. A test of a small item, of size at most `1/2`,
consumes one of three amounts `cost i k` with the probabilities `π i k`. For medium items, of size in `(1/3, 1/2]`, a
success consumes the size and a failure nothing. A success in the chain leaves the capacity `1 - a i`. -/
structure Game (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The success probabilities. -/
  p : ι → ℝ
  /-- The sizes. -/
  a : ι → ℝ
  /-- The nominal loads. -/
  d : ι → ℝ
  /-- The gains. -/
  G : ι → ℝ
  /-- The probabilities of the three amounts that a test of a small item can consume. -/
  π : ι → Fin 3 → ℝ
  /-- The three amounts. -/
  cost : ι → Fin 3 → ℝ
  /-- The value of an available set for a remaining capacity. -/
  B : Finset ι → ℝ → ℝ
  /-- The value of the chain, for the available items and the items that the chain may test. -/
  A : Finset ι → Finset ι → ℝ
  p_pos : ∀ i, 0 < p i
  p_le : ∀ i, p i ≤ 1
  a_pos : ∀ i, 0 < a i
  a_le : ∀ i, a i ≤ 1
  load : ∀ i, a i * p i ≤ d i
  sum_load : ∑ i, d i ≤ 1
  G_nonneg : ∀ i, 0 ≤ G i
  π_nonneg : ∀ i k, 0 ≤ π i k
  π_sum : ∀ i, ∑ k, π i k = 1
  cost_nonneg : ∀ i k, a i ≤ 1 / 2 → 0 ≤ cost i k
  cost_mean : ∀ i, a i ≤ 1 / 2 → ∑ k, π i k * cost i k ≤ d i
  B_nonneg : ∀ J r, 0 ≤ B J r
  B_mono : ∀ {J J' : Finset ι} (r : ℝ), J ⊆ J' → B J r ≤ B J' r
  B_cap : ∀ (J : Finset ι) {r r' : ℝ}, r ≤ r' → B J r ≤ B J r'
  step : ∀ {J : Finset ι} {i : ι} {r : ℝ}, i ∈ J → a i ≤ 1 / 2 → a i ≤ r →
    G i + ∑ k, π i k * B (J.erase i) (r - cost i k) ≤ B J r
  step_medium : ∀ {J : Finset ι} {i : ι} {r : ℝ}, i ∈ J → 1 / 3 < a i → a i ≤ 1 / 2 → a i ≤ r →
    G i + (p i * B (J.erase i) (r - a i) + (1 - p i) * B (J.erase i) r) ≤ B J r
  stop : ∀ J C, B J 1 ≤ A J C
  chain : ∀ {J C : Finset ι} {i : ι}, i ∈ J → i ∈ C →
    G i + (p i * B (J.erase i) (1 - a i) + (1 - p i) * A (J.erase i) (C.erase i)) ≤ A J C
  A_mono : ∀ (J C : Finset ι) (i : ι), A (J.erase i) (C.erase i) ≤ A J C

namespace Game

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Game ι)

theorem d_pos (i : ι) : 0 < g.d i := (mul_pos (g.a_pos i) (g.p_pos i)).trans_le (g.load i)

theorem step_medium' {F X : Finset ι} {i : ι} {r : ℝ} (hX : i ∈ X) (hi : i ∉ F)
    (h3 : 1 / 3 < g.a i) (h2 : g.a i ≤ 1 / 2) (hr : g.a i ≤ r) {y0 y1 : ℝ}
    (h0 : y0 ≤ g.B (X \ insert i F) r) (h1 : y1 ≤ g.B (X \ insert i F) (r - g.a i)) :
    g.G i + (g.p i * y1 + (1 - g.p i) * y0) ≤ g.B (X \ F) r := by
  have h := g.step_medium (J := X \ F) (mem_sdiff.2 ⟨hX, hi⟩) h3 h2 hr
  rw [← sdiff_insert] at h
  have e1 := mul_le_mul_of_nonneg_left h1 (g.p_pos i).le
  have e2 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 (g.p_le i))
  linarith

/-- `(1 - q) (2 + t) e^(-t) + q e^(-t) ≤ (2 + t + q) e^(-(t + q))`, the induction step for the bound of the
truncated number of successes. -/
theorem exp_two_step {q t : ℝ} (hq0 : 0 ≤ q) (ht : 0 ≤ t) :
    (1 - q) * ((2 + t) * Real.exp (-t)) + q * Real.exp (-t) ≤
      (2 + (t + q)) * Real.exp (-(t + q)) := by
  have h1 := mu_aux hq0
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-q)) ht
  have h3 : Real.exp (-(t + q)) = Real.exp (-q) * Real.exp (-t) := by rw [← Real.exp_add]; ring_nf
  rw [h3]
  have h4 : (1 - q) * (2 + t) + q ≤ (2 + (t + q)) * Real.exp (-q) := by linarith
  have h5 := mul_le_mul_of_nonneg_right h4 (Real.exp_pos (-t)).le
  linarith

/-- The accounting for a run of medium items until the first success. The numbers `v` and `P` are the gain and the
probability of no success for the items of `F` in the order of decreasing `G i / p i`. -/
theorem one_success_aux (y : ℝ) (F : Finset ι) {lam : ℝ} (r : ℝ)
    (hF : ∀ i ∈ F, 1 / 3 < g.a i ∧ g.a i ≤ 1 / 2 ∧ g.a i ≤ r ∧ y ≤ g.G i / g.p i)
    (hsum : ∑ i ∈ F, g.p i ≤ lam) :
    ∃ v P : ℝ, 0 ≤ P ∧ P ≤ Real.exp (-∑ i ∈ F, g.p i) ∧
      (∀ c, 0 ≤ c → (∀ i ∈ F, c ≤ g.G i / g.p i - y) →
        kap lam * (∑ i ∈ F, (g.G i - y * g.p i) - c * ∑ i ∈ F, g.p i) ≤
          v - y * (1 - P) - c * (1 - P)) ∧
      ∀ (X : Finset ι) (y0 : ℝ), F ⊆ X → y0 ≤ g.B (X \ F) r → v + P * y0 ≤ g.B X r := by
  induction F using Finset.induction_on_min_value (fun i => g.G i / g.p i) with
  | empty =>
    refine ⟨0, 1, zero_le_one, by simp, fun c _ _ => by simp, fun X y0 _ h => ?_⟩
    simpa using h
  | insert i F hi hmin ih =>
    have hF' := hF i (mem_insert_self i F)
    have hpi := g.p_pos i
    have hpi1 := g.p_le i
    rw [sum_insert hi] at hsum
    obtain ⟨v, P, hP0, hP1, hv, hval⟩ := ih (fun j hj => hF j (mem_insert_of_mem hj)) (by linarith)
    have ht0 : 0 ≤ ∑ j ∈ F, g.p j := sum_nonneg fun j _ => (g.p_pos j).le
    have hexp : P * (1 - g.p i) ≤ Real.exp (-(g.p i + ∑ j ∈ F, g.p j)) := by
      rw [neg_add, Real.exp_add, mul_comm]
      exact mul_le_mul (by linarith [Real.add_one_le_exp (-g.p i)]) hP1 hP0 (Real.exp_pos _).le
    refine ⟨v + P * g.G i, P * (1 - g.p i), mul_nonneg hP0 (by linarith), ?_, ?_, ?_⟩
    · rw [sum_insert hi]; exact hexp
    · intro c hc0 hc
      have h1 := hv (g.G i / g.p i - y) (by linarith [hF'.2.2.2]) fun j hj => by
        linarith [hmin j hj]
      have hci := hc i (mem_insert_self i F)
      rw [sum_insert hi, sum_insert hi]
      set t := ∑ j ∈ F, g.p j
      -- the prefix bound for the enlarged set
      have h2 : kap lam * (g.p i + t) ≤ 1 - P * (1 - g.p i) := by
        have h3 : kap lam ≤ kap (g.p i + t) := kap_anti (by linarith) hsum
        have h4 := mul_kap (g.p i + t)
        have h5 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ g.p i + t by linarith)
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ g.G i / g.p i - y - c by linarith)
      have h4 : g.G i = g.G i / g.p i * g.p i := (div_mul_cancel₀ _ hpi.ne').symm
      set q := g.G i / g.p i
      rw [h4]
      linarith
    · intro X y0 hX h
      have h1 := g.step_medium' (hX (mem_insert_self i F)) hi hF'.1 hF'.2.1 hF'.2.2.1 h
        (g.B_nonneg _ _)
      have h2 := hval X _ ((subset_insert i F).trans hX) h1
      refine le_trans (le_of_eq ?_) h2
      ring

/-- **One success.** Lower bound on the best block value `g.B J r` replacing the one-success part of Lemma 2: for
medium items `F ⊆ J` (`1 / 3 < g.a i ≤ 1 / 2`) with `g.a i ≤ r`, `∑ i ∈ F, g.p i ≤ lam` and a nonnegative continuation
bound `y ≤ g.B (J \ F) r`, `g.B J r` is at least `kap lam * ∑ i ∈ F, g.G i + Real.exp (-lam) * y`. The construction
first filters `F` at the continuation price `y` (keeping only items with `y ≤ g.G i / g.p i`) and runs the kept items
in nonincreasing order of `g.G i / g.p i` until the first success, continuing with the remaining items if there is none;
running all of `F` first can spend capacity on a zero-gain item and lose the continuation. -/
theorem one_success {J F : Finset ι} {r lam y : ℝ} (hFJ : F ⊆ J)
    (hF : ∀ i ∈ F, 1 / 3 < g.a i ∧ g.a i ≤ 1 / 2 ∧ g.a i ≤ r) (hsum : ∑ i ∈ F, g.p i ≤ lam)
    (hy0 : 0 ≤ y) (hy : y ≤ g.B (J \ F) r) :
    kap lam * ∑ i ∈ F, g.G i + Real.exp (-lam) * y ≤ g.B J r := by
  set F' := F.filter fun i => y ≤ g.G i / g.p i with hF'
  have hsub : F' ⊆ F := filter_subset _ _
  have hs' : ∑ i ∈ F', g.p i ≤ lam :=
    (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (g.p_pos i).le).trans hsum
  obtain ⟨v, P, -, -, hv, hval⟩ := g.one_success_aux y F' r
    (fun i hi => ⟨(hF i (hsub hi)).1, (hF i (hsub hi)).2.1, (hF i (hsub hi)).2.2,
      (mem_filter.1 hi).2⟩) hs'
  have h1 := hv 0 le_rfl fun i hi => sub_nonneg.2 (mem_filter.1 hi).2
  have h2 := hval J y (hsub.trans hFJ) (hy.trans (g.B_mono r (sdiff_subset_sdiff subset_rfl hsub)))
  have hlam : 0 ≤ lam := (sum_nonneg fun i _ => (g.p_pos i).le).trans hsum
  have h3 : ∑ i ∈ F, (g.G i - y * g.p i) ≤ ∑ i ∈ F', (g.G i - y * g.p i) := by
    rw [hF', sum_filter]
    refine sum_le_sum fun i _ => ?_
    split_ifs with h
    · exact le_rfl
    · rw [not_le, div_lt_iff₀ (g.p_pos i)] at h
      linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (kap_nonneg hlam)
  rw [sum_sub_distrib, ← mul_sum] at h4
  have h5 := mul_kap lam
  have h6 := mul_le_mul_of_nonneg_left hsum (mul_nonneg hy0 (kap_nonneg hlam))
  have h7 : y * (lam * kap lam) = y * (1 - Real.exp (-lam)) := by rw [h5]
  linarith

/-- The accounting for a run of medium items until the second success. The numbers `v`, `P0` and `P1` are the gain and
the probabilities of no and of one success for the items of `F` in the order of decreasing `G i / p i`. -/
theorem two_successes_aux (y : ℝ) (F : Finset ι) {lam : ℝ}
    (hF : ∀ i ∈ F, 1 / 3 < g.a i ∧ g.a i ≤ 1 / 2 ∧ y ≤ g.G i / g.p i)
    (hsum : ∑ i ∈ F, g.p i ≤ lam) :
    ∃ v P0 P1 : ℝ, 0 ≤ P0 ∧ 0 ≤ P1 ∧ P0 + P1 ≤ 1 ∧ P0 ≤ Real.exp (-∑ i ∈ F, g.p i) ∧
      2 * P0 + P1 ≤ (2 + ∑ i ∈ F, g.p i) * Real.exp (-∑ i ∈ F, g.p i) ∧
      (∀ c, 0 ≤ c → (∀ i ∈ F, c ≤ g.G i / g.p i - y) →
        mu lam * (∑ i ∈ F, (g.G i - y * g.p i) - c * ∑ i ∈ F, g.p i) ≤
          v - y * (2 - 2 * P0 - P1) - c * (2 - 2 * P0 - P1)) ∧
      ∀ (X : Finset ι) (y0 y1 : ℝ), F ⊆ X → y0 ≤ g.B (X \ F) 1 → y1 ≤ g.B (X \ F) (1 / 2) →
        v + P0 * y0 + P1 * y1 ≤ g.B X 1 := by
  induction F using Finset.induction_on_min_value (fun i => g.G i / g.p i) with
  | empty =>
    refine ⟨0, 1, 0, zero_le_one, le_rfl, by norm_num, by simp, by simp, fun c _ _ => by simp,
      fun X y0 y1 _ h _ => ?_⟩
    simpa using h
  | insert i F hi hmin ih =>
    have hF' := hF i (mem_insert_self i F)
    have hpi := g.p_pos i
    have hpi1 := g.p_le i
    rw [sum_insert hi] at hsum
    obtain ⟨v, P0, P1, h0, h1, h01, he, h2, hv, hval⟩ :=
      ih (fun j hj => hF j (mem_insert_of_mem hj)) (by linarith)
    have ht0 : 0 ≤ ∑ j ∈ F, g.p j := sum_nonneg fun j _ => (g.p_pos j).le
    have hq : 0 ≤ 1 - g.p i := by linarith
    have hexp : P0 * (1 - g.p i) ≤ Real.exp (-(g.p i + ∑ j ∈ F, g.p j)) := by
      rw [neg_add, Real.exp_add, mul_comm]
      exact mul_le_mul (by linarith [Real.add_one_le_exp (-g.p i)]) he h0 (Real.exp_pos _).le
    have hexp2 : 2 * (P0 * (1 - g.p i)) + (P1 * (1 - g.p i) + P0 * g.p i) ≤
        (2 + (g.p i + ∑ j ∈ F, g.p j)) * Real.exp (-(g.p i + ∑ j ∈ F, g.p j)) := by
      have h3 := exp_two_step hpi.le ht0
      rw [add_comm (∑ j ∈ F, g.p j) (g.p i)] at h3
      have h4 := mul_le_mul_of_nonneg_left h2 hq
      have h5 := mul_le_mul_of_nonneg_left he hpi.le
      linarith
    refine ⟨v + (P0 + P1) * g.G i, P0 * (1 - g.p i), P1 * (1 - g.p i) + P0 * g.p i,
      mul_nonneg h0 hq, add_nonneg (mul_nonneg h1 hq) (mul_nonneg h0 hpi.le), ?_, ?_, ?_, ?_, ?_⟩
    · have := mul_nonneg h1 hpi.le
      linarith
    · rw [sum_insert hi]; exact hexp
    · rw [sum_insert hi]; exact hexp2
    · intro c hc0 hc
      have h3 := hv (g.G i / g.p i - y) (by linarith [hF'.2.2]) fun j hj => by
        linarith [hmin j hj]
      have hci := hc i (mem_insert_self i F)
      rw [sum_insert hi, sum_insert hi]
      set t := ∑ j ∈ F, g.p j
      have h4 : mu lam * (g.p i + t) ≤
          2 - 2 * (P0 * (1 - g.p i)) - (P1 * (1 - g.p i) + P0 * g.p i) := by
        have h5 : mu lam ≤ mu (g.p i + t) := mu_anti (by linarith) hsum
        have h6 := mul_mu (g.p i + t)
        have h7 := mul_le_mul_of_nonneg_right h5 (show 0 ≤ g.p i + t by linarith)
        linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ g.G i / g.p i - y - c by linarith)
      have h6 : g.G i = g.G i / g.p i * g.p i := (div_mul_cancel₀ _ hpi.ne').symm
      set q := g.G i / g.p i
      rw [h6]
      linarith
    · intro X y0 y1 hX hy0 hy1
      have hiX := hX (mem_insert_self i F)
      have h3 := g.step_medium' hiX hi hF'.1 hF'.2.1 (by linarith [hF'.2.1]) hy0
        (hy1.trans (g.B_cap _ (by linarith [hF'.2.1])))
      have h4 := g.step_medium' hiX hi hF'.1 hF'.2.1 hF'.2.1 hy1 (g.B_nonneg _ _)
      have h5 := hval X _ _ ((subset_insert i F).trans hX) h3 h4
      refine le_trans (le_of_eq ?_) h5
      ring

/-- **Two successes.** Lower bound on the best block value `g.B J 1` replacing the two-success part of Lemma 2,
combining the gains of `F` with an affine continuation bound `α - β N` after `N = 0, 1, 2` successes: for medium items
`F ⊆ J` (`1 / 3 < g.a i ≤ 1 / 2`) with `∑ i ∈ F, g.p i ≤ lam`, `0 ≤ β`, `α ≤ g.B (J \ F) 1`,
`α - β ≤ g.B (J \ F) (1 / 2)` and `α ≤ 2 * β`, `g.B J 1` is at least
`mu lam * ∑ i ∈ F, g.G i + (α - β * (lam * mu lam))`. The construction first filters `F` at the continuation price `β`
(keeping only items with `β ≤ g.G i / g.p i`) and runs the kept items in nonincreasing order of `g.G i / g.p i` until
the second success; it bounds the combined gain plus affine continuation rather than capping the mean number of
successes of that run (for example, one certain success with `λ = 1` exceeds `λ μ(λ) = 2 - 3 / e`). -/
theorem two_successes {J F : Finset ι} {lam α β : ℝ} (hFJ : F ⊆ J)
    (hF : ∀ i ∈ F, 1 / 3 < g.a i ∧ g.a i ≤ 1 / 2) (hsum : ∑ i ∈ F, g.p i ≤ lam)
    (hβ : 0 ≤ β) (h0 : α ≤ g.B (J \ F) 1) (h1 : α - β ≤ g.B (J \ F) (1 / 2)) (h2 : α ≤ 2 * β) :
    mu lam * ∑ i ∈ F, g.G i + (α - β * (lam * mu lam)) ≤ g.B J 1 := by
  set F' := F.filter fun i => β ≤ g.G i / g.p i with hF'
  have hsub : F' ⊆ F := filter_subset _ _
  have hs' : ∑ i ∈ F', g.p i ≤ lam :=
    (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (g.p_pos i).le).trans hsum
  obtain ⟨v, P0, P1, -, -, h01, -, -, hv, hval⟩ := g.two_successes_aux β F'
    (fun i hi => ⟨(hF i (hsub hi)).1, (hF i (hsub hi)).2, (mem_filter.1 hi).2⟩) hs'
  have hmono := sdiff_subset_sdiff (subset_refl J) hsub
  have h3 := hv 0 le_rfl fun i hi => sub_nonneg.2 (mem_filter.1 hi).2
  have h4 := hval J α (α - β) (hsub.trans hFJ) (h0.trans (g.B_mono _ hmono))
    (h1.trans (g.B_mono _ hmono))
  have hlam : 0 ≤ lam := (sum_nonneg fun i _ => (g.p_pos i).le).trans hsum
  have h5 : ∑ i ∈ F, (g.G i - β * g.p i) ≤ ∑ i ∈ F', (g.G i - β * g.p i) := by
    rw [hF', sum_filter]
    refine sum_le_sum fun i _ => ?_
    split_ifs with h
    · exact le_rfl
    · rw [not_le, div_lt_iff₀ (g.p_pos i)] at h
      linarith
  have h6 := mul_le_mul_of_nonneg_left h5 (mu_nonneg hlam)
  rw [sum_sub_distrib, ← mul_sum] at h6
  have h7 := mul_le_mul_of_nonneg_left hsum (mul_nonneg hβ (mu_nonneg hlam))
  have h8 := mul_nonneg (show 0 ≤ 1 - P0 - P1 by linarith) (show 0 ≤ 2 * β - α by linarith)
  linarith

end Game

end AdaptiveTesting
