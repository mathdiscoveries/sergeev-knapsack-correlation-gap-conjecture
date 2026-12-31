/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Knapsack
public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Tails
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The split budget

This is Lemma 11 and the simultaneous lower bound of Section 6 of the written proof. The virtual game uses the less
probable outcomes as successes, the sizes `bitSize` and the enablements `thin`. Outside the two exceptional events of
`Tails.lean` its trees have at most `S` splits by `splits_le`. So for all nonnegative prices one `S`-split tree is
good, see `exists_split_tree`. Duality gives `split_testing`.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset Filter

variable {n : ℕ}

/-- The game of the split budget for a point with positive coordinates. -/
def splitGame {S : ℕ} (hS : LargeBudget S) {p x g : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hx : x ∈ lpFeasible p S) (hx0 : ∀ i, 0 < x i) (hg : ∀ i, 0 ≤ g i) : Thinned n :=
  have hL : 0 < budgetLog S := by linarith [hS.four_le]
  have hD : 0 < budgetLog S - 32 * Real.logb 2 (budgetLog S) := sub_pos.2 hS.log_lt
  have key : ∀ i (u : ℝ), u ≤ entropy (p i) / (budgetLog S - 32 * Real.logb 2 (budgetLog S)) →
      thin S x i * u ≤ entropy (p i) * x i / budgetLog S := fun i u hu =>
    (mul_le_mul_of_nonneg_left hu (thin_mem hS hx.1 i).1).trans_eq (by
      unfold thin
      field_simp)
  have size_le : ∀ i, bitSize p (budgetLog S - 32 * Real.logb 2 (budgetLog S)) i ≤
      rareBits p i / (budgetLog S - 32 * Real.logb 2 (budgetLog S)) := fun _ => min_le_right _ _
  { p := p
    o := minorSide p
    γ := g
    a := bitSize p (budgetLog S - 32 * Real.logb 2 (budgetLog S))
    z := bitCost p (budgetLog S - 32 * Real.logb 2 (budgetLog S))
    e := thin S x
    d := fun i => entropy (p i) * x i / budgetLog S
    p_nonneg := fun i => (hp i).1.le
    p_le := fun i => (hp i).2.le
    q_pos := fun i => (minor_mem hp i).1
    γ_nonneg := hg
    a_pos := bitSize_pos hp hD
    a_le := fun _ => min_le_left _ _
    z_nonneg := bitCost_nonneg hp hD
    z_medium := fun _ h => ite_eq_right (not_le.2 h)
    e_pos := fun i => mul_pos (hx0 i) (div_pos hD hL)
    e_le := fun i => (thin_mem hS hx.1 i).2
    load := fun i => by
      have h1 := mul_le_mul_of_nonneg_left (size_le i) (minor_mem hp i).1.le
      have h2 := mul_nonneg (show 0 ≤ 1 - minor p i by linarith [(minor_mem hp i).2]) (likelyBits_mem hp i).1.le
      refine le_trans (le_of_eq ?_) (key i (minor p i *
        bitSize p (budgetLog S - 32 * Real.logb 2 (budgetLog S)) i) ?_)
      · change _ * (_ * minor p i) = _
        ring
      · rw [le_div_iff₀ hD, entropy_minor]
        rw [mul_div_assoc', le_div_iff₀ hD] at h1
        linarith
    load_small := fun i _ => by
      have h1 := mul_le_mul_of_nonneg_left (size_le i) (minor_mem hp i).1.le
      have h2 := mul_le_mul_of_nonneg_left (bitCost_le hp hD i)
        (show 0 ≤ 1 - minor p i by linarith [(minor_mem hp i).2])
      refine key i _ ?_
      rw [entropy_minor, add_div]
      rw [mul_div_assoc'] at h1 h2
      exact add_le_add h1 h2
    sum_load := by
      rw [← sum_div]
      exact (div_le_one hL).2 hx.2.2 }

open scoped Classical in
/-- For positive `x` and the given prices, the best `S`-split tree has at least the stated value. -/
theorem split_tree_pos {S : ℕ} (hS : LargeBudget S) {p x g : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hx : x ∈ lpFeasible p S) (hx0 : ∀ i, 0 < x i) (hg : ∀ i, 0 ≤ g i) {V : ℝ}
    (hV : ∀ T : DTree n, T.IsSplitTree S → treeValue p g T ≤ V) :
    (sharpConst - 2 / budgetLog S ^ 2) * ∑ i, thin S x i * g i ≤ V := by
  set D := budgetLog S - 32 * Real.logb 2 (budgetLog S) with hDdef
  have hD : 0 < D := sub_pos.2 hS.log_lt
  have he := thin_mem hS hx.1
  have hp0 : ∀ i, 0 ≤ p i := fun i => (hp i).1.le
  have hp1 : ∀ i, p i ≤ 1 := fun i => (hp i).2.le
  have hV0 : 0 ≤ V := (treeValue_leaf p g).symm.le.trans (hV _ (isSplitTree_leaf S))
  obtain ⟨b, hb, h⟩ := (splitGame hS hp hx hx0 hg).value_ge
  change ∀ i, 0 ≤ b i ∧ b i ≤ 1 ∧ b i ≤ 2 * bitSize p D i at hb
  change sharpConst * ∑ i, thin S x i * g i ≤ mix (fun i => ![0, 1 - b i, b i]) fun σ =>
    mix (bern (thin S x)) fun ρ => chainValue p g (minorSide p) (bitSize p D) (bitCost p D)
      (enabled ρ (Game.available σ)) (enabled ρ (Game.eligible σ)) at h
  obtain ⟨hw0, hw1⟩ := seed_facts (fun i => (hb i).1) fun i => (hb i).2.1
  have hbern := bern_mem (fun j => (he j).1) fun j => (he j).2
  let G₁ : Fin n → (Fin n → Bool) → ℝ := fun i ρ => if ρ i = true then (if Many S ρ then 1 else 0) else 0
  let G₂ : (Fin n → Fin 3) → Fin n → (Fin n → Bool) → ℝ := fun σ i ρ => if ρ i = true then
    (if 16 * Real.logb 2 (budgetLog S) < freeBits p D σ ρ then 1 else 0) else 0
  have hG₁ : ∀ i ρ, 0 ≤ G₁ i ρ := fun i ρ => by
    change 0 ≤ (if ρ i = true then (if Many S ρ then (1 : ℝ) else 0) else 0)
    split_ifs <;> first | exact zero_le_one | exact le_rfl
  have hG₂ : ∀ σ i ρ, 0 ≤ G₂ σ i ρ := fun σ i ρ => by
    change 0 ≤ (if ρ i = true then (if 16 * Real.logb 2 (budgetLog S) < freeBits p D σ ρ then (1 : ℝ) else 0) else 0)
    split_ifs <;> first | exact zero_le_one | exact le_rfl
  have hpoint : ∀ σ ρ, chainValue p g (minorSide p) (bitSize p D) (bitCost p D) (enabled ρ (Game.available σ))
      (enabled ρ (Game.eligible σ)) ≤ V + ∑ i, g i * (G₁ i ρ + G₂ σ i ρ) := fun σ ρ => by
    obtain ⟨T, hT, hv⟩ := (chainValue_isGreatest (o := minorSide p) (a := bitSize p D) (z := bitCost p D) p g
      (enabled ρ (Game.available σ)) (enabled ρ (Game.eligible σ))).1
    rw [← hv]
    have hT' : Chain (minorSide p) (bitSize p D) (bitCost p D) (enabled ρ (Game.available σ))
      (enabled ρ (Game.eligible σ)) T := hT
    have hrest : 0 ≤ ∑ i, g i * (G₁ i ρ + G₂ σ i ρ) :=
      sum_nonneg fun i _ => mul_nonneg (hg i) (add_nonneg (hG₁ i ρ) (hG₂ σ i ρ))
    by_cases hbad : Many S ρ ∨ 16 * Real.logb 2 (budgetLog S) < freeBits p D σ ρ
    · have h1 := treeValue_le hp0 hp1 hg hT'.within
      have h2 : ∑ i ∈ enabled ρ (Game.available σ), g i ≤ ∑ i, g i * (G₁ i ρ + G₂ σ i ρ) := by
        refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
          mul_nonneg (hg i) (add_nonneg (hG₁ i ρ) (hG₂ σ i ρ)))
        have hρ : ρ i = true := (mem_filter.1 hi).2
        refine le_mul_of_one_le_right (hg i) ?_
        rcases hbad with hb1 | hb2
        · have : G₁ i ρ = 1 := by
            change (if ρ i = true then (if Many S ρ then (1 : ℝ) else 0) else 0) = 1
            rw [ite_eq_left hρ, ite_eq_left hb1]
          linarith [hG₂ σ i ρ]
        · have : G₂ σ i ρ = 1 := by
            change (if ρ i = true then
              (if 16 * Real.logb 2 (budgetLog S) < freeBits p D σ ρ then (1 : ℝ) else 0) else 0) = 1
            rw [ite_eq_left hρ, ite_eq_left hb2]
          linarith [hG₁ i ρ]
      linarith
    · obtain ⟨hb1, hb2⟩ := not_or.1 hbad
      refine (hV T ⟨splits_le hS hp hT' ?_ ?_, hT'.within.distinct⟩).trans (by linarith)
      · have h1 := not_lt.1 hb1
        refine le_trans ?_ h1
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
      · refine le_trans ?_ (not_lt.1 hb2)
        have h1 : ∀ j, 0 ≤ if Medium p D j then likelyBits p j else 0 := fun j => by
          split_ifs
          · exact (likelyBits_mem hp j).1.le
          · exact le_rfl
        have h2 : mediumBits p D (enabled ρ (Game.available σ)) ≤
            ∑ j, if ρ j = true then (if Medium p D j then likelyBits p j else 0) else 0 := by
          rw [← sum_filter]
          exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _)) fun j _ _ => h1 j
        have h3 : ∑ i ∈ enabled ρ (Game.eligible σ), likelyBits p i =
            ∑ j, if ρ j = true then (if σ j = 2 then likelyBits p j else 0) else 0 := by
          rw [← sum_filter, ← sum_filter]
          refine sum_congr ?_ fun _ _ => rfl
          ext j
          simp only [enabled, Game.eligible, mem_filter, mem_univ, true_and, and_comm]
        rw [h3]
        refine (add_le_add h2 le_rfl).trans_eq ?_
        unfold freeBits
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : ρ j = true
        · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_left hj, mul_add, mul_ite, mul_ite, mul_one, mul_zero]
        · rw [ite_eq_right hj, ite_eq_right hj, ite_eq_right hj, add_zero]
  have hmix : mix (fun i => ![0, 1 - b i, b i]) (fun σ => mix (bern (thin S x)) fun ρ =>
      V + ∑ i, g i * (G₁ i ρ + G₂ σ i ρ)) ≤ V + ∑ i, g i * (thin S x i * (2 / budgetLog S ^ 2)) := by
    have h1 : (fun σ => mix (bern (thin S x)) fun ρ => V + ∑ i, g i * (G₁ i ρ + G₂ σ i ρ)) =
        fun σ => V + ∑ i, g i * (mix (bern (thin S x)) (G₁ i) + mix (bern (thin S x)) (G₂ σ i)) := by
      funext σ
      rw [mix_add, mix_const (bern_sum _), mix_sum]
      exact congrArg _ (sum_congr rfl fun i _ => by rw [mix_const_mul, mix_add])
    rw [h1, mix_add, mix_const hw1, mix_sum]
    refine add_le_add le_rfl (sum_le_sum fun i _ => ?_)
    rw [mix_const_mul, mix_add, mix_const hw1]
    refine mul_le_mul_of_nonneg_left ?_ (hg i)
    have h2 := many_enabled_le hS hx.1 hx.2.1 i
    have h3 := much_information_le hS hp hx hDdef hb i
    refine (add_le_add h2 h3).trans_eq ?_
    ring
  have h1 := (h.trans (mix_mono hw0 fun σ => mix_mono hbern (hpoint σ))).trans hmix
  have h2 : ∑ i, g i * (thin S x i * (2 / budgetLog S ^ 2)) = 2 / budgetLog S ^ 2 * ∑ i, thin S x i * g i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [h2] at h1
  rw [sub_mul]
  linarith

/-- The constant minus the loss is not negative for a large budget. -/
theorem loss_facts {S : ℕ} (hS : LargeBudget S) : 0 ≤ sharpConst - 2 / budgetLog S ^ 2 := by
  have h1 : 2 / budgetLog S ^ 2 ≤ 1 / 4 := by
    have h2 : (4 : ℝ) ^ 2 ≤ budgetLog S ^ 2 := pow_le_pow_left₀ (by norm_num) hS.four_le 2
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h3 : Real.exp (-2) ≤ 1 / 2 := by
    have h4 := Real.exp_one_gt_d9
    have h5 : Real.exp (-2) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by norm_num)
    have h6 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have h7 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Real.exp 1 by linarith) (Real.exp_pos (-1)).le
    linarith
  unfold sharpConst
  linarith

/-- For all nonnegative prices one `S`-split tree is good. -/
theorem exists_split_tree {S : ℕ} (hS : LargeBudget S) {p x g : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hx : x ∈ lpFeasible p S) (hg : ∀ i, 0 ≤ g i) : ∃ T : DTree n, T.IsSplitTree S ∧
      ∑ i, g i * (thin S x i * (sharpConst - 2 / budgetLog S ^ 2)) ≤ ∑ i, g i * treeTestProb p T i := by
  obtain ⟨T, hT, hmax⟩ := ((finite_splits_le n S).subset fun _ h => h.1 : {T : DTree n | T.IsSplitTree S}.Finite)
    |>.exists_maximalFor (treeValue p g) _ ⟨_, isSplitTree_leaf S⟩
  have hbest : ∀ T' : DTree n, T'.IsSplitTree S → treeValue p g T' ≤ treeValue p g T := fun T' hT' => by
    rcases le_total (treeValue p g T') (treeValue p g T) with h | h
    · exact h
    · exact hmax hT' h
  refine ⟨T, hT, ?_⟩
  change _ ≤ treeValue p g T
  have hL : 0 < budgetLog S := by linarith [hS.four_le]
  have hS1 : (1 : ℝ) ≤ S := by
    have h1 : (4 : ℝ) ^ 3 ≤ budgetLog S ^ 3 := pow_le_pow_left₀ (by norm_num) hS.four_le 3
    linarith [hS.cube_le]
  have h1 : ∑ i, g i * (thin S x i * (sharpConst - 2 / budgetLog S ^ 2)) =
      (sharpConst - 2 / budgetLog S ^ 2) * ∑ i, thin S x i * g i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [h1]
  refine le_of_shrink (treeValue_nonneg (fun i => (hp i).1.le) (fun i => (hp i).2.le) hg T) fun ε h0 h2 => ?_
  have hn : (0 : ℝ) < n + 1 := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).2 (by linarith)
  have hsmall : ∑ _i : Fin n, 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
    exact (div_le_one hn).2 (by linarith)
  have h1ε : 0 ≤ 1 - ε := by linarith
  let y : Fin n → ℝ := fun i => (1 - ε) * x i + ε * (1 / (n + 1))
  have hy0 : ∀ i, 0 < y i := fun i =>
    add_pos_of_nonneg_of_pos (mul_nonneg h1ε (hx.1 i).1) (by positivity)
  have hy : y ∈ lpFeasible p S := by
    refine ⟨fun i => ⟨(hy0 i).le, ?_⟩, ?_, ?_⟩
    · change (1 - ε) * x i + ε * (1 / (n + 1)) ≤ 1
      linarith [mul_le_mul_of_nonneg_left (hx.1 i).2 h1ε, mul_le_mul_of_nonneg_left hn1 h0.le]
    · change ∑ i, ((1 - ε) * x i + ε * (1 / (n + 1))) ≤ S
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      linarith [mul_le_mul_of_nonneg_left hx.2.1 h1ε, mul_le_mul_of_nonneg_left (hsmall.trans hS1) h0.le]
    · change ∑ i, entropy (p i) * ((1 - ε) * x i + ε * (1 / (n + 1))) ≤ budgetLog S
      have h3 : ∑ i, entropy (p i) * ((1 - ε) * x i + ε * (1 / (n + 1))) =
          (1 - ε) * ∑ i, entropy (p i) * x i + ε * ∑ i, entropy (p i) * (1 / ((n : ℝ) + 1)) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by ring
      have h4 : ∑ i, entropy (p i) * (1 / ((n : ℝ) + 1)) ≤ budgetLog S :=
        (sum_le_sum fun i _ => mul_le_of_le_one_left (by positivity) (entropy_le_one (p i))).trans
          (hsmall.trans (by linarith [hS.four_le]))
      rw [h3]
      linarith [mul_le_mul_of_nonneg_left hx.2.2 h1ε, mul_le_mul_of_nonneg_left h4 h0.le]
  have h3 := split_tree_pos hS hp hy hy0 hg hbest
  refine le_trans ?_ h3
  have h4 : (1 - ε) * ∑ i, thin S x i * g i ≤ ∑ i, thin S y i * g i := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h5 : thin S y i = (1 - ε) * thin S x i + ε * (1 / (n + 1)) *
        ((budgetLog S - 32 * Real.logb 2 (budgetLog S)) / budgetLog S) := by
      change ((1 - ε) * x i + ε * (1 / (n + 1))) * _ = (1 - ε) * (x i * _) + _
      ring
    have h6 : 0 ≤ ε * (1 / ((n : ℝ) + 1)) * ((budgetLog S - 32 * Real.logb 2 (budgetLog S)) / budgetLog S) * g i :=
      mul_nonneg (mul_nonneg (by positivity) (div_nonneg (sub_pos.2 hS.log_lt).le hL.le)) (hg i)
    rw [h5]
    linarith
  linarith [mul_le_mul_of_nonneg_left h4 (loss_facts hS)]

/-- The simplified form of the bound. -/
theorem simple_bound {S : ℕ} (hS : LargeBudget S) : sharpConst - 16 * Real.logb 2 (budgetLog S) / budgetLog S ≤
    (1 - 32 * Real.logb 2 (budgetLog S) / budgetLog S) * (sharpConst - 2 / budgetLog S ^ 2) := by
  have h64 := hS.sixty_four_le
  have h2 := hS.two_le_log
  set ℓ := budgetLog S
  set k := Real.logb 2 ℓ
  have hL : 0 < ℓ := by linarith
  have he : (1 / 9 : ℝ) ≤ Real.exp (-2) := by
    have h4 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have h5 : Real.exp (-2) * (Real.exp 1 * Real.exp 1) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have h6 := mul_le_mul h4 h4 (Real.exp_pos 1).le (by norm_num)
    have h7 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (-2)).le
    linarith
  have h3 : (1 - 32 * k / ℓ) * (sharpConst - 2 / ℓ ^ 2) - (sharpConst - 16 * k / ℓ) =
      (16 * Real.exp (-2) * k * ℓ ^ 2 - 2 * ℓ + 64 * k) / ℓ ^ 3 := by
    unfold sharpConst
    field_simp
    ring
  have h4 : 0 ≤ 16 * Real.exp (-2) * k * ℓ ^ 2 - 2 * ℓ + 64 * k := by
    have h5 : 1 / 9 * 2 ≤ Real.exp (-2) * k := mul_le_mul he h2 (by norm_num) (Real.exp_pos _).le
    have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ℓ)
    have h7 := mul_le_mul_of_nonneg_left h64 hL.le
    nlinarith
  linarith [div_nonneg h4 (pow_pos hL 3).le]

/-- The guarantee for one large budget. -/
theorem split_testing_of_large {S : ℕ} (hS : LargeBudget S) {p x : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1)
    (hx : x ∈ lpFeasible p S) : ∃ μ : PMF (DTree n), (∀ T ∈ μ.support, T.IsSplitTree S) ∧ ∀ i,
      x i * (1 - 32 * Real.logb 2 (budgetLog S) / budgetLog S) * (sharpConst - 2 / budgetLog S ^ 2) ≤
        testProb p μ i ∧
      x i * (sharpConst - 16 * Real.logb 2 (budgetLog S) / budgetLog S) ≤
        x i * (1 - 32 * Real.logb 2 (budgetLog S) / budgetLog S) * (sharpConst - 2 / budgetLog S ^ 2) := by
  have hL : 0 < budgetLog S := by linarith [hS.four_le]
  obtain ⟨μ, hμ, h⟩ := exists_testProb_ge p
    ((finite_splits_le n S).subset fun _ h => h.1 : {T : DTree n | T.IsSplitTree S}.Finite)
    (fun i => thin S x i * (sharpConst - 2 / budgetLog S ^ 2)) fun g hg => exists_split_tree hS hp hx hg
  refine ⟨μ, hμ, fun i => ⟨?_, ?_⟩⟩
  · refine le_trans (le_of_eq ?_) (h i)
    unfold thin
    rw [sub_div, div_self hL.ne']
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (simple_bound hS) (hx.1 i).1

/-- **Split budget.** There is an absolute integer `S₀ ≥ 1` such that the following holds for all `S ≥ S₀`, with
`c = (1 - e⁻²) / 2` and `L = log₂ (S + 1)`. For all `n`, all `p` in `(0,1)ⁿ` and all feasible points `x` of the
entropy linear program, one distribution on the `S`-split trees tests every item `i` with probability at least
`x i * (1 - 32 * log₂ L / L) * (c - 2 / L ^ 2)`, and this bound is at least `x i * (c - 16 * log₂ L / L)`. -/
theorem split_testing :
    ∃ S₀ : ℕ, 1 ≤ S₀ ∧ ∀ S : ℕ, S₀ ≤ S → ∀ (n : ℕ) (p x : Fin n → ℝ), (∀ i, 0 < p i ∧ p i < 1) →
      x ∈ lpFeasible p S →
      ∃ μ : PMF (DTree n), (∀ T ∈ μ.support, T.IsSplitTree S) ∧ ∀ i,
        x i * (1 - 32 * Real.logb 2 (budgetLog S) / budgetLog S) * (sharpConst - 2 / budgetLog S ^ 2) ≤
          testProb p μ i ∧
        x i * (sharpConst - 16 * Real.logb 2 (budgetLog S) / budgetLog S) ≤
          x i * (1 - 32 * Real.logb 2 (budgetLog S) / budgetLog S) *
            (sharpConst - 2 / budgetLog S ^ 2) := by
  obtain ⟨S₀, h⟩ := eventually_atTop.1 eventually_largeBudget
  exact ⟨max S₀ 1, le_max_right _ _, fun S hS n p x hp hx =>
    split_testing_of_large (h S ((le_max_left _ _).trans hS)) hp hx⟩

end AdaptiveTesting
