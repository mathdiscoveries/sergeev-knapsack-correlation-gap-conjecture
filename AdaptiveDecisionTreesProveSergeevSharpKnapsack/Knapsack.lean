/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Duality
public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Thinning
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trees in the knapsack model

This is the first part of Section 5 of the written proof. Let the sizes `a i` and the means `p i` lie in `(0,1]` and the
targets `x i` in `[0,1]`, with `∑ i, a i * p i * x i ≤ 1`. Then for all nonnegative prices `g i` some tree of the
knapsack model has the sum of its testing probabilities, weighted by the prices, at least
`(1 - e⁻²) / 2 * ∑ i, g i * x i`, see `exists_knapsack_tree`. Duality turns this into `knapsack_testing`.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset

variable {n : ℕ}

theorem Block.fits {o : Fin n → Bool} {a : Fin n → ℝ} (ho : ∀ i, o i = true) {J : Finset (Fin n)} {r : ℝ}
    {T : DTree n} (h : Block o a (fun _ => 0) J r T) : T.Fits a r := by
  induction h with
  | stop => trivial
  | test _ _ hr _ _ ihs ihf =>
    rw [mkNode, ite_eq_left (ho _)]
    rw [sub_zero] at ihf
    exact ⟨hr, ihs, ihf⟩

theorem Chain.fits {o : Fin n → Bool} {a : Fin n → ℝ} (ho : ∀ i, o i = true) (ha : ∀ i, a i ≤ 1)
    {J C : Finset (Fin n)} {T : DTree n} (h : Chain o a (fun _ => 0) J C T) : T.Fits a 1 := by
  induction h with
  | exit h => exact h.fits ho
  | test _ _ hs _ ihf =>
    rw [mkNode, ite_eq_left (ho _)]
    exact ⟨ha _, hs.fits ho, ihf⟩

theorem finite_knapsackTree (a : Fin n → ℝ) : {T : DTree n | T.IsKnapsackTree a}.Finite :=
  DTree.finite_distinct.subset fun _ h => h.1

/-- The weights of the eligibility are probabilities. -/
theorem seed_facts {b : Fin n → ℝ} (h0 : ∀ i, 0 ≤ b i) (h1 : ∀ i, b i ≤ 1) :
    (∀ i k, 0 ≤ (![0, 1 - b i, b i] : Fin 3 → ℝ) k) ∧ ∀ i, ∑ k, (![0, 1 - b i, b i] : Fin 3 → ℝ) k = 1 := by
  refine ⟨fun i k => ?_, fun i => by simp [Fin.sum_univ_three]⟩
  fin_cases k
  · exact le_rfl
  · exact sub_nonneg.2 (h1 i)
  · exact h0 i

/-- A number is at most a nonnegative bound if all its proper fractions are. -/
theorem le_of_shrink {K V : ℝ} (hV : 0 ≤ V) (h : ∀ ε : ℝ, 0 < ε → ε < 1 → (1 - ε) * K ≤ V) : K ≤ V := by
  by_contra hc
  rw [not_le] at hc
  have hK : 0 < K := hV.trans_lt hc
  have h1 := h ((K - V) / (2 * K)) (div_pos (by linarith) (by linarith)) ((div_lt_one (by linarith)).2 (by linarith))
  have h2 : (1 - (K - V) / (2 * K)) * K = (K + V) / 2 := by field_simp; ring
  rw [h2] at h1
  linarith

/-- For positive `x` one tree of the knapsack model is good for the given prices. -/
theorem exists_knapsack_tree_pos (a p x g : Fin n → ℝ) (ha : ∀ i, 0 < a i ∧ a i ≤ 1) (hp : ∀ i, 0 < p i ∧ p i ≤ 1)
    (hx : ∀ i, 0 < x i ∧ x i ≤ 1) (hload : ∑ i, a i * p i * x i ≤ 1) (hg : ∀ i, 0 ≤ g i) :
    ∃ T : DTree n, T.IsKnapsackTree a ∧ sharpConst * ∑ i, g i * x i ≤ ∑ i, g i * treeTestProb p T i := by
  let t : Thinned n :=
    { p := p
      o := fun _ => true
      γ := g
      a := a
      z := fun _ => 0
      e := x
      d := fun i => a i * p i * x i
      p_nonneg := fun i => (hp i).1.le
      p_le := fun i => (hp i).2
      q_pos := fun i => (hp i).1
      γ_nonneg := hg
      a_pos := fun i => (ha i).1
      a_le := fun i => (ha i).2
      z_nonneg := fun _ => le_rfl
      z_medium := fun _ _ => rfl
      e_pos := fun i => (hx i).1
      e_le := fun i => (hx i).2
      load := fun i => le_of_eq (by simp only [succProb, ite_true]; ring)
      load_small := fun i _ => le_of_eq (by simp only [succProb, ite_true]; ring)
      sum_load := hload }
  obtain ⟨b, hb, h⟩ := t.value_ge
  obtain ⟨h0, h1⟩ := seed_facts (fun i => (hb i).1) fun i => (hb i).2.1
  obtain ⟨σ, hσ⟩ := exists_mix_le h0 h1 fun σ => mix (bern t.e) fun ρ =>
    chainValue t.p t.γ t.o t.a t.z (enabled ρ (Game.available σ)) (enabled ρ (Game.eligible σ))
  obtain ⟨ρ, hρ⟩ := exists_mix_le t.bern_nonneg (bern_sum t.e) fun ρ =>
    chainValue t.p t.γ t.o t.a t.z (enabled ρ (Game.available σ)) (enabled ρ (Game.eligible σ))
  obtain ⟨T, hT, hv⟩ := (chainValue_isGreatest (o := t.o) (a := t.a) (z := t.z) t.p t.γ
    (enabled ρ (Game.available σ)) (enabled ρ (Game.eligible σ))).1
  have hT' : Chain t.o t.a (fun _ => 0) _ _ T := hT
  refine ⟨T, ⟨hT'.within.distinct, hT'.fits (fun _ => rfl) t.a_le⟩, ?_⟩
  have h2 : ∑ i, g i * x i = ∑ i, t.e i * t.γ i := sum_congr rfl fun i _ => mul_comm _ _
  rw [h2]
  exact (h.trans (hσ.trans hρ)).trans hv.symm.le

/-- For every choice of nonnegative prices one tree of the knapsack model is good. -/
theorem exists_knapsack_tree (a p x g : Fin n → ℝ) (ha : ∀ i, 0 < a i ∧ a i ≤ 1) (hp : ∀ i, 0 < p i ∧ p i ≤ 1)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hload : ∑ i, a i * p i * x i ≤ 1) (hg : ∀ i, 0 ≤ g i) :
    ∃ T : DTree n, T.IsKnapsackTree a ∧ ∑ i, g i * (sharpConst * x i) ≤ ∑ i, g i * treeTestProb p T i := by
  have hleaf : (DTree.leaf : DTree n).IsKnapsackTree a := ⟨by simp [DTree.Distinct, DTree.paths], trivial⟩
  obtain ⟨T, hT, hmax⟩ := (finite_knapsackTree a).exists_maximalFor (fun T => ∑ i, g i * treeTestProb p T i) _
    ⟨_, hleaf⟩
  have hbest : ∀ T' : DTree n, T'.IsKnapsackTree a →
      ∑ i, g i * treeTestProb p T' i ≤ ∑ i, g i * treeTestProb p T i := fun T' hT' => by
    rcases le_total (∑ i, g i * treeTestProb p T' i) (∑ i, g i * treeTestProb p T i) with h | h
    · exact h
    · exact hmax hT' h
  refine ⟨T, hT, ?_⟩
  have hc0 : 0 ≤ sharpConst := (mom_facts.1.trans (mom_facts.2.1.trans mom_facts.2.2)).le
  have h1 : ∑ i, g i * (sharpConst * x i) = sharpConst * ∑ i, g i * x i := by
    rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  rw [h1]
  refine le_of_shrink ?_ fun ε h0 h2 => ?_
  · exact sum_nonneg fun i _ => mul_nonneg (hg i)
      (treeTestProb_nonneg (fun i => (hp i).1.le) (fun i => (hp i).2) T i)
  · have hn : (0 : ℝ) < n + 1 := by positivity
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    obtain ⟨T', hT', h3⟩ := exists_knapsack_tree_pos a p (fun i => (1 - ε) * x i + ε * (1 / (n + 1))) g ha hp
      (fun i => ⟨add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hx i).1) (by positivity), by
        linarith [mul_le_mul_of_nonneg_left (hx i).2 (show 0 ≤ 1 - ε by linarith),
          mul_le_mul_of_nonneg_left hn1 h0.le]⟩)
      (by
        have h4 : ∑ i, a i * p i * ((1 - ε) * x i + ε * (1 / (n + 1))) =
            (1 - ε) * ∑ i, a i * p i * x i + ε * ∑ i, a i * p i * (1 / ((n : ℝ) + 1)) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
        have h5 : ∑ i, a i * p i * (1 / ((n : ℝ) + 1)) ≤ 1 := by
          have h6 : ∑ i, a i * p i * (1 / ((n : ℝ) + 1)) ≤ ∑ _i : Fin n, 1 / ((n : ℝ) + 1) :=
            sum_le_sum fun i _ => mul_le_of_le_one_left (by positivity)
              ((mul_le_mul (ha i).2 (hp i).2 (hp i).1.le zero_le_one).trans_eq (one_mul 1))
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div] at h6
          exact h6.trans ((div_le_one hn).2 (by linarith))
        rw [h4]
        linarith [mul_le_mul_of_nonneg_left hload (show 0 ≤ 1 - ε by linarith), mul_le_mul_of_nonneg_left h5 h0.le])
      hg
    refine le_trans ?_ (h3.trans (hbest T' hT'))
    have h4 : (1 - ε) * ∑ i, g i * x i ≤ ∑ i, g i * ((1 - ε) * x i + ε * (1 / (n + 1))) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have := mul_nonneg (hg i) (show 0 ≤ ε * (1 / ((n : ℝ) + 1)) by positivity)
      linarith
    linarith [mul_le_mul_of_nonneg_left h4 hc0]

/-- **Knapsack testing.** Let the sizes `a` and the means `p` lie in `(0,1]ⁿ` and `x` in `[0,1]ⁿ`, with
`∑ i, a i * p i * x i ≤ 1`. Then one distribution on the trees of the knapsack model tests every item `i` with
probability at least `(1 - e⁻²) / 2 * x i`. -/
theorem knapsack_testing {n : ℕ} (a p x : Fin n → ℝ) (ha : ∀ i, 0 < a i ∧ a i ≤ 1)
    (hp : ∀ i, 0 < p i ∧ p i ≤ 1) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hload : ∑ i, a i * p i * x i ≤ 1) :
    ∃ μ : PMF (DTree n), (∀ T ∈ μ.support, T.IsKnapsackTree a) ∧
      ∀ i, sharpConst * x i ≤ testProb p μ i := by
  obtain ⟨μ, hμ, h⟩ := exists_testProb_ge p (finite_knapsackTree a) (fun i => sharpConst * x i) fun g hg =>
    exists_knapsack_tree a p x g ha hp hx hload hg
  exact ⟨μ, hμ, h⟩

end AdaptiveTesting
