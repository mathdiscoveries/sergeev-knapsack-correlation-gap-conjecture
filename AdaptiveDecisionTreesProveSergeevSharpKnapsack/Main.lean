/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Rate
public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Sharpness
import Mathlib.Tactic.Linarith

/-!
# The main result

This file combines the parts of the result, each of which is proved in its own file. `knapsack_testing` is in
`Knapsack.lean`, `offline_knapsack` and `sergeev_conjecture` are in `Offline.lean`, the two theorems on sharpness are
in `Sharpness.lean`, `split_testing` is in `SplitBudget.lean`, and `splitRatio_rate` is in `Rate.lean`.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

/-- **The whole result.** Let `c = (1 - e⁻²) / 2`.
1. Let `n ≥ 1`, let the sizes `a` and the means `p` lie in `(0,1]ⁿ` and `x` in `[0,1]ⁿ`, with
   `∑ i, a i * p i * x i ≤ 1`. Then one distribution on the trees of the knapsack model tests every item `i`
   with probability at least `c * x i`.
2. Let `n ≥ 1`, `a` in `[0,1]ⁿ`, `v` in `[0,∞)ⁿ` and `z` in `[0,1]ⁿ` with `∑ i, a i * z i ≤ 1`. Then the
   expected largest value of a feasible subset of the random set `R` is at least `c * ∑ i, v i * z i`. If all
   `v i` are positive, the correlation gap at `z` is at least `c`, which is Sergeev's Conjecture 4.2.
3. No larger constant `b` works. There are `n ≥ 1`, a common size `s` and a common mean `q` in `(0,1]` with
   `n * s * q ≤ 1` for which every distribution on the trees of the knapsack model tests some item with
   probability less than `b`, so 1 fails with `b` for `x = 1`. For the same `n`, `s`, `q` the inequality of 2 also
   fails with `b` for unit values and `z = q`.
4. There are absolute constants `S₀` and `C` such that the following holds for all `S ≥ S₀`, with
   `L = log₂ (S + 1)`. For all `n ≥ 1`, all `p` in `(0,1)ⁿ` and all feasible points `x` of the entropy linear
   program, one distribution on the `S`-split trees tests every item `i` with probability at least
   `x i * (1 - 32 * log₂ L / L) * (c - 2 / L ^ 2)`, which is at least `x i * (c - 16 * log₂ L / L)`. Moreover
   `|c_S - c| ≤ C * log₂ log₂ S / log₂ S`. -/
theorem sharp_testing_offline_and_split_rate :
    (∀ (n : ℕ), 1 ≤ n → ∀ (a p x : Fin n → ℝ), (∀ i, 0 < a i ∧ a i ≤ 1) → (∀ i, 0 < p i ∧ p i ≤ 1) →
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) → ∑ i, a i * p i * x i ≤ 1 →
      ∃ μ : PMF (DTree n), (∀ T ∈ μ.support, T.IsKnapsackTree a) ∧
        ∀ i, sharpConst * x i ≤ testProb p μ i) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ (a v z : Fin n → ℝ), (∀ i, 0 ≤ a i ∧ a i ≤ 1) → (∀ i, 0 ≤ v i) →
      z ∈ fractionalPolytope a →
      sharpConst * ∑ i, v i * z i ≤ expectedBest a v z ∧
        ((∀ i, 0 < v i) → sharpConst ≤ correlationGap a v z)) ∧
    (∀ b : ℝ, sharpConst < b → ∃ (n : ℕ) (s q : ℝ), 1 ≤ n ∧ 0 < s ∧ s ≤ 1 ∧ 0 < q ∧ q ≤ 1 ∧
      (n : ℝ) * s * q ≤ 1 ∧
      (∀ μ : PMF (DTree n), (∀ T ∈ μ.support, T.IsKnapsackTree fun _ => s) →
        ∃ i, testProb (fun _ => q) μ i < b) ∧
      expectedBest (fun _ : Fin n => s) (fun _ => 1) (fun _ => q) < b * (n * q)) ∧
    ∃ S₀ : ℕ, 2 ≤ S₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ S : ℕ, S₀ ≤ S →
      (∀ (n : ℕ), 1 ≤ n → ∀ (p x : Fin n → ℝ), (∀ i, 0 < p i ∧ p i < 1) → x ∈ lpFeasible p S →
        ∃ μ : PMF (DTree n), (∀ T ∈ μ.support, T.IsSplitTree S) ∧ ∀ i,
          x i * (1 - 32 * Real.logb 2 (budgetLog S) / budgetLog S) * (sharpConst - 2 / budgetLog S ^ 2) ≤
            testProb p μ i ∧
          x i * (sharpConst - 16 * Real.logb 2 (budgetLog S) / budgetLog S) ≤
            x i * (1 - 32 * Real.logb 2 (budgetLog S) / budgetLog S) *
              (sharpConst - 2 / budgetLog S ^ 2)) ∧
      |splitRatio S - sharpConst| ≤ C * Real.logb 2 (Real.logb 2 S) / Real.logb 2 S := by
  refine ⟨fun n _ a p x ha hp hx hload => knapsack_testing a p x ha hp hx hload, fun n _ a v z ha hv hz =>
    ⟨offline_knapsack a v z ha hv hz, fun hv' => sergeev_conjecture a v z ha hv' hz⟩, fun b hb => ?_, ?_⟩
  · obtain ⟨n, s, q, hn, hs, hs1, hq, hq1, hload, h⟩ := exists_family hb
    exact ⟨n, s, q, hn, by linarith, hs1, hq, hq1, hload, family_testing hs hs1 hq hq1 h, by
      rwa [expectedBest_family hs hs1]⟩
  · obtain ⟨S₁, h1, hsplit⟩ := split_testing
    obtain ⟨S₂, h2, C, hC, hrate⟩ := splitRatio_rate
    exact ⟨max S₁ S₂, h2.trans (le_max_right _ _), C, hC, fun S hS =>
      ⟨fun n _ p x hp hx => hsplit S ((le_max_left _ _).trans hS) n p x hp hx,
        hrate S ((le_max_right _ _).trans hS)⟩⟩

end AdaptiveTesting
