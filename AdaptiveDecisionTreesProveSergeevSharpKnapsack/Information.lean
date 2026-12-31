/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Maxima
public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Trees
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The linear program bounds the explained variance

This is Lemma 10 of the written proof. For a tree with at most `S` splits that tests no item twice on a path, the
testing probabilities are a feasible point of the entropy linear program, see `treeTestProb_mem_lpFeasible`. With
`explainedVariance_eq` this gives `opt_le_optLP`: no `S`-split tree explains more than the optimum of the program, so
every ratio in `splitRatios S` is at most `1`.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset

variable {n : ℕ}

/-- The entropy of one split followed by codes for `a` and `b` leaves is at most the logarithm of `a + b`. -/
theorem entropy_step {q a b : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    entropy q + q * Real.logb 2 a + (1 - q) * Real.logb 2 b ≤ Real.logb 2 (a + b) := by
  have hl := Real.log_pos one_lt_two
  have key : -(q * Real.log q) - (1 - q) * Real.log (1 - q) + q * Real.log a +
      (1 - q) * Real.log b ≤ Real.log (a + b) := by
    rcases h0.eq_or_lt with rfl | h0
    · simpa using Real.log_le_log hb (by linarith)
    rcases h1.eq_or_lt with rfl | h1
    · simpa using Real.log_le_log ha (by linarith)
    have h2 : 0 < 1 - q := by linarith
    have hs : 0 < a + b := by linarith
    have e1 := Real.log_le_sub_one_of_pos (x := a / (q * (a + b))) (by positivity)
    have e2 := Real.log_le_sub_one_of_pos (x := b / ((1 - q) * (a + b))) (by positivity)
    rw [Real.log_div ha.ne' (by positivity), Real.log_mul h0.ne' hs.ne'] at e1
    rw [Real.log_div hb.ne' (by positivity), Real.log_mul h2.ne' hs.ne'] at e2
    have f1 := mul_le_mul_of_nonneg_left e1 h0.le
    have f2 := mul_le_mul_of_nonneg_left e2 h2.le
    have g1 : q * (a / (q * (a + b)) - 1) + (1 - q) * (b / ((1 - q) * (a + b)) - 1) = 0 := by
      field_simp
      ring
    linarith
  have := div_le_div_of_nonneg_right key hl.le
  unfold entropy Real.logb
  calc _ = _ := by ring
    _ ≤ _ := this

/-- The mean information of a tree is at most the logarithm of its number of leaves. -/
theorem treeValue_entropy_le {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (T : DTree n) :
    ∀ J : Finset (Fin n), T.Within J → treeValue p (fun i => entropy (p i)) T ≤ Real.logb 2 (T.splits + 1) := by
  induction T with
  | leaf =>
    intro J _
    simp [treeValue_leaf, DTree.splits]
  | node i s f ihs ihf =>
    intro J hT
    rw [treeValue_node _ _ hT.2.1 hT.2.2 (notMem_erase i J), DTree.splits]
    have h2 : (0 : ℝ) ≤ s.splits := Nat.cast_nonneg _
    have h3 : (0 : ℝ) ≤ f.splits := Nat.cast_nonneg _
    have h4 := entropy_step (h0 i) (h1 i) (a := s.splits + 1) (b := f.splits + 1) (by linarith) (by linarith)
    have h5 := mul_le_mul_of_nonneg_left (ihs _ hT.2.1) (h0 i)
    have h6 := mul_le_mul_of_nonneg_left (ihf _ hT.2.2) (sub_nonneg.2 (h1 i))
    push_cast
    rw [show (s.splits : ℝ) + f.splits + 1 + 1 = s.splits + 1 + (f.splits + 1) by ring]
    linarith

/-- The expected number of tests is at most the number of splits. -/
theorem treeValue_le_splits {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (T : DTree n) :
    ∀ J : Finset (Fin n), T.Within J → treeValue p (fun _ => 1) T ≤ T.splits := by
  induction T with
  | leaf =>
    intro J _
    simp [treeValue_leaf, DTree.splits]
  | node i s f ihs ihf =>
    intro J hT
    rw [treeValue_node _ _ hT.2.1 hT.2.2 (notMem_erase i J)]
    have hq := h1 i
    have h2 := mul_le_of_le_one_left (Nat.cast_nonneg s.splits : (0 : ℝ) ≤ _) hq
    have h3 := mul_le_of_le_one_left (Nat.cast_nonneg f.splits : (0 : ℝ) ≤ _)
      (show 1 - p i ≤ 1 by linarith [h0 i])
    have h4 := mul_le_mul_of_nonneg_left (ihs _ hT.2.1) (h0 i)
    have h5 := mul_le_mul_of_nonneg_left (ihf _ hT.2.2) (show 0 ≤ 1 - p i by linarith)
    simp only [DTree.splits]
    push_cast
    linarith

/-- **Lemma 10 of the written proof.** The testing probabilities of an `S`-split tree are feasible for the entropy
linear program. -/
theorem treeTestProb_mem_lpFeasible {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) {S : ℕ} {T : DTree n}
    (hT : T.IsSplitTree S) : treeTestProb p T ∈ lpFeasible p S := by
  have hS : (T.splits : ℝ) ≤ S := by exact_mod_cast hT.1
  have hw := DTree.Distinct.within hT.2
  refine ⟨fun i => ⟨treeTestProb_nonneg h0 h1 T i, treeTestProb_le_one h0 h1 T i⟩, ?_, ?_⟩
  · have h2 := treeValue_le_splits h0 h1 T univ hw
    simp only [treeValue, one_mul] at h2
    exact h2.trans hS
  · exact (treeValue_entropy_le h0 h1 T univ hw).trans
      (Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith))

/-- The entropy linear program bounds the explained variance of the `S`-split trees. -/
theorem opt_le_optLP {p : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) (w : Fin n → ℝ) (S : ℕ) :
    opt p w S ≤ optLP p w S := by
  obtain ⟨⟨T, hT, h⟩, -⟩ := opt_isGreatest p w S
  rw [← h, explainedVariance_eq p w hT.2 hp]
  exact (optLP_isGreatest p w S).2
    ⟨_, treeTestProb_mem_lpFeasible (fun i => (hp i).1.le) (fun i => (hp i).2.le) hT, rfl⟩

end AdaptiveTesting
