/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The suprema are maxima, and the case of one split

The largest value of a feasible set, the largest explained variance of an `S`-split tree and the optimum of the
entropy linear program are attained. For `S = 1` the last two agree when `p` lies in `(0,1)ⁿ` and `n ≥ 1`: both
are the largest gain. So `c_1 = 1`.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset

variable {n : ℕ}

/-! ## The three maxima -/

theorem bestValue_isGreatest (a v : Fin n → ℝ) (R : Finset (Fin n)) :
    IsGreatest ((fun B : Finset (Fin n) => ∑ i ∈ B, v i) '' {B | B ⊆ R ∧ ∑ i ∈ B, a i ≤ 1})
      (bestValue a v R) := by
  have hf : ((fun B : Finset (Fin n) => ∑ i ∈ B, v i) '' {B | B ⊆ R ∧ ∑ i ∈ B, a i ≤ 1}).Finite :=
    (Set.toFinite _).image _
  have hne : ((fun B : Finset (Fin n) => ∑ i ∈ B, v i) '' {B | B ⊆ R ∧ ∑ i ∈ B, a i ≤ 1}).Nonempty :=
    ⟨_, ∅, by simp, rfl⟩
  exact ⟨hne.csSup_mem hf, fun _ h => le_csSup hf.bddAbove h⟩

theorem finite_splits_le (n S : ℕ) : {T : DTree n | T.splits ≤ S}.Finite := by
  induction S with
  | zero =>
    refine (Set.finite_singleton (DTree.leaf : DTree n)).subset fun T hT => ?_
    cases T with
    | leaf => rfl
    | node i a b => simp [DTree.splits] at hT
  | succ S ih =>
    refine ((Set.finite_singleton (DTree.leaf : DTree n)).union
      ((Set.finite_univ (α := Fin n)).prod (ih.prod ih) |>.image
        fun u => DTree.node u.1 u.2.1 u.2.2)).subset fun T hT => ?_
    cases T with
    | leaf => exact Or.inl rfl
    | node i a b =>
      simp only [Set.mem_ofPred_eq, DTree.splits] at hT
      exact Or.inr ⟨(i, a, b), ⟨trivial, by simp only [Set.mem_ofPred_eq]; omega,
        by simp only [Set.mem_ofPred_eq]; omega⟩, rfl⟩

theorem isSplitTree_leaf (S : ℕ) : (DTree.leaf : DTree n).IsSplitTree S :=
  ⟨Nat.zero_le _, by simp [DTree.Distinct, DTree.paths]⟩

theorem opt_isGreatest (p w : Fin n → ℝ) (S : ℕ) :
    IsGreatest (explainedVariance p w '' {T | T.IsSplitTree S}) (opt p w S) := by
  have hf := ((finite_splits_le n S).subset fun T (hT : T.IsSplitTree S) => hT.1).image
    (explainedVariance p w)
  have hne : (explainedVariance p w '' {T | T.IsSplitTree S}).Nonempty :=
    ⟨_, _, isSplitTree_leaf S, rfl⟩
  exact ⟨hne.csSup_mem hf, fun _ h => le_csSup hf.bddAbove h⟩

theorem opt_nonneg (p w : Fin n → ℝ) (S : ℕ) : 0 ≤ opt p w S := by
  rw [← explainedVariance_leaf p w]
  exact (opt_isGreatest p w S).2 ⟨_, isSplitTree_leaf S, rfl⟩

theorem budgetLog_nonneg (S : ℕ) : 0 ≤ budgetLog S :=
  Real.logb_nonneg one_lt_two (by linarith [(Nat.cast_nonneg S : (0 : ℝ) ≤ S)])

theorem zero_mem_lpFeasible (p : Fin n → ℝ) (S : ℕ) : (fun _ => 0) ∈ lpFeasible p S :=
  ⟨fun _ => ⟨le_rfl, zero_le_one⟩, by simp, by simpa using budgetLog_nonneg S⟩

theorem isCompact_lpFeasible (p : Fin n → ℝ) (S : ℕ) : IsCompact (lpFeasible p S) := by
  refine (isCompact_univ_pi fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    ?_ fun x hx i _ => hx.1 i
  have h1 : IsClosed {x : Fin n → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (continuous_apply i) continuous_const)
  have h2 : IsClosed {x : Fin n → ℝ | ∑ i, x i ≤ S} :=
    isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have h3 : IsClosed {x : Fin n → ℝ | ∑ i, entropy (p i) * x i ≤ budgetLog S} :=
    isClosed_le (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i))
      continuous_const
  exact h1.inter (h2.inter h3)

theorem optLP_isGreatest (p w : Fin n → ℝ) (S : ℕ) :
    IsGreatest (lpValue p w '' lpFeasible p S) (optLP p w S) := by
  have hc : Continuous (lpValue p w) :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)
  exact ((isCompact_lpFeasible p S).image hc).isGreatest_sSup ⟨_, _, zero_mem_lpFeasible p S, rfl⟩

/-! ## Values for one split -/

theorem entropy_eq (t : ℝ) : entropy t = Real.binEntropy t / Real.log 2 := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
  unfold entropy Real.logb
  ring

theorem entropy_le_one (t : ℝ) : entropy t ≤ 1 := by
  rw [entropy_eq, div_le_one (Real.log_pos one_lt_two)]
  exact Real.binEntropy_le_log_two

theorem entropy_half : entropy (1 / 2) = 1 := by
  rw [entropy_eq, one_div, Real.binEntropy_two_inv, div_self (Real.log_pos one_lt_two).ne']

theorem budgetLog_one : budgetLog 1 = 1 := by
  have : ((1 : ℕ) + 1 : ℝ) = 2 := by norm_num
  rw [budgetLog, this, Real.logb_self_eq_one one_lt_two]

theorem gain_nonneg {p : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) (w : Fin n → ℝ) (i : Fin n) :
    0 ≤ gain p w i :=
  mul_nonneg (sq_nonneg _) (mul_nonneg (hp i).1.le (sub_nonneg.2 (hp i).2.le))

theorem distinct_split (i : Fin n) : (DTree.node i DTree.leaf DTree.leaf).Distinct := by
  simp [DTree.Distinct, DTree.paths]

/-- One split on item `i` explains the gain of `i`. -/
theorem explainedVariance_split {p : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) (w : Fin n → ℝ)
    (i : Fin n) : explainedVariance p w (DTree.node i DTree.leaf DTree.leaf) = gain p w i := by
  rw [explainedVariance_eq p w (distinct_split i) hp, sum_eq_single i]
  · rw [treeTestProb_node_self, mul_one]
  · intro j _ hj
    rw [treeTestProb_node_ne p hj, treeTestProb_leaf, treeTestProb_leaf]
    ring
  · simp

theorem single_mem (p : Fin n → ℝ) {S : ℕ} (hS : 1 ≤ S) (i : Fin n) :
    (Pi.single i 1 : Fin n → ℝ) ∈ lpFeasible p S := by
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  refine ⟨fun j => ?_, by simpa using hS', ?_⟩
  · by_cases h : j = i
    · subst h; simp
    · simp [h]
  · have h1 : budgetLog 1 ≤ budgetLog S :=
      Real.logb_le_logb_of_le one_lt_two (by norm_num) (by push_cast; linarith)
    rw [budgetLog_one] at h1
    simpa [Pi.single_apply] using (entropy_le_one (p i)).trans h1

theorem gain_le_optLP (p w : Fin n → ℝ) {S : ℕ} (hS : 1 ≤ S) (i : Fin n) :
    gain p w i ≤ optLP p w S :=
  (optLP_isGreatest p w S).2 ⟨_, single_mem p hS i, by simp [lpValue, Pi.single_apply]⟩

theorem gain_le_opt {p : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) (w : Fin n → ℝ) {S : ℕ}
    (hS : 1 ≤ S) (i : Fin n) : gain p w i ≤ opt p w S :=
  (opt_isGreatest p w S).2 ⟨_, ⟨by simpa [DTree.splits] using hS, distinct_split i⟩,
    explainedVariance_split hp w i⟩

/-- For one split both optima are the largest gain. -/
theorem opt_one {p : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) (w : Fin n → ℝ) {i : Fin n}
    (hi : ∀ j, gain p w j ≤ gain p w i) : opt p w 1 = gain p w i ∧ optLP p w 1 = gain p w i := by
  constructor
  · refine le_antisymm ?_ (gain_le_opt hp w le_rfl i)
    obtain ⟨T, hT, h⟩ := (opt_isGreatest p w 1).1
    rw [← h]
    cases T with
    | leaf => rw [explainedVariance_leaf]; exact gain_nonneg hp w i
    | node j a b =>
      have h1 : a.splits + b.splits + 1 ≤ 1 := hT.1
      have hleaf : ∀ T : DTree n, T.splits = 0 → T = DTree.leaf := by
        intro T hT
        cases T with
        | leaf => rfl
        | node => simp [DTree.splits] at hT
      rw [hleaf a (by omega), hleaf b (by omega), explainedVariance_split hp]
      exact hi j
  · refine le_antisymm ?_ (gain_le_optLP p w le_rfl i)
    obtain ⟨x, hx, h⟩ := (optLP_isGreatest p w 1).1
    rw [← h]
    calc lpValue p w x ≤ ∑ j, gain p w i * x j :=
          sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hi j) (hx.1 j).1
      _ = gain p w i * ∑ j, x j := (mul_sum _ _ _).symm
      _ ≤ gain p w i * 1 := mul_le_mul_of_nonneg_left (by simpa using hx.2.1) (gain_nonneg hp w i)
      _ = gain p w i := mul_one _

/-! ## The ratios -/

theorem splitRatios_nonneg {S : ℕ} {r : ℝ} (hr : r ∈ splitRatios S) : 0 ≤ r := by
  obtain ⟨n, p, w, -, -, h, rfl⟩ := hr
  exact div_nonneg (opt_nonneg p w S) h.le

theorem splitRatios_nonempty {S : ℕ} (hS : 1 ≤ S) : (splitRatios S).Nonempty := by
  refine ⟨_, 1, fun _ => 1 / 2, fun _ => 1, le_rfl, fun _ => by norm_num, ?_, rfl⟩
  exact (by norm_num [gain] : (0 : ℝ) < gain (fun _ : Fin 1 => 1 / 2) (fun _ => 1) 0).trans_le
    (gain_le_optLP _ _ hS 0)

theorem splitRatio_isGLB {S : ℕ} (hS : 1 ≤ S) : IsGLB (splitRatios S) (splitRatio S) :=
  isGLB_csInf (splitRatios_nonempty hS) ⟨0, fun _ => splitRatios_nonneg⟩

theorem splitRatios_one : splitRatios 1 = {1} := by
  refine (Set.Nonempty.subset_singleton_iff (splitRatios_nonempty le_rfl)).1 ?_
  rintro r ⟨n, p, w, hn, hp, h, rfl⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max (gain p w)
  obtain ⟨h1, h2⟩ := opt_one hp w hi
  rw [Set.mem_singleton_iff, h1, h2, div_self]
  rw [h2] at h
  exact h.ne'

theorem splitRatio_one : splitRatio 1 = 1 := by
  rw [splitRatio, splitRatios_one, csInf_singleton]

theorem maxima_attained :
    (∀ (n : ℕ) (a v : Fin n → ℝ) (R : Finset (Fin n)),
      IsGreatest ((fun B : Finset (Fin n) => ∑ i ∈ B, v i) '' {B | B ⊆ R ∧ ∑ i ∈ B, a i ≤ 1})
        (bestValue a v R)) ∧
    (∀ (n : ℕ) (p w : Fin n → ℝ) (S : ℕ),
      IsGreatest (explainedVariance p w '' {T | T.IsSplitTree S}) (opt p w S) ∧
      IsGreatest (lpValue p w '' lpFeasible p S) (optLP p w S)) ∧
    ∀ S : ℕ, 1 ≤ S → (splitRatios S).Nonempty ∧ IsGLB (splitRatios S) (splitRatio S) :=
  ⟨fun _ => bestValue_isGreatest, fun _ p w S => ⟨opt_isGreatest p w S, optLP_isGreatest p w S⟩,
    fun _ hS => ⟨splitRatios_nonempty hS, splitRatio_isGLB hS⟩⟩

end AdaptiveTesting
