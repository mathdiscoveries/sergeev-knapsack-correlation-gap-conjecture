/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Information
public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.SplitBudget
import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Offline
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rate of convergence of the worst ratio

This is the end of Section 6 of the written proof. The lower bound for `c_S` applies `split_testing` to an optimal
point of the entropy linear program, see `splitRatio_ge`. The upper bound uses `⌊B / q⌋` equal items with the small
mean `q = 1 / (L * √(S + 1))` and a number `B` just below `2`, see `splitRatio_le`. All of them together are feasible
for the linear program, but a tree with `S` splits explains little more than its path of outcomes `0`.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset Filter

variable {n : ℕ}

/-! ## The lower bound -/

theorem splitRatio_ge {S : ℕ} (hS : LargeBudget S) :
    sharpConst - 16 * Real.logb 2 (budgetLog S) / budgetLog S ≤ splitRatio S := by
  have hS1 : 1 ≤ S := by
    have h1 : (4 : ℝ) ^ 3 ≤ budgetLog S ^ 3 := pow_le_pow_left₀ (by norm_num) hS.four_le 3
    have h2 : (1 : ℝ) ≤ S := by linarith [hS.cube_le]
    exact_mod_cast h2
  refine (splitRatio_isGLB hS1).2 ?_
  rintro _ ⟨n, p, w, -, hp, hpos, rfl⟩
  rw [le_div_iff₀ hpos]
  obtain ⟨x, hx, hval⟩ := (optLP_isGreatest p w S).1
  obtain ⟨μ, hμ, h⟩ := split_testing_of_large hS hp hx
  have h1 := sum_testProb_le p ((finite_splits_le n S).subset fun _ h => h.1 :
    {T : DTree n | T.IsSplitTree S}.Finite) (g := gain p w) (V := opt p w S) hμ fun T hT => by
      rw [← explainedVariance_eq p w hT.2 hp]
      exact (opt_isGreatest p w S).2 ⟨T, hT, rfl⟩
  refine le_trans ?_ h1
  rw [← hval, lpValue, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h2 := mul_le_mul_of_nonneg_left ((h i).2.trans (h i).1) (gain_nonneg hp w i)
  linarith

/-! ## Equal items -/

/-- For equal means `q` the nodes on the path of the outcomes `0` contribute at most a geometric sum to the expected
number of tests, and every other node at most `q`. -/
theorem treeValue_equal_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (T : DTree n) : ∀ J : Finset (Fin n), T.Within J →
    treeValue (fun _ => q) (fun _ => 1) T ≤ ∑ k ∈ range #J, (1 - q) ^ k + q * T.splits := by
  induction T with
  | leaf =>
    intro J _
    simp only [treeValue_leaf, DTree.splits, Nat.cast_zero, mul_zero, add_zero]
    exact sum_nonneg fun k _ => pow_nonneg (by linarith) k
  | node i s f _ ihf =>
    intro J hT
    rw [treeValue_node _ _ hT.2.1 hT.2.2 (notMem_erase i J), ← card_erase_add_one hT.1, sum_range_succ', pow_zero]
    have hq : 0 ≤ 1 - q := by linarith
    have e1 := mul_le_mul_of_nonneg_left (ihf _ hT.2.2) hq
    have e2 := mul_le_mul_of_nonneg_left (treeValue_le_splits (fun _ => h0) (fun _ => h1) s _ hT.2.1) h0
    have e3 : ∑ k ∈ range #(J.erase i), (1 - q) ^ (k + 1) = (1 - q) * ∑ k ∈ range #(J.erase i), (1 - q) ^ k := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    have e4 : 0 ≤ q * (q * (f.splits : ℝ)) := by positivity
    simp only [DTree.splits]
    push_cast
    linarith

/-- `e^(-c / (1 - q)) ≤ (1 - q)^n` if `n q ≤ c`. -/
theorem exp_le_pow {q c : ℝ} (h1 : q < 1) {n : ℕ} (hn : n * q ≤ c) :
    Real.exp (-(c / (1 - q))) ≤ (1 - q) ^ n := by
  have hq : 0 < 1 - q := by linarith
  have h2 := Real.one_sub_inv_le_log_of_pos hq
  rw [← Real.exp_log hq, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  rw [Real.exp_log hq]
  have h3 : 1 - (1 - q)⁻¹ = -(q / (1 - q)) := by field_simp; ring
  rw [h3] at h2
  have h4 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have h5 : (n : ℝ) * q / (1 - q) ≤ c / (1 - q) := div_le_div_of_nonneg_right hn hq.le
  have h6 : (n : ℝ) * -(q / (1 - q)) = -(n * q / (1 - q)) := by ring
  linarith

/-- The entropy of a small mean. -/
theorem entropy_le_of_small {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 1 / 2) : entropy q ≤ q * (-Real.logb 2 q + 2) := by
  have h2 : 0 < 1 - q := by linarith
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl : -Real.log (1 - q) * (1 - q) ≤ q := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 h2)
    rw [Real.log_inv] at this
    have h3 := mul_le_mul_of_nonneg_right this h2.le
    rw [sub_mul, inv_mul_cancel₀ h2.ne'] at h3
    linarith
  have h3 : -((1 - q) * Real.logb 2 (1 - q)) ≤ 2 * q := by
    have h4 : -((1 - q) * Real.logb 2 (1 - q)) = -Real.log (1 - q) * (1 - q) / Real.log 2 := by
      rw [Real.logb]
      ring
    rw [h4, div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left hl2.le h0.le
    linarith
  unfold entropy
  linarith

/-- The instance with `⌊B / q⌋` equal items. -/
theorem ratio_equal_le {S : ℕ} {q B : ℝ} (h0 : 0 < q) (h1 : q ≤ 1 / 2) (hB : 1 < B) (hS : B / q ≤ S)
    (hL : B * (-Real.logb 2 q + 2) ≤ budgetLog S) :
    splitRatio S ≤ ((1 - Real.exp (-(B / (1 - q)))) + S * q ^ 2) / (B - q) := by
  set n := ⌊B / q⌋₊ with hn
  have hBq : 0 ≤ B / q := by positivity
  have hn1 : (n : ℝ) * q ≤ B := by
    have := Nat.floor_le hBq
    rwa [← hn, le_div_iff₀ h0] at this
  have hn2 : B - q ≤ n * q := by
    have := Nat.lt_floor_add_one (B / q)
    rw [← hn, div_lt_iff₀ h0] at this
    linarith
  have hn0 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hn2
      linarith
    · exact h
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hnS : (n : ℝ) ≤ S := (Nat.floor_le hBq).trans hS
  have hS1 : 1 ≤ S := by
    have : (1 : ℝ) ≤ S := le_trans (by exact_mod_cast hn0) hnS
    exact_mod_cast this
  have hq1 : 0 < 1 - q := by linarith
  let p : Fin n → ℝ := fun _ => q
  let w : Fin n → ℝ := fun _ => 1 / √(q * (1 - q))
  have hp : ∀ i, 0 < p i ∧ p i < 1 := fun _ => ⟨h0, by linarith⟩
  have hgain : gain p w = fun _ => 1 := by
    funext i
    change (1 / √(q * (1 - q))) ^ 2 * (q * (1 - q)) = 1
    rw [div_pow, Real.sq_sqrt (mul_pos h0 hq1).le, one_pow, one_div, inv_mul_cancel₀ (mul_pos h0 hq1).ne']
  have hlog : 0 ≤ -Real.logb 2 q + 2 := by
    linarith [Real.logb_nonpos one_lt_two h0.le (show q ≤ 1 by linarith)]
  have hones : (fun _ => 1 : Fin n → ℝ) ∈ lpFeasible p S := by
    refine ⟨fun _ => ⟨zero_le_one, le_rfl⟩, by simpa using hnS, ?_⟩
    have h2 : ∑ i, entropy (p i) * 1 = n * entropy q := by simp [p]
    rw [h2]
    have h3 := mul_le_mul_of_nonneg_left (entropy_le_of_small h0 h1) hn0'.le
    have h4 := mul_le_mul_of_nonneg_right hn1 hlog
    linarith
  have hLP : (n : ℝ) ≤ optLP p w S := by
    have h2 := (optLP_isGreatest p w S).2 ⟨_, hones, rfl⟩
    have h3 : lpValue p w (fun _ => 1) = n := by simp [lpValue, hgain]
    rwa [h3] at h2
  have hopt : opt p w S * q ≤ (1 - Real.exp (-(B / (1 - q)))) + S * q ^ 2 := by
    obtain ⟨⟨T, hT, hTv⟩, -⟩ := opt_isGreatest p w S
    rw [← hTv, explainedVariance_eq p w hT.2 hp, hgain]
    have e1 : treeValue (fun _ : Fin n => q) (fun _ => 1) T ≤ _ :=
      treeValue_equal_le h0.le (by linarith) T univ (DTree.Distinct.within hT.2)
    rw [card_univ, Fintype.card_fin] at e1
    have e3 := geom_sum_mul (1 - q) n
    have e4 := exp_le_pow (show q < 1 by linarith) hn1
    have e5 : (T.splits : ℝ) ≤ S := by exact_mod_cast hT.1
    have e6 := mul_le_mul_of_nonneg_right (e1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left e5 h0.le))) h0.le
    change treeValue (fun _ : Fin n => q) (fun _ => 1) T * q ≤ _
    linarith
  have hLP0 : 0 < optLP p w S := hn0'.trans_le hLP
  refine ((splitRatio_isGLB hS1).1 ⟨n, p, w, hn0, hp, hLP0, rfl⟩).trans ?_
  have hpos : 0 < B - q := by linarith
  have h5 := opt_nonneg p w S
  refine (div_le_div_of_nonneg_left h5 hn0' hLP).trans ?_
  rw [div_le_div_iff₀ hn0' hpos]
  have h6 := mul_le_mul_of_nonneg_left hn2 h5
  have h7 := mul_le_mul_of_nonneg_right hopt hn0'.le
  linarith

/-! ## The upper bound -/

theorem splitRatio_le {S : ℕ} (hS : LargeBudget S) :
    splitRatio S ≤ sharpConst + 18 * Real.logb 2 (budgetLog S) / budgetLog S := by
  have h64 := hS.sixty_four_le
  have hk2 := hS.two_le_log
  have hcube := hS.cube_le
  have hlt := hS.log_lt
  have hpow := two_rpow_budgetLog S
  set ℓ := budgetLog S with hℓ
  set k := Real.logb 2 ℓ with hk
  have hL : 0 < ℓ := by linarith
  set u : ℝ := k / ℓ with hu
  have hkL : k = u * ℓ := by rw [hu]; field_simp
  have hu1 : u ≤ 1 / 32 := by rw [hu, div_le_iff₀ hL]; linarith
  have hu0 : 2 / ℓ ≤ u := div_le_div_of_nonneg_right hk2 hL.le
  have hK : (0 : ℝ) < S + 1 := by positivity
  have hS0 : (0 : ℝ) < S := (pow_pos hL 3).trans_le hcube
  set s := √((S : ℝ) + 1) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hK
  have hss : s * s = S + 1 := Real.mul_self_sqrt hK.le
  have hsl : ℓ ≤ s := by
    refine Real.le_sqrt_of_sq_le ?_
    have : ℓ ^ 2 ≤ ℓ ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  set q : ℝ := 1 / (ℓ * s) with hq
  have hq0 : 0 < q := by positivity
  have hqu : q ≤ 1 / ℓ := by
    rw [hq]
    exact div_le_div_of_nonneg_left zero_le_one hL (le_mul_of_one_le_right hL.le (by linarith))
  have hL64 : 1 / ℓ ≤ 1 / 64 := div_le_div_of_nonneg_left zero_le_one (by norm_num) h64
  have hlog : -Real.logb 2 q = ℓ / 2 + k := by
    rw [hq, one_div, Real.logb_inv, neg_neg, Real.logb_mul hL.ne' hs0.ne', hs, Real.sqrt_eq_rpow,
      Real.logb_rpow_eq_mul_logb_of_pos hK]
    change k + 1 / 2 * ℓ = _
    ring
  set v : ℝ := 2 * (k + 2) / ℓ with hv
  have hv0 : 0 < v := by positivity
  have hv1 : v ≤ 4 * u := by
    rw [hv, hu, mul_div_assoc', div_le_div_iff_of_pos_right hL]
    linarith
  set B : ℝ := 2 / (1 + v) with hB
  have h1v : 0 < 1 + v := by linarith
  have hB1 : 2 - 2 * v ≤ B := by
    rw [hB, le_div_iff₀ h1v]
    linarith [sq_nonneg v]
  have hB2 : B ≤ 2 := by
    rw [hB, div_le_iff₀ h1v]
    linarith
  have hmain := ratio_equal_le (S := S) (q := q) (B := B) hq0 (by linarith) (by linarith) (by
    rw [div_le_iff₀ hq0]
    have h1 : (S : ℝ) * q = (s * s - 1) / (ℓ * s) := by rw [hq, hss]; ring
    rw [h1, le_div_iff₀ (by positivity)]
    have h2 : ℓ * ℓ * ℓ ≤ s * s - 1 := by
      rw [hss]
      linarith [show ℓ * ℓ * ℓ = ℓ ^ 3 by ring]
    have h3 : B * (ℓ * s) ≤ 2 * (ℓ * s) := mul_le_mul_of_nonneg_right hB2 (by positivity)
    have h4 : 4 * ℓ ≤ s := by
      refine Real.le_sqrt_of_sq_le ?_
      have h5 : ℓ ^ 2 * 64 ≤ ℓ ^ 2 * ℓ := mul_le_mul_of_nonneg_left h64 (sq_nonneg ℓ)
      have h6 : ℓ ^ 2 * ℓ = ℓ ^ 3 := by ring
      linarith [sq_nonneg ℓ, show (4 * ℓ) ^ 2 = 16 * ℓ ^ 2 by ring]
    have h5 := mul_le_mul_of_nonneg_right h4 hs0.le
    have h6 : (1 : ℝ) ≤ s * s / 2 := by rw [hss]; linarith [pow_le_pow_left₀ (by norm_num) h64 3]
    linarith) (by
    rw [hlog, hB, div_mul_eq_mul_div, div_le_iff₀ h1v, hv]
    refine le_of_eq ?_
    field_simp
    ring)
  refine hmain.trans ?_
  have hE : 1 - Real.exp (-(B / (1 - q))) ≤ 1 - Real.exp (-2) + 4 * q := by
    have hq1 : 0 < 1 - q := by linarith
    have h1 : B / (1 - q) ≤ 2 + 4 * q := by
      rw [div_le_iff₀ hq1]
      have h2 : q * q ≤ q * (1 / 2) := mul_le_mul_of_nonneg_left (by linarith) hq0.le
      linarith
    have h2 : Real.exp (-2) * Real.exp (-(4 * q)) ≤ Real.exp (-(B / (1 - q))) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h3 := mul_le_mul_of_nonneg_left (Real.one_sub_le_exp_neg (4 * q)) (Real.exp_pos (-2)).le
    have h4 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    have h5 := mul_le_mul_of_nonneg_right h4 (show 0 ≤ 4 * q by linarith)
    linarith
  have hSq : (S : ℝ) * q ^ 2 ≤ 1 / ℓ := by
    have h1 : (S : ℝ) * q ^ 2 = S / (S + 1) * (1 / ℓ * (1 / ℓ)) := by
      rw [hq, ← hss]
      field_simp
    rw [h1]
    have h2 : (S : ℝ) / (S + 1) ≤ 1 := (div_le_one hK).2 (by linarith)
    have h3 : 1 / ℓ * (1 / ℓ) ≤ 1 / ℓ := mul_le_of_le_one_right (by positivity) (by linarith)
    exact (mul_le_of_le_one_left (by positivity) h2).trans h3
  have hinv : 1 / ℓ ≤ u / 2 := by
    have : 2 / ℓ = 2 * (1 / ℓ) := by ring
    linarith
  set A : ℝ := (1 - Real.exp (-(B / (1 - q)))) + S * q ^ 2 with hA
  have hA1 : A ≤ 2 * sharpConst + 5 / 2 * u := by
    unfold sharpConst
    linarith
  have hu00 : 0 < u := lt_of_lt_of_le (by positivity) hu0
  have hden : 2 - 9 * u ≤ B - q := by linarith
  have hden0 : 0 < 2 - 9 * u := by linarith
  have hc := sharpConst_le_one
  have hR : 0 ≤ 2 * sharpConst + 5 / 2 * u := by
    have h4 : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    unfold sharpConst
    linarith
  have h18 : 18 * k / ℓ = 18 * u := by rw [hu, mul_div_assoc]
  rw [h18]
  refine (div_le_div_of_nonneg_right hA1 (by linarith)).trans ?_
  refine (div_le_div_of_nonneg_left hR hden0 hden).trans ?_
  rw [div_le_iff₀ hden0]
  have h5 := mul_le_mul_of_nonneg_right hc hu00.le
  have h6 : u * u ≤ 1 / 32 * u := mul_le_mul_of_nonneg_right hu1 hu00.le
  linarith

/-! ## The rate in terms of `S` -/

/-- **The worst ratio for a split budget.** There are absolute constants `C > 0` and `S₀ ≥ 2` with
`|c_S - (1 - e⁻²) / 2| ≤ C * log₂ log₂ S / log₂ S` for all `S ≥ S₀`. -/
theorem splitRatio_rate :
    ∃ S₀ : ℕ, 2 ≤ S₀ ∧ ∃ C : ℝ, 0 < C ∧ ∀ S : ℕ, S₀ ≤ S →
      |splitRatio S - sharpConst| ≤ C * Real.logb 2 (Real.logb 2 S) / Real.logb 2 S := by
  have hlog : Tendsto (fun S : ℕ => Real.logb 2 (S : ℝ)) atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  obtain ⟨S₀, h⟩ := eventually_atTop.1 (eventually_largeBudget.and (hlog.eventually (eventually_ge_atTop (2 : ℝ))))
  refine ⟨max S₀ 2, le_max_right _ _, 36, by norm_num, fun S hS => ?_⟩
  obtain ⟨hlarge, h2⟩ := h S ((le_max_left _ _).trans hS)
  have hS2 : (2 : ℝ) ≤ S := by exact_mod_cast (le_max_right S₀ 2).trans hS
  set m := Real.logb 2 (S : ℝ) with hm
  have hk2 := hlarge.two_le_log
  have hL : 0 < budgetLog S := by linarith [hlarge.four_le]
  have h3 : m ≤ budgetLog S := Real.logb_le_logb_of_le one_lt_two (by linarith) (by linarith)
  have h4 : budgetLog S ≤ 2 * m := by
    have h5 : budgetLog S ≤ Real.logb 2 ((S : ℝ) ^ 2) :=
      Real.logb_le_logb_of_le one_lt_two (by linarith) (by nlinarith)
    rwa [Real.logb_pow, Nat.cast_ofNat] at h5
  have h5 : Real.logb 2 (budgetLog S) ≤ 1 + Real.logb 2 m := by
    have h6 := Real.logb_le_logb_of_le one_lt_two hL h4
    rwa [Real.logb_mul two_ne_zero (by linarith), Real.logb_self_eq_one one_lt_two] at h6
  have h6 : Real.logb 2 (budgetLog S) ≤ 2 * Real.logb 2 m := by
    have h7 := Real.logb_le_logb_of_le one_lt_two two_pos h2
    rw [Real.logb_self_eq_one one_lt_two] at h7
    linarith
  have h7 : 18 * Real.logb 2 (budgetLog S) / budgetLog S ≤ 36 * Real.logb 2 m / m :=
    div_le_div₀ (by linarith) (by linarith) (by linarith) h3
  have h8 := splitRatio_le hlarge
  have h9 := splitRatio_ge hlarge
  have h10 : 16 * Real.logb 2 (budgetLog S) / budgetLog S ≤ 18 * Real.logb 2 (budgetLog S) / budgetLog S :=
    div_le_div_of_nonneg_right (by linarith) hL.le
  rw [abs_le]
  constructor <;> linarith

end AdaptiveTesting
