/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Maxima
public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Trees
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From information to sizes

This is the first part of Section 6 of the written proof. The success of an item is its less probable outcome, with the
probability `minor`. Observing it gives `rareBits` bits of information and the other outcome gives `likelyBits`. With
the capacity `D` the item gets the size `bitSize` and, for a small item in a block, the cost `bitCost` of a failure.
`splits_le` counts the splits of a tree of the restricted class, which is Lemma 13 of the written proof.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset Filter Topology

variable {n : ℕ}

/-! ## Information of the two outcomes -/

/-- Whether the outcome `1` is the less probable one. -/
def minorSide (p : Fin n → ℝ) (i : Fin n) : Bool := decide (p i ≤ 1 / 2)

/-- The probability of the less probable outcome. -/
def minor (p : Fin n → ℝ) (i : Fin n) : ℝ := succProb p (minorSide p) i

/-- The information of the less probable outcome. -/
def rareBits (p : Fin n → ℝ) (i : Fin n) : ℝ := -Real.logb 2 (minor p i)

/-- The information of the more probable outcome. -/
def likelyBits (p : Fin n → ℝ) (i : Fin n) : ℝ := -Real.logb 2 (1 - minor p i)

theorem minor_mem {p : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) (i : Fin n) : 0 < minor p i ∧ minor p i ≤ 1 / 2 := by
  unfold minor succProb minorSide
  by_cases h : p i ≤ 1 / 2
  · rw [decide_eq_true h, ite_eq_left rfl]
    exact ⟨(hp i).1, h⟩
  · rw [not_le] at h
    simp only [not_le.2 h, decide_false, Bool.false_eq_true, ite_false]
    constructor <;> linarith [(hp i).2]

/-- The entropy is the mean information. -/
theorem entropy_minor (p : Fin n → ℝ) (i : Fin n) :
    entropy (p i) = minor p i * rareBits p i + (1 - minor p i) * likelyBits p i := by
  unfold rareBits likelyBits minor succProb minorSide entropy
  by_cases h : p i ≤ 1 / 2
  · simp only [h, decide_true, ite_true]
    ring
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, sub_sub_cancel]
    ring

theorem rareBits_ge {p : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) (i : Fin n) : 1 ≤ rareBits p i := by
  obtain ⟨h0, h1⟩ := minor_mem hp i
  have h2 := Real.logb_le_logb_of_le one_lt_two h0 h1
  have h3 : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  unfold rareBits
  linarith

theorem likelyBits_mem {p : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) (i : Fin n) :
    0 < likelyBits p i ∧ likelyBits p i ≤ 1 := by
  obtain ⟨h0, h1⟩ := minor_mem hp i
  have h2 := Real.logb_le_logb_of_le one_lt_two (by norm_num) (show (1 / 2 : ℝ) ≤ 1 - minor p i by linarith)
  have h3 : Real.logb 2 (1 / 2 : ℝ) = -1 := by
    rw [one_div, Real.logb_inv, Real.logb_self_eq_one one_lt_two]
  have h4 := Real.logb_neg one_lt_two (show 0 < 1 - minor p i by linarith) (by linarith)
  unfold likelyBits
  constructor <;> linarith

theorem two_rpow_rareBits {p : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) (i : Fin n) :
    (2 : ℝ) ^ (-rareBits p i) = minor p i := by
  rw [rareBits, neg_neg, Real.rpow_logb two_pos (by norm_num) (minor_mem hp i).1]

theorem two_rpow_likelyBits {p : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) (i : Fin n) :
    (2 : ℝ) ^ (-likelyBits p i) = 1 - minor p i := by
  rw [likelyBits, neg_neg, Real.rpow_logb two_pos (by norm_num) (by linarith [(minor_mem hp i).2])]

/-- The bound (15) of the written proof: the product of the two amounts of information is at most the entropy, up to the
factor `log 2`. -/
theorem likelyBits_mul_rareBits_le {p : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) (i : Fin n) :
    Real.log 2 * (likelyBits p i * rareBits p i) ≤ entropy (p i) := by
  obtain ⟨h0, h1⟩ := minor_mem hp i
  rw [entropy_minor]
  unfold rareBits likelyBits
  generalize minor p i = q at h0 h1
  have h2 : 0 < 1 - q := by linarith
  have hl2 := Real.log_pos one_lt_two
  have hq : -Real.log q ≤ (1 - q) / q := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
    rw [Real.log_inv] at this
    rwa [sub_div, div_self h0.ne', one_div]
  have hl : -Real.log (1 - q) * (1 - q) ≤ q := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 h2)
    rw [Real.log_inv] at this
    have h3 := mul_le_mul_of_nonneg_right this h2.le
    rw [sub_mul, inv_mul_cancel₀ h2.ne'] at h3
    linarith
  have hlq : q ≤ -Real.log (1 - q) := by linarith [Real.log_le_sub_one_of_pos h2]
  have key : (-Real.log (1 - q) - q) * -Real.log q ≤ (1 - q) * -Real.log (1 - q) := by
    refine (mul_le_mul_of_nonneg_left hq (by linarith)).trans ?_
    rw [mul_div_assoc', div_le_iff₀ h0]
    nlinarith
  unfold Real.logb
  have e2 : Real.log 2 * (-(Real.log (1 - q) / Real.log 2) * -(Real.log q / Real.log 2)) =
      (-Real.log (1 - q) * -Real.log q) / Real.log 2 := by field_simp
  have e3 : q * -(Real.log q / Real.log 2) + (1 - q) * -(Real.log (1 - q) / Real.log 2) =
      (q * -Real.log q + (1 - q) * -Real.log (1 - q)) / Real.log 2 := by field_simp
  rw [e2, e3]
  exact div_le_div_of_nonneg_right (by linarith) hl2.le

/-! ## Sizes and costs -/

/-- The size of an item for the capacity `D` in bits. -/
def bitSize (p : Fin n → ℝ) (D : ℝ) (i : Fin n) : ℝ := min 1 (rareBits p i / D)

/-- The cost of a failure in a block. Only items of size at most `1 / 3` pay it. -/
def bitCost (p : Fin n → ℝ) (D : ℝ) (i : Fin n) : ℝ := if bitSize p D i ≤ 1 / 3 then likelyBits p i / D else 0

/-- The items whose failures cost nothing in a block although they give information. -/
def Medium (p : Fin n → ℝ) (D : ℝ) (i : Fin n) : Prop := 1 / 3 < bitSize p D i ∧ bitSize p D i ≤ 1 / 2

open scoped Classical in
/-- The information of the medium items of `J`. -/
def mediumBits (p : Fin n → ℝ) (D : ℝ) (J : Finset (Fin n)) : ℝ :=
  ∑ i ∈ J, if Medium p D i then likelyBits p i else 0

theorem bitSize_pos {p : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) {D : ℝ} (hD : 0 < D) (i : Fin n) :
    0 < bitSize p D i :=
  lt_min one_pos (div_pos (one_pos.trans_le (rareBits_ge hp i)) hD)

theorem bitCost_nonneg {p : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) {D : ℝ} (hD : 0 < D) (i : Fin n) :
    0 ≤ bitCost p D i := by
  unfold bitCost
  split_ifs
  · exact (div_pos (likelyBits_mem hp i).1 hD).le
  · exact le_rfl

theorem bitCost_le {p : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) {D : ℝ} (hD : 0 < D) (i : Fin n) :
    bitCost p D i ≤ likelyBits p i / D := by
  unfold bitCost
  split_ifs
  · exact le_rfl
  · exact (div_pos (likelyBits_mem hp i).1 hD).le

/-- For positive `D`, a size below one is the information of the less probable outcome divided by `D`. -/
theorem mul_bitSize {p : Fin n → ℝ} {D : ℝ} (hD : 0 < D) {i : Fin n} (h : bitSize p D i < 1) :
    D * bitSize p D i = rareBits p i := by
  unfold bitSize at h ⊢
  rcases min_lt_iff.1 h with h | h
  · exact absurd h (lt_irrefl _)
  · rw [min_eq_right h.le]
    field_simp

/-! ## The number of splits -/

theorem mediumBits_nonneg {p : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) (D : ℝ) (J : Finset (Fin n)) :
    0 ≤ mediumBits p D J :=
  sum_nonneg fun i _ => by
    split_ifs
    · exact (likelyBits_mem hp i).1.le
    · exact le_rfl

theorem mediumBits_mono {p : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) (D : ℝ) {J J' : Finset (Fin n)} (h : J ⊆ J') :
    mediumBits p D J ≤ mediumBits p D J' :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => by
    split_ifs
    · exact (likelyBits_mem hp i).1.le
    · exact le_rfl

theorem splits_mkNode (o : Fin n → Bool) (i : Fin n) (s f : DTree n) :
    (mkNode o i s f).splits = s.splits + f.splits + 1 := by
  unfold mkNode
  split_ifs
  · rfl
  · simp only [DTree.splits]
    omega

/-- The number of leaves of a block is at most `2` to the power of the available information. The two outcomes of a
test share this bound in the proportion of their probabilities. -/
theorem block_splits {p : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) {D : ℝ} (hD : 0 < D) {o : Fin n → Bool}
    {J : Finset (Fin n)} {r : ℝ} {T : DTree n} (h : Block o (bitSize p D) (bitCost p D) J r T) :
    0 ≤ r → (T.splits : ℝ) + 1 ≤ 2 ^ (D * r + mediumBits p D J) := by
  induction h with
  | stop J r =>
    intro hr
    simp only [DTree.splits, Nat.cast_zero, zero_add]
    exact Real.one_le_rpow one_le_two (add_nonneg (mul_nonneg hD.le hr) (mediumBits_nonneg hp D J))
  | @test J r i s f hi h2 hr hs hf ihs ihf =>
    intro _
    obtain ⟨hβ0, hβ1⟩ := likelyBits_mem hp i
    have hsize := mul_bitSize (p := p) hD (show bitSize p D i < 1 by linarith)
    have hz : bitCost p D i ≤ bitSize p D i := by
      refine (bitCost_le hp hD i).trans ?_
      rw [div_le_iff₀ hD]
      linarith [rareBits_ge hp i]
    have h3 := ihs (by linarith)
    have h4 := ihf (by linarith)
    have hm := mediumBits_mono hp D (erase_subset i J)
    have h5 : (2 : ℝ) ^ (D * (r - bitSize p D i) + mediumBits p D (J.erase i)) ≤
        minor p i * 2 ^ (D * r + mediumBits p D J) := by
      rw [← two_rpow_rareBits hp i, ← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by rw [mul_sub, hsize]; linarith)
    have h6 : (2 : ℝ) ^ (D * (r - bitCost p D i) + mediumBits p D (J.erase i)) ≤
        (1 - minor p i) * 2 ^ (D * r + mediumBits p D J) := by
      rw [← two_rpow_likelyBits hp i, ← Real.rpow_add two_pos]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      rw [mul_sub]
      by_cases h13 : bitSize p D i ≤ 1 / 3
      · have : D * bitCost p D i = likelyBits p i := by
          rw [bitCost, ite_eq_left h13]
          field_simp
        linarith
      · have h7 : mediumBits p D J = likelyBits p i + mediumBits p D (J.erase i) := by
          unfold mediumBits
          rw [← add_sum_erase J _ hi, ite_eq_left (show Medium p D i from ⟨not_le.1 h13, h2⟩)]
        have : bitCost p D i = 0 := by rw [bitCost, ite_eq_right h13]
        rw [this, h7]
        linarith
    rw [splits_mkNode]
    push_cast
    linarith

/-- **Lemma 13 of the written proof.** The whole tree has at most `#C + 2 ^ (D + M)` splits, where `C` is the set
of the items that the chain may test and `M` is the information of the medium items and of the failures on the
chain. -/
theorem chain_splits {p : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) {D : ℝ} (hD : 0 < D) {o : Fin n → Bool}
    {J C : Finset (Fin n)} {T : DTree n} (h : Chain o (bitSize p D) (bitCost p D) J C T) :
    (T.splits : ℝ) ≤ #C + 2 ^ (D + (mediumBits p D J + ∑ i ∈ C, likelyBits p i)) := by
  induction h with
  | @exit J C T h =>
    have h1 := block_splits hp hD h zero_le_one
    have h2 : (2 : ℝ) ^ (D * 1 + mediumBits p D J) ≤
        2 ^ (D + (mediumBits p D J + ∑ i ∈ C, likelyBits p i)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (by
        linarith [sum_nonneg fun i (_ : i ∈ C) => (likelyBits_mem hp i).1.le])
    linarith [(Nat.cast_nonneg #C : (0 : ℝ) ≤ #C)]
  | @test J C i s f hi hC hs hf ihf =>
    have hm := mediumBits_mono hp D (erase_subset i J)
    have hsum := add_sum_erase C (likelyBits p) hC
    have hcard : (#C : ℝ) = #(C.erase i) + 1 := by exact_mod_cast (card_erase_add_one hC).symm
    set P : ℝ := 2 ^ (D + (mediumBits p D J + ∑ i ∈ C, likelyBits p i)) with hP
    have hP0 : 0 < P := Real.rpow_pos_of_pos two_pos _
    have h1 : (2 : ℝ) ^ (D + (mediumBits p D (J.erase i) + ∑ i ∈ C.erase i, likelyBits p i)) ≤
        (1 - minor p i) * P := by
      rw [← two_rpow_likelyBits hp i, hP, ← Real.rpow_add two_pos]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h2 : (s.splits : ℝ) ≤ minor p i * P := by
      rcases lt_or_ge (bitSize p D i) 1 with h1 | h1
      · have h3 := block_splits hp hD hs (by linarith)
        have h4 : (2 : ℝ) ^ (D * (1 - bitSize p D i) + mediumBits p D (J.erase i)) ≤ minor p i * P := by
          rw [← two_rpow_rareBits hp i, hP, ← Real.rpow_add two_pos]
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          rw [mul_sub, mul_bitSize hD h1]
          linarith [sum_nonneg fun i (_ : i ∈ C) => (likelyBits_mem hp i).1.le]
        linarith
      · cases hs with
        | stop =>
          simp only [DTree.splits, Nat.cast_zero]
          exact (mul_pos (minor_mem hp i).1 hP0).le
        | @test _ _ j _ _ _ _ hr _ _ => linarith [bitSize_pos hp hD j]
    rw [splits_mkNode]
    push_cast
    linarith

/-! ## Large budgets -/

/-- The size conditions on `S` that the proof uses, with `L = log₂ (S + 1)`. -/
structure LargeBudget (S : ℕ) : Prop where
  four_le : 4 ≤ budgetLog S
  log_lt : 32 * Real.logb 2 (budgetLog S) < budgetLog S
  cube_le : budgetLog S ^ 3 ≤ S

theorem tendsto_budgetLog : Tendsto budgetLog atTop atTop :=
  (Real.tendsto_logb_atTop one_lt_two).comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

theorem eventually_logb_le {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ x : ℝ in atTop, Real.logb 2 x ≤ δ * x := by
  have hl2 := Real.log_pos one_lt_two
  have h := Real.isLittleO_log_id_atTop.bound (mul_pos hδ hl2)
  filter_upwards [h, eventually_ge_atTop 1] with x h1 h2
  rw [Real.norm_of_nonneg (Real.log_nonneg h2), id_eq, Real.norm_of_nonneg (by linarith)] at h1
  rw [Real.logb, div_le_iff₀ hl2]
  linarith

theorem eventually_largeBudget : ∀ᶠ S : ℕ in atTop, LargeBudget S := by
  have hl2 := Real.log_pos one_lt_two
  have h1 := tendsto_budgetLog.eventually (eventually_ge_atTop (4 : ℝ))
  have h2 := tendsto_budgetLog.eventually (eventually_logb_le (show (0 : ℝ) < 1 / 33 by norm_num))
  have h3 := (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop).eventually
    ((Real.isLittleO_pow_log_id_atTop (n := 3)).bound (show 0 < 1 / 2 * Real.log 2 ^ 3 by positivity))
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with S h1 h2 h3 hS
  have hS1 : (1 : ℝ) ≤ S := by exact_mod_cast hS
  refine ⟨h1, by linarith, ?_⟩
  have h4 : 0 ≤ Real.log ((S : ℝ) + 1) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (pow_nonneg h4 3), id_eq, Real.norm_of_nonneg (by linarith)] at h3
  rw [budgetLog, Real.logb, div_pow, div_le_iff₀ (by positivity)]
  have h5 := mul_le_mul_of_nonneg_right (show ((S : ℝ) + 1) ≤ 2 * S by linarith) (pow_pos hl2 3).le
  linarith

theorem LargeBudget.two_le_log {S : ℕ} (h : LargeBudget S) : 2 ≤ Real.logb 2 (budgetLog S) := by
  have h1 := Real.logb_le_logb_of_le one_lt_two (by norm_num) h.four_le
  rwa [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, Real.logb_rpow two_pos (by norm_num)] at h1

theorem two_rpow_budgetLog (S : ℕ) : (2 : ℝ) ^ budgetLog S = S + 1 :=
  Real.rpow_logb two_pos (by norm_num) (by positivity)

/-- With few enabled items and little uncounted information a tree of the restricted class has at most `S` splits. -/
theorem splits_le {S : ℕ} (hS : LargeBudget S) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i ∧ p i < 1) {o : Fin n → Bool}
    {J C : Finset (Fin n)} {T : DTree n}
    (h : Chain o (bitSize p (budgetLog S - 32 * Real.logb 2 (budgetLog S)))
      (bitCost p (budgetLog S - 32 * Real.logb 2 (budgetLog S))) J C T)
    (hC : (#C : ℝ) ≤ S - (S + 1) / budgetLog S)
    (hM : mediumBits p (budgetLog S - 32 * Real.logb 2 (budgetLog S)) J + ∑ i ∈ C, likelyBits p i ≤
      16 * Real.logb 2 (budgetLog S)) : T.splits ≤ S := by
  have h1 := chain_splits hp (sub_pos.2 hS.log_lt) h
  have hL : 0 < budgetLog S := by linarith [hS.four_le]
  have h2 : (2 : ℝ) ^ (budgetLog S - 32 * Real.logb 2 (budgetLog S) +
      (mediumBits p (budgetLog S - 32 * Real.logb 2 (budgetLog S)) J + ∑ i ∈ C, likelyBits p i)) ≤
      (S + 1) / budgetLog S := by
    have h3 : (2 : ℝ) ^ (budgetLog S - Real.logb 2 (budgetLog S)) = (S + 1) / budgetLog S := by
      rw [Real.rpow_sub two_pos, two_rpow_budgetLog, Real.rpow_logb two_pos (by norm_num) hL]
    rw [← h3]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [hS.two_le_log])
  have h3 : (T.splits : ℝ) ≤ S := by linarith
  exact_mod_cast h3

end AdaptiveTesting
