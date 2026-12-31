/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Game
public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Mix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Items with unequal loads

This file replaces Lemma 3 of the written proof. Small items are tested in a random order, each with a suitable
probability, while the mean consumption stays under control. Only the mean of the consumption matters, so the
state of the procedure is replaced by `Game.floorValue`: the infimum of the expected block value over finitely
supported laws of nonnegative consumption satisfying the specified mean bound (a minimizing law need not exist).
One test is `Game.floor_step`. The average over the random priorities of the written
proof becomes a differential inequality in `Game.floor_avg`.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset

namespace Game

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Game ι)

/-- The mean values of the available set `X` over all laws on `[0,∞)` with finite support and mean at most `m` for
the part of the capacity `r` that has been consumed. -/
def lawValues (X : Finset ι) (r m : ℝ) : Set ℝ :=
  {v | ∃ (K : Type) (_ : Fintype K) (q c : K → ℝ), (∀ k, 0 ≤ q k) ∧ ∑ k, q k = 1 ∧ (∀ k, 0 ≤ c k) ∧
    ∑ k, q k * c k ≤ m ∧ v = ∑ k, q k * g.B X (r - c k)}

/-- The infimum of the expected block value `g.B X (r - C)` over finitely supported laws of nonnegative consumption `C`
satisfying the mean bound `E[C] ≤ m` (defined as `sInf (g.lawValues X r m)`; a minimizing law need not exist, and the
set is empty when `m < 0`). -/
def floorValue (X : Finset ι) (r m : ℝ) : ℝ := sInf (g.lawValues X r m)

theorem lawValues_nonneg {X : Finset ι} {r m v : ℝ} (h : v ∈ g.lawValues X r m) : 0 ≤ v := by
  obtain ⟨K, _, q, c, hq, -, -, -, rfl⟩ := h
  exact sum_nonneg fun k _ => mul_nonneg (hq k) (g.B_nonneg _ _)

theorem mem_lawValues_zero (X : Finset ι) (r : ℝ) {m : ℝ} (hm : 0 ≤ m) : g.B X r ∈ g.lawValues X r m :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => 0, fun _ => zero_le_one, by simp, fun _ => le_rfl, by simpa using hm,
    by simp⟩

theorem floorValue_le {X : Finset ι} {r m v : ℝ} (h : v ∈ g.lawValues X r m) : g.floorValue X r m ≤ v :=
  csInf_le ⟨0, fun _ h => g.lawValues_nonneg h⟩ h

theorem le_floorValue {X : Finset ι} {r m x : ℝ} (hm : 0 ≤ m) (h : ∀ v ∈ g.lawValues X r m, x ≤ v) :
    x ≤ g.floorValue X r m :=
  le_csInf ⟨_, g.mem_lawValues_zero X r hm⟩ h

theorem floorValue_nonneg (X : Finset ι) (r : ℝ) {m : ℝ} (hm : 0 ≤ m) : 0 ≤ g.floorValue X r m :=
  g.le_floorValue hm fun _ h => g.lawValues_nonneg h

theorem floorValue_anti (X : Finset ι) (r : ℝ) {m m' : ℝ} (hm : 0 ≤ m) (h : m ≤ m') :
    g.floorValue X r m' ≤ g.floorValue X r m :=
  g.le_floorValue hm fun _ ⟨K, i, q, c, h1, h2, h3, h4, h5⟩ =>
    g.floorValue_le ⟨K, i, q, c, h1, h2, h3, h4.trans h, h5⟩

theorem floorValue_mono {X Y : Finset ι} (r : ℝ) {m : ℝ} (hm : 0 ≤ m) (h : X ⊆ Y) :
    g.floorValue X r m ≤ g.floorValue Y r m := by
  refine g.le_floorValue hm ?_
  rintro _ ⟨K, i, q, c, h1, h2, h3, h4, rfl⟩
  exact (g.floorValue_le ⟨K, i, q, c, h1, h2, h3, h4, rfl⟩).trans
    (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (g.B_mono _ h) (h1 k))

/-- One test. Item `i` is tested with probability `w`, and only if at most `κ` has been consumed. By Markov's
inequality this is possible for all `w ≤ 1 - m / κ`. The mean consumption grows by at most `w * d i`. -/
theorem floor_step {X : Finset ι} {i : ι} {r m κ w : ℝ} (hi : i ∈ X) (h2 : g.a i ≤ 1 / 2) (hκ : 0 < κ)
    (hr : κ + g.a i ≤ r) (hm : 0 ≤ m) (hw0 : 0 ≤ w) (hw : w ≤ max 0 (1 - m / κ)) :
    w * g.G i + g.floorValue (X.erase i) r (m + w * g.d i) ≤ g.floorValue X r m := by
  classical
  refine g.le_floorValue hm ?_
  rintro _ ⟨K, inst, q, c, hq, hq1, hc, hcm, rfl⟩
  rcases hw0.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, zero_mul, zero_add, add_zero]
    exact (g.floorValue_le ⟨K, inst, q, c, hq, hq1, hc, hcm, rfl⟩).trans
      (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (g.B_mono _ (erase_subset i X)) (hq k))
  have hw' : w ≤ 1 - m / κ := by
    rcases le_max_iff.1 hw with h | h
    · linarith
    · exact h
  -- the probability that the test is allowed
  set P := ∑ k, if c k ≤ κ then q k else 0 with hP
  have hP1 : 1 - m / κ ≤ P := by
    have h1 : (∑ k, q k) - P ≤ (∑ k, q k * c k) / κ := by
      rw [hP, ← sum_sub_distrib, sum_div]
      refine sum_le_sum fun k _ => ?_
      split_ifs with h
      · rw [sub_self]; exact div_nonneg (mul_nonneg (hq k) (hc k)) hκ.le
      · rw [sub_zero, le_div_iff₀ hκ]
        exact mul_le_mul_of_nonneg_left (not_le.1 h).le (hq k)
    have h3 := div_le_div_of_nonneg_right hcm hκ.le
    linarith
  have hPw : w ≤ P := hw'.trans hP1
  have hPpos : 0 < P := hpos.trans_le hPw
  let θ : K → ℝ := fun k => if c k ≤ κ then w / P else 0
  have hθ0 : ∀ k, 0 ≤ θ k := fun k => by
    dsimp only [θ]
    split_ifs
    · positivity
    · exact le_rfl
  have hθ1 : ∀ k, θ k ≤ 1 := fun k => by
    dsimp only [θ]
    split_ifs
    · exact (div_le_one hPpos).2 hPw
    · exact zero_le_one
  have hθw : ∑ k, q k * θ k = w := by
    have : ∀ k, q k * θ k = w / P * if c k ≤ κ then q k else 0 := fun k => by
      dsimp only [θ]
      split_ifs <;> ring
    rw [sum_congr rfl fun k _ => this k, ← mul_sum, ← hP, div_mul_cancel₀ _ hPpos.ne']
  -- the law after the test
  have hnew := g.floorValue_le (X := X.erase i) (r := r) (m := m + w * g.d i)
    ⟨K × Option (Fin 3), inferInstance,
      fun x => q x.1 * (match x.2 with | none => 1 - θ x.1 | some j => θ x.1 * g.π i j),
      fun x => c x.1 + (match x.2 with | none => 0 | some j => g.cost i j), ?_, ?_, ?_, ?_, rfl⟩
  · refine le_trans (add_le_add_right hnew _) ?_
    rw [← hθw, sum_mul, Fintype.sum_prod_type, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    rw [Fintype.sum_option]
    simp only [add_zero]
    have hstay : g.B (X.erase i) (r - c k) ≤ g.B X (r - c k) := g.B_mono _ (erase_subset i X)
    have htest : θ k * (g.G i + ∑ j, g.π i j * g.B (X.erase i) (r - c k - g.cost i j)) ≤
        θ k * g.B X (r - c k) := by
      by_cases hk : c k ≤ κ
      · exact mul_le_mul_of_nonneg_left (g.step hi h2 (by linarith)) (hθ0 k)
      · simp [θ, hk]
    have h3 := mul_le_mul_of_nonneg_left hstay (sub_nonneg.2 (hθ1 k))
    have h4 := mul_le_mul_of_nonneg_left (add_le_add htest h3) (hq k)
    refine le_trans (le_of_eq ?_) (h4.trans (le_of_eq (by ring)))
    have hS : ∑ j, q k * (θ k * g.π i j) * g.B (X.erase i) (r - (c k + g.cost i j)) =
        q k * θ k * ∑ j, g.π i j * g.B (X.erase i) (r - c k - g.cost i j) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [sub_sub]; ring
    rw [hS]
    ring
  · rintro ⟨k, _ | j⟩
    · exact mul_nonneg (hq k) (sub_nonneg.2 (hθ1 k))
    · exact mul_nonneg (hq k) (mul_nonneg (hθ0 k) (g.π_nonneg i j))
  · rw [Fintype.sum_prod_type]
    refine (sum_congr rfl fun k _ => ?_).trans hq1
    have hS : ∑ j, q k * (θ k * g.π i j) = q k * θ k := by
      rw [← mul_sum, ← mul_sum, g.π_sum, mul_one]
    rw [Fintype.sum_option, hS]
    ring
  · rintro ⟨k, _ | j⟩
    · simpa using hc k
    · exact add_nonneg (hc k) (g.cost_nonneg i j h2)
  · rw [Fintype.sum_prod_type]
    have h3 : ∀ k, ∑ y : Option (Fin 3), q k * (match y with | none => 1 - θ k | some j => θ k * g.π i j) *
        (c k + (match y with | none => 0 | some j => g.cost i j)) =
        q k * c k + q k * θ k * ∑ j, g.π i j * g.cost i j := fun k => by
      rw [Fintype.sum_option]
      have h4 : ∀ j, q k * (θ k * g.π i j) * (c k + g.cost i j) =
          q k * θ k * c k * g.π i j + q k * θ k * (g.π i j * g.cost i j) := fun j => by ring
      simp only [h4, sum_add_distrib, ← mul_sum, g.π_sum]
      ring
    rw [sum_congr rfl fun k _ => h3 k, sum_add_distrib, ← sum_mul, hθw]
    exact add_le_add hcm (mul_le_mul_of_nonneg_left (g.cost_mean i h2) hw0)

/-! ## The average over the priorities -/

/-- The probability that an item of load `d` still waits at time `t`, for the priority density
`e^(-d t / R) / κ(d / R)`. -/
def waiting (R d t : ℝ) : ℝ := 1 - (1 - Real.exp (-(d * t / R))) / (1 - Real.exp (-(d / R)))

theorem one_sub_exp_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-x) :=
  sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith))

theorem waiting_mem {R d t : ℝ} (hR : 0 < R) (hd : 0 < d) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    0 ≤ waiting R d t ∧ waiting R d t ≤ 1 := by
  have h2 := one_sub_exp_pos (div_pos hd hR)
  have h3 : Real.exp (-(d * t / R)) ≤ 1 := Real.exp_le_one_iff.2 (by have := div_nonneg (mul_nonneg hd.le h0) hR.le; linarith)
  have h4 : Real.exp (-(d / R)) ≤ Real.exp (-(d * t / R)) := by
    refine Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right ?_ hR.le))
    exact mul_le_of_le_one_right hd.le h1
  unfold waiting
  constructor
  · rw [sub_nonneg, div_le_one h2]; linarith
  · linarith [div_nonneg (sub_nonneg.2 h3) h2.le]

theorem hasDerivAt_waiting {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (t : ℝ) :
    HasDerivAt (waiting R d) (-(Real.exp (-(d * t / R)) / kap (d / R))) t := by
  have h1 : HasDerivAt (fun t : ℝ => -(d * t / R)) (-(d / R)) t := by
    have := (((hasDerivAt_id' t).const_mul d).div_const R).fun_neg
    simpa using this
  have h2 := ((h1.exp.const_sub 1).div_const (1 - Real.exp (-(d / R)))).const_sub 1
  refine h2.congr_deriv ?_
  have h3 := one_sub_exp_pos (div_pos hd hR)
  have h4 := mul_kap (d / R)
  have h5 : kap (d / R) = (1 - Real.exp (-(d / R))) / (d / R) := by
    rw [eq_div_iff (div_pos hd hR).ne', mul_comm]; exact h4
  rw [h5]
  field_simp

/-- The mean of the discount `e^(-d / R)` of an item that no longer waits. -/
theorem waiting_mean {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (t : ℝ) :
    waiting R d t * 1 + (1 - waiting R d t) * Real.exp (-(d / R)) = Real.exp (-(d * t / R)) := by
  have h3 := (one_sub_exp_pos (div_pos hd hR)).ne'
  unfold waiting
  field_simp
  ring

variable {g}

/-- The bound for one item at the time `t`, before integration. -/
def share (R U s κ t : ℝ) : ℝ := max 0 (((R - U) * Real.exp (-(s * t / R)) - (R - κ)) / κ)

theorem continuous_share (R U s κ : ℝ) : Continuous (share R U s κ) := by
  unfold share
  fun_prop

/-- **Unequal loads.** The small items of `I` have the total load at most `s`. The consumption has mean at most `U` at
the start, and item `i` is tested only if at most `κ i` has been consumed. Then every item `i` of `I`
contributes its gain times the integral of `share`. The other items of `X` remain, with the mean consumption at
most `R - (R - U) e^(-s / R)`. -/
theorem floor_avg {I X : Finset ι} (hd : Disjoint I X) {R U r s : ℝ} (hR : 0 < R) (hU0 : 0 ≤ U) (hU : U ≤ R)
    {κ : ι → ℝ} (hI : ∀ i ∈ I, g.a i ≤ 1 / 2 ∧ 0 < κ i ∧ κ i ≤ R ∧ κ i + g.a i ≤ r)
    (hs : ∑ i ∈ I, g.d i ≤ s) :
    ∑ i ∈ I, g.G i * (∫ t in (0 : ℝ)..1, share R U s (κ i) t) +
      g.floorValue X r (R - (R - U) * Real.exp (-(s / R))) ≤ g.floorValue (I ∪ X) r U := by
  classical
  set D := ∑ i ∈ I, g.d i with hD
  let m : ℝ → ℝ := fun b => R - (R - U) * Real.exp (-(b / R))
  have hRU : 0 ≤ R - U := sub_nonneg.2 hU
  have hm0 : ∀ b, 0 ≤ b → 0 ≤ m b := fun b hb => by
    have h1 : Real.exp (-(b / R)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [div_nonneg hb hR.le])
    have h2 := mul_le_mul_of_nonneg_left h1 hRU
    simp only [m]; linarith
  let load : Finset ι → ℝ := fun J => ∑ i ∈ J, g.d i
  have hload : ∀ {J}, J ⊆ I → load J ≤ D := fun {J} hJ =>
    sum_le_sum_of_subset_of_nonneg hJ fun i _ _ => (g.d_pos i).le
  let V : Finset ι → ℝ := fun J => g.floorValue (J ∪ X) r (m (D - load J))
  let φ : ι → ℝ → ℝ := fun i y => max 0 (((R - U) * y - (R - κ i)) / κ i)
  -- one test
  have hstep : ∀ {J i}, J ⊆ I → i ∈ J →
      kap (g.d i / R) * φ i (Real.exp (-((D - load J) / R))) * g.G i + V (J.erase i) ≤ V J := by
    intro J i hJ hi
    obtain ⟨h2, hκ, hκR, hκr⟩ := hI i (hJ hi)
    have hdi := g.d_pos i
    have hk0 := kap_nonneg (div_pos hdi hR).le
    have hk1 := kap_le_one (div_pos hdi hR).le
    have hb : 0 ≤ D - load J := sub_nonneg.2 (hload hJ)
    set y := Real.exp (-((D - load J) / R)) with hy
    have hy0 : 0 < y := Real.exp_pos _
    have hy1 : y ≤ 1 := Real.exp_le_one_iff.2 (by linarith [div_nonneg hb hR.le])
    have hφ0 : 0 ≤ φ i y := le_max_left _ _
    have hφ1 : φ i y ≤ (R - U) / R * y := by
      refine max_le (mul_nonneg (div_nonneg hRU hR.le) hy0.le) ?_
      rw [div_le_iff₀ hκ, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hR]
      have h3 : 0 ≤ (R - κ i) * (R - (R - U) * y) := mul_nonneg (by linarith) (by
        have := mul_le_mul_of_nonneg_left hy1 hRU; linarith)
      linarith
    have h1 := g.floor_step (X := J ∪ X) (i := i) (r := r) (m := m (D - load J)) (κ := κ i)
      (w := kap (g.d i / R) * φ i y) (mem_union_left X hi) h2 hκ hκr (hm0 _ hb) (mul_nonneg hk0 hφ0) (by
        refine (mul_le_of_le_one_left hφ0 hk1).trans (le_of_eq ?_)
        simp only [φ, m]
        congr 1
        field_simp
        ring)
    refine le_trans (add_le_add_right ?_ _) h1
    have hiX : i ∉ X := fun h => (Finset.disjoint_left.1 hd) (hJ hi) h
    have e1 : (J ∪ X).erase i = J.erase i ∪ X := by
      rw [erase_union_distrib, erase_eq_of_notMem hiX]
    rw [e1]
    refine g.floorValue_anti _ r (add_nonneg (hm0 _ hb) (mul_nonneg (mul_nonneg hk0 hφ0) hdi.le)) ?_
    have e2 : load (J.erase i) = load J - g.d i := by
      simp only [load]
      rw [← add_sum_erase J g.d hi]; ring
    have e3 : Real.exp (-((D - load (J.erase i)) / R)) = y * Real.exp (-(g.d i / R)) := by
      rw [e2, hy, ← Real.exp_add]; congr 1; ring
    have h4 := mul_kap (g.d i / R)
    have h5 : g.d i * kap (g.d i / R) = R * (1 - Real.exp (-(g.d i / R))) := by
      rw [← h4]; field_simp
    simp only [m]
    rw [e3, ← hy]
    have h6 := mul_le_mul_of_nonneg_left hφ1 (mul_nonneg hdi.le hk0)
    have h7 : g.d i * kap (g.d i / R) * ((R - U) / R * y) =
        (R - U) * y * (1 - Real.exp (-(g.d i / R))) := by rw [h5]; field_simp
    rw [h7] at h6
    linarith
  -- the weights of the priorities
  let w : ℝ → ι → Bool → ℝ := fun t i k => if k = true then waiting R (g.d i) t else 1 - waiting R (g.d i) t
  let w' : ℝ → ι → Bool → ℝ := fun t i k =>
    if k = true then -(Real.exp (-(g.d i * t / R)) / kap (g.d i / R))
    else Real.exp (-(g.d i * t / R)) / kap (g.d i / R)
  let S : (ι → Bool) → Finset ι := fun σ => I.filter fun i => σ i = true
  have hS : ∀ σ, S σ ⊆ I := fun σ => filter_subset _ _
  have hw1 : ∀ t i, ∑ k, w t i k = 1 := fun t i => by simp [w]
  have hw0 : ∀ t, 0 ≤ t → t ≤ 1 → ∀ i k, 0 ≤ w t i k := fun t h0 h1 i k => by
    have := waiting_mem hR (g.d_pos i) h0 h1
    cases k <;> simp [w] <;> linarith
  have hwd : ∀ t i k, HasDerivAt (fun x => w x i k) (w' t i k) t := fun t i k => by
    have := hasDerivAt_waiting hR (g.d_pos i) t
    cases k
    · simpa [w, w'] using this.const_sub 1
    · simpa [w, w'] using this
  let Φ : ℝ → ℝ := fun t => mix (w t) (fun σ => V (S σ)) +
    ∑ i ∈ I, g.G i * ∫ x in (0 : ℝ)..t, share R U s (κ i) x
  let Φ' : ℝ → ℝ := fun t => (∑ i, mix (w t) fun σ => ∑ k, w' t i k * V (S (Function.update σ i k))) +
    ∑ i ∈ I, g.G i * share R U s (κ i) t
  have hΦ : ∀ t, HasDerivAt Φ (Φ' t) t := fun t => by
    refine (hasDerivAt_mix (hwd t) (hw1 t) _).add (HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_)
    exact intervalIntegral.integral_hasDerivAt_right
      ((continuous_share _ _ _ _).intervalIntegrable _ _)
      (continuous_share _ _ _ _).stronglyMeasurable.stronglyMeasurableAtFilter
      (continuous_share _ _ _ _).continuousAt
  have hΦ' : ∀ t, 0 ≤ t → t ≤ 1 → Φ' t ≤ 0 := by
    intro t ht0 ht1
    have hzero : ∀ i, i ∉ I → mix (w t) (fun σ => ∑ k, w' t i k * V (S (Function.update σ i k))) = 0 := by
      intro i hi
      have : (fun σ : ι → Bool => ∑ k, w' t i k * V (S (Function.update σ i k))) = fun _ => 0 := by
        funext σ
        have h1 : ∀ k, S (Function.update σ i k) = S σ := fun k => by
          refine filter_congr fun j hj => ?_
          rw [Function.update_of_ne (by rintro rfl; exact hi hj)]
        simp [h1, w']
      rw [this]
      exact mix_const (hw1 t) 0
    have hone : ∀ i ∈ I, mix (w t) (fun σ => ∑ k, w' t i k * V (S (Function.update σ i k))) ≤
        -(g.G i * share R U s (κ i) t) := by
      intro i hi
      obtain ⟨-, hκ, hκR, -⟩ := hI i hi
      have hdi := g.d_pos i
      have hk0 : 0 < kap (g.d i / R) := by
        have h1 := mul_kap (g.d i / R)
        have h2 := one_sub_exp_pos (div_pos hdi hR)
        rw [← h1] at h2
        exact (mul_pos_iff_of_pos_left (div_pos hdi hR)).1 h2
      set e := Real.exp (-(g.d i * t / R)) with he
      have he0 : 0 < e := Real.exp_pos _
      let y : (ι → Bool) → ℝ := fun σ => ∏ j, if j ∈ I.erase i ∧ σ j = false then Real.exp (-(g.d j / R)) else 1
      have hy : ∀ σ, Real.exp (-((D - load (S (Function.update σ i true))) / R)) = y σ := fun σ => by
        have h1 : D - load (S (Function.update σ i true)) =
            ∑ j, if j ∈ I.erase i ∧ σ j = false then g.d j else 0 := by
          simp only [hD, load, S, sum_filter]
          rw [← sum_sub_distrib, ← sum_filter, ← filter_filter, sum_filter, filter_mem_eq_inter, univ_inter,
            ← add_sum_erase I _ hi]
          rw [Function.update_self, ite_eq_left rfl, sub_self, zero_add]
          refine sum_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (ne_of_mem_erase hj)]
          cases σ j <;> simp
        rw [h1, sum_div, ← sum_neg_distrib, Real.exp_sum]
        refine prod_congr rfl fun j _ => ?_
        split_ifs <;> simp
      have hpoint : ∀ σ, ∑ k, w' t i k * V (S (Function.update σ i k)) ≤ -(e * g.G i) * φ i (y σ) := by
        intro σ
        have h1 := hstep (hS (Function.update σ i true)) (i := i) (by simp [S, hi])
        rw [hy] at h1
        have h2 : (S (Function.update σ i true)).erase i = S (Function.update σ i false) := by
          ext j
          simp only [S, mem_erase, mem_filter]
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        rw [h2] at h1
        have h3 := mul_le_mul_of_nonneg_left h1 (div_pos he0 hk0).le
        simp only [w', Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
        rw [← he]
        have h4 : e / kap (g.d i / R) * (kap (g.d i / R) * φ i (y σ) * g.G i +
            V (S (Function.update σ i false))) = e * φ i (y σ) * g.G i +
              e / kap (g.d i / R) * V (S (Function.update σ i false)) := by
          field_simp
        rw [h4] at h3
        linarith
      refine (mix_mono (hw0 t ht0 ht1) hpoint).trans ?_
      rw [mix_const_mul]
      -- the mean of the discount
      have hmean : mix (w t) y = Real.exp (-((D - g.d i) * t / R)) := by
        have h1 := mix_prod (w t) fun j k => if j ∈ I.erase i ∧ k = false then Real.exp (-(g.d j / R)) else 1
        simp only [y]
        rw [h1]
        have h2 : ∀ j, (∑ k, w t j k * if j ∈ I.erase i ∧ k = false then Real.exp (-(g.d j / R)) else 1) =
            if j ∈ I.erase i then Real.exp (-(g.d j * t / R)) else 1 := fun j => by
          by_cases hj : j ∈ I.erase i
          · rw [ite_eq_left hj, ← waiting_mean hR (g.d_pos j) t]
            simp [w, hj]
          · rw [ite_eq_right hj]
            simp [w, hj]
        rw [prod_congr rfl fun j _ => h2 j, ← prod_filter, filter_mem_eq_inter, univ_inter, ← Real.exp_sum]
        congr 1
        rw [sum_neg_distrib, ← sum_div, ← sum_mul, hD, ← add_sum_erase I g.d hi]
        congr 2
        ring
      have hconv : φ i (Real.exp (-((D - g.d i) * t / R))) ≤ mix (w t) fun σ => φ i (y σ) := by
        refine max_le (mix_nonneg (hw0 t ht0 ht1) fun σ => le_max_left _ _) ?_
        have h1 : mix (w t) (fun σ => (R - U) / κ i * y σ + -((R - κ i) / κ i)) ≤
            mix (w t) fun σ => φ i (y σ) :=
          mix_mono (hw0 t ht0 ht1) fun σ => le_trans (le_of_eq (by ring)) (le_max_right _ _)
        rw [mix_add, mix_const_mul, mix_const (hw1 t), hmean] at h1
        refine le_trans (le_of_eq (by ring)) h1
      have hlast : share R U s (κ i) t ≤ e * φ i (Real.exp (-((D - g.d i) * t / R))) := by
        refine max_le (mul_nonneg he0.le (le_max_left _ _)) ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) he0.le)
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hκ.le
        have h1 : e * Real.exp (-((D - g.d i) * t / R)) = Real.exp (-(D * t / R)) := by
          rw [he, ← Real.exp_add]; congr 1; ring
        have h2 : Real.exp (-(s * t / R)) ≤ Real.exp (-(D * t / R)) :=
          Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs ht0) hR.le))
        have h3 : e ≤ 1 := Real.exp_le_one_iff.2 (by
          have := div_nonneg (mul_nonneg hdi.le ht0) hR.le; linarith)
        have h4 := mul_le_mul_of_nonneg_left h2 hRU
        have h5 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 hκR)
        rw [← h1] at h4
        linarith
      have h1 := mul_le_mul_of_nonneg_left hconv (mul_nonneg he0.le (g.G_nonneg i))
      have h2 := mul_le_mul_of_nonneg_left hlast (g.G_nonneg i)
      linarith
    have h1 : (∑ i, mix (w t) fun σ => ∑ k, w' t i k * V (S (Function.update σ i k))) =
        ∑ i ∈ I, mix (w t) fun σ => ∑ k, w' t i k * V (S (Function.update σ i k)) :=
      (sum_subset (subset_univ I) fun i _ hi => hzero i hi).symm
    simp only [Φ']
    rw [h1, ← sum_add_distrib]
    exact sum_nonpos fun i hi => by linarith [hone i hi]
  have hend := end_le_start (fun t _ _ => hΦ t) hΦ'
  have hstart : Φ 0 = g.floorValue (I ∪ X) r U := by
    simp only [Φ, intervalIntegral.integral_same, mul_zero, sum_const_zero, add_zero]
    rw [mix_pure (fun _ => true) fun i k => by cases k <;> simp [w, waiting]]
    simp [V, S, load, m, ← hD]
  have hfin : Φ 1 = g.floorValue X r (m D) + ∑ i ∈ I, g.G i * ∫ x in (0 : ℝ)..1, share R U s (κ i) x := by
    simp only [Φ]
    rw [mix_pure (fun _ => false) fun i k => by
      have := (one_sub_exp_pos (div_pos (g.d_pos i) hR)).ne'
      cases k <;> simp [w, waiting, div_self this]]
    simp [V, S, load]
  rw [hstart, hfin] at hend
  have hD0 : 0 ≤ D := sum_nonneg fun i _ => (g.d_pos i).le
  have hanti := g.floorValue_anti X r (m := m D) (m' := R - (R - U) * Real.exp (-(s / R))) (hm0 D hD0) (by
    simp only [m]
    have h1 : Real.exp (-(s / R)) ≤ Real.exp (-(D / R)) :=
      Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right hs hR.le))
    have h2 := mul_le_mul_of_nonneg_left h1 hRU
    linarith)
  linarith

end Game

end AdaptiveTesting
