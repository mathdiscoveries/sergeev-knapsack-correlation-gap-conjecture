/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Certificate
public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Focal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The bounds used by the checker

Each number computed by the programs in `Certificate.lean` is a bound for a real quantity of `Blocks.lean`. This file
proves this for the exponential function, for `κ` and `μ`, for `roomBound` and for the envelope. The estimate
`roomBound_ge` is the bound (11) of the written proof.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

/-! ## Real estimates -/

/-- `1 - t + t²/2 - t³/6 ≤ e^(-t)`. -/
theorem exp_neg_ge_cubic {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
  have hmono : MonotoneOn (fun t : ℝ => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
      (Set.Ici 0) := by
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
        (1 - x + x ^ 2 / 2 - Real.exp (-x)) x := fun x => by
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-x) * -1) x :=
        (hasDerivAt_neg x).exp
      have h2 := (((hasDerivAt_id x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub
        ((hasDerivAt_pow 3 x).div_const 6)
      refine (h1.sub h2).congr_deriv ?_
      norm_num
      ring
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.2 fun x => (hd x).continuousAt).continuousOn
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    linarith [exp_neg_le_quadratic (le_of_lt hx)]
  have h := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
  simp only [neg_zero, Real.exp_zero] at h
  linarith

/-- The number `x μ(x)` grows with `x`. -/
theorem mul_mu_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : x * mu x ≤ y * mu y := by
  rw [mul_mu, mul_mu]
  have h1 := Real.add_one_le_exp (y - x)
  have h2 : Real.exp (-x) = Real.exp (y - x) * Real.exp (-y) := by rw [← Real.exp_add]; ring_nf
  have h3 : 2 + y ≤ (2 + x) * Real.exp (y - x) := by
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 + x by linarith)
    have := mul_nonneg hx (sub_nonneg.2 h)
    linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-y)).le
  rw [h2]
  linarith

/-- A lower bound for `roomBound`: the integral up to the time `r Z / s`, without the positive part. -/
theorem roomBound_ge {s r a Z : ℝ} (hs : 0 < s) (ha : 0 < a) (har : a < r) (hZ0 : 0 ≤ Z) (hZ : Z * r ≤ s) :
    r * (r * (1 - Real.exp (-Z)) - a * Z) / (s * (r - a)) ≤ roomBound s r a := by
  have hr : 0 < r := ha.trans har
  have hra : 0 < r - a := sub_pos.2 har
  set τ := r * Z / s with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := by rw [hτ, div_le_one hs]; linarith
  rw [roomBound, ite_eq_left har]
  have hint : ∀ x y : ℝ, IntervalIntegrable (Game.share r 0 s (r - a)) MeasureTheory.volume x y := fun x y =>
    (Game.continuous_share _ _ _ _).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 τ) (hint τ 1)]
  have h1 : 0 ≤ ∫ t in τ..1, Game.share r 0 s (r - a) t :=
    intervalIntegral.integral_nonneg hτ1 fun t _ => le_max_left _ _
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (-(r * (r / s) * Real.exp (-(s * t / r))) - a * t) / (r - a))
      (((r - 0) * Real.exp (-(s * t / r)) - (r - (r - a))) / (r - a)) t := fun t => by
    have h2 : HasDerivAt (fun t : ℝ => -(s * t / r)) (-(s / r)) t := by
      simpa using (((hasDerivAt_id' t).const_mul s).div_const r).fun_neg
    have h3 := (((h2.exp.const_mul (r * (r / s))).fun_neg.fun_sub ((hasDerivAt_id' t).const_mul a)).div_const (r - a))
    refine h3.congr_deriv ?_
    field_simp
    ring
  have hc : Continuous fun t : ℝ => ((r - 0) * Real.exp (-(s * t / r)) - (r - (r - a))) / (r - a) := by fun_prop
  have h2 : ∫ t in (0 : ℝ)..τ, ((r - 0) * Real.exp (-(s * t / r)) - (r - (r - a))) / (r - a) ≤
      ∫ t in (0 : ℝ)..τ, Game.share r 0 s (r - a) t :=
    intervalIntegral.integral_mono_on hτ0 (hc.intervalIntegrable _ _) (hint 0 τ) fun t _ => le_max_right _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)] at h2
  have h3 : -(s * τ / r) = -Z := by rw [hτ]; field_simp
  rw [h3] at h2
  have h4 : r * (r * (1 - Real.exp (-Z)) - a * Z) / (s * (r - a)) =
      (-(r * (r / s) * Real.exp (-Z)) - a * τ) / (r - a) -
        (-(r * (r / s) * Real.exp (-(s * 0 / r))) - a * 0) / (r - a) := by
    rw [hτ]
    simp
    field_simp
    ring
  rw [h4]
  linarith

/-- Every affine function below the heights `g`, `h` and `0` at `0`, `1` and `2` is below the envelope. -/
theorem affine_le_envelope {g h d α β : ℝ} (h0 : 0 ≤ d) (h2 : d ≤ 2) (hg : α ≤ g) (hh : α - β ≤ h)
    (hz : α ≤ 2 * β) : α - β * d ≤ envelope g h d := by
  unfold envelope
  by_cases h1 : g / 2 ≤ h
  · rw [max_eq_left (by linarith)]
    have e1 := mul_le_mul_of_nonneg_left hg (show 0 ≤ 1 - d / 2 by linarith)
    have e2 := mul_le_mul_of_nonneg_left hz h0
    linarith
  · rw [max_eq_right (by linarith)]
    rcases le_total d 1 with h3 | h3
    · rw [min_eq_left (by linarith)]
      have e1 := mul_le_mul_of_nonneg_left hg (show 0 ≤ 1 - d by linarith)
      have e2 := mul_le_mul_of_nonneg_left hh h0
      linarith
    · rw [min_eq_right (by linarith)]
      have e1 := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 - d by linarith)
      have e2 := mul_le_mul_of_nonneg_left hz (show 0 ≤ d - 1 by linarith)
      linarith

/-- The envelope grows with the heights and decreases in the mean. -/
theorem envelope_mono {g g' h h' d d' : ℝ} (hg0 : 0 ≤ g) (hh0 : 0 ≤ h) (hg : g ≤ g') (hh : h ≤ h') (h0 : 0 ≤ d')
    (hd : d' ≤ d) (h2 : d ≤ 2) : envelope g h d ≤ envelope g' h' d' := by
  obtain ⟨α, β, hβ, h3, h4, h5, h6⟩ := exists_affine (d := d) hg0 hh0
  rw [← h6]
  have h7 := affine_le_envelope h0 (hd.trans h2) (h3.trans hg) (h4.trans hh) h5
  have := mul_le_mul_of_nonneg_left hd hβ
  linarith

namespace Cert

/-! ## Rounded numbers -/

theorem unit_pos : (0 : ℝ) < unit := by unfold unit; norm_num

theorem div_cast_le (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := Nat.cast_div_le

theorem lt_div_cast (a : ℕ) {b : ℕ} (h : 0 < b) : (a : ℝ) / b < ((a / b : ℕ) : ℝ) + 1 := by
  have h1 := Nat.lt_div_mul_add (a := a) h
  have hb : (0 : ℝ) < b := by exact_mod_cast h
  rw [div_lt_iff₀ hb]
  have h2 : a < (a / b + 1) * b := by rw [Nat.add_mul, one_mul]; exact h1
  exact_mod_cast h2

theorem sub_cast_le {a b : ℕ} {x : ℝ} (h : (a : ℝ) - b ≤ x) (hx : 0 ≤ x) : ((a - b : ℕ) : ℝ) ≤ x := by
  rcases le_total b a with hab | hab
  · rw [Nat.cast_sub hab]; exact h
  · rw [Nat.sub_eq_zero_of_le hab]; simpa using hx

theorem le_sub_cast (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with hab | hab
  · rw [Nat.cast_sub hab]
  · have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith [(Nat.cast_nonneg (a - b) : (0 : ℝ) ≤ _)]

theorem least_eq (a b : ℕ) : least a b = min a b := by
  unfold least
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, min_eq_left h]; rfl
  · have : Nat.ble a b = false := by
      rw [Bool.eq_false_iff]; exact fun hh => h (Nat.le_of_ble_eq_true hh)
    rw [this, min_eq_right (le_of_not_ge h)]; rfl

/-! ## The tables -/

theorem tabOK_spec : ∀ n k, tabOK n k = true → ∀ j < n, expHi (k + j) * expHi 1 ≤ expHi (k + j + 1) * unit ∧
    expLo (k + j + 1) * unit ≤ expLo (k + j) * expLo 1 := by
  intro n
  induction n with
  | zero => intro k _ j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ n ih =>
    intro k h j hj
    simp only [tabOK, Bool.and_eq_true, Nat.ble_eq] at h
    cases j with
    | zero => exact ⟨h.1, h.2.1⟩
    | succ j =>
      have := ih (k + 1) h.2.2 j (by omega)
      rwa [show k + 1 + j = k + (j + 1) by omega] at this

theorem tab_check : tabOK 1536 0 = true := by decide +kernel

theorem exp_nat (k : ℕ) : Real.exp (-((k + 1 : ℕ) : ℝ) / 512) = Real.exp (-(k : ℝ) / 512) * Real.exp (-1 / 512) := by
  rw [← Real.exp_add]; congr 1; push_cast; ring

/-- The two tables enclose the exponential function. -/
theorem exp_spec : ∀ k ≤ 1536, (expLo k : ℝ) ≤ Real.exp (-(k : ℝ) / 512) * unit ∧
    Real.exp (-(k : ℝ) / 512) * unit ≤ expHi k := by
  have hU := unit_pos
  have h1 : (expLo 1 : ℝ) ≤ Real.exp (-1 / 512) * unit := by
    have h2 := mul_le_mul_of_nonneg_right (exp_neg_ge_cubic (t := 1 / 512) (by norm_num)) hU.le
    rw [show -(1 / 512 : ℝ) = -1 / 512 by ring] at h2
    refine le_trans ?_ h2
    have : expLo 1 = 1071646718 := by decide +kernel
    rw [this]; unfold unit; norm_num
  have h1' : Real.exp (-1 / 512) * unit ≤ expHi 1 := by
    have h2 := mul_le_mul_of_nonneg_right (exp_neg_le_quadratic (y := 1 / 512) (by norm_num)) hU.le
    rw [show -(1 / 512 : ℝ) = -1 / 512 by ring] at h2
    refine le_trans h2 ?_
    have : expHi 1 = 1071646721 := by decide +kernel
    rw [this]; unfold unit; norm_num
  intro k hk
  induction k with
  | zero =>
    have e1 : expLo 0 = unit := by decide +kernel
    have e2 : expHi 0 = unit := by decide +kernel
    rw [e1, e2]
    simp
  | succ k ih =>
    obtain ⟨i1, i2⟩ := ih (by omega)
    obtain ⟨h2, h3⟩ := tabOK_spec _ _ tab_check k (by omega)
    rw [zero_add] at h2 h3
    have h2' : (expHi k : ℝ) * expHi 1 ≤ expHi (k + 1) * unit := by exact_mod_cast h2
    have h3' : (expLo (k + 1) : ℝ) * unit ≤ expLo k * expLo 1 := by exact_mod_cast h3
    have p1 := Real.exp_pos (-(k : ℝ) / 512)
    have p2 := Real.exp_pos (-1 / 512)
    have i3 := mul_le_mul i1 h1 (Nat.cast_nonneg _) (mul_pos p1 hU).le
    have i4 := mul_le_mul i2 h1' (mul_pos p2 hU).le (Nat.cast_nonneg _)
    rw [exp_nat]
    constructor
    · refine le_of_mul_le_mul_right ?_ hU
      linarith
    · refine le_of_mul_le_mul_right ?_ hU
      linarith

theorem expHi_ge {k : ℕ} (hk : k ≤ 1536) {x : ℝ} (hx : (k : ℝ) ≤ x * 512) : Real.exp (-x) * unit ≤ expHi k := by
  refine le_trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) unit_pos.le) (exp_spec k hk).2
  linarith

theorem expLo_le {k : ℕ} (hk : k ≤ 1536) {x : ℝ} (hx : x * 512 ≤ k) : (expLo k : ℝ) ≤ Real.exp (-x) * unit := by
  refine (exp_spec k hk).1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) unit_pos.le)
  linarith

theorem kapLo_le {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ 1536) {x : ℝ} (hx0 : 0 ≤ x) (hx : x * 512 ≤ k) :
    (kapLo k : ℝ) ≤ kap x * unit := by
  have hU := unit_pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast h1
  have h2 : x ≤ k / 512 := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (kap_anti hx0 h2) hU.le)
  have h3 := mul_kap ((k : ℝ) / 512)
  have h4 := expHi_ge hk (x := (k : ℝ) / 512) (by linarith)
  have hk' := kap_nonneg (show 0 ≤ (k : ℝ) / 512 by positivity)
  unfold kapLo
  refine (div_cast_le _ _).trans ?_
  rw [div_le_iff₀ hk0]
  push_cast
  have h5 : ((unit - expHi k : ℕ) : ℝ) ≤ (k : ℝ) / 512 * kap ((k : ℝ) / 512) * unit := by
    refine sub_cast_le ?_ (by positivity)
    rw [h3]; linarith
  linarith

theorem muLo_le {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ 1536) {x : ℝ} (hx0 : 0 ≤ x) (hx : x * 512 ≤ k) :
    (muLo k : ℝ) ≤ mu x * unit := by
  have hU := unit_pos
  have hk0 : (0 : ℝ) < k := by exact_mod_cast h1
  have h2 : x ≤ k / 512 := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mu_anti hx0 h2) hU.le)
  have h3 := mul_mu ((k : ℝ) / 512)
  have h4 := expHi_ge hk (x := (k : ℝ) / 512) (by linarith)
  have hk' := mu_nonneg (show 0 ≤ (k : ℝ) / 512 by positivity)
  unfold muLo
  refine (div_cast_le _ _).trans ?_
  rw [div_le_iff₀ hk0]
  have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1024 + k by positivity)
  have h6 : mu ((k : ℝ) / 512) * unit * k = 512 * (((k : ℝ) / 512 * mu ((k : ℝ) / 512)) * unit) := by ring
  refine sub_cast_le ?_ (by positivity)
  rw [h6, h3]
  push_cast
  linarith

theorem le_countHi {k : ℕ} (hk : k ≤ 1536) {x : ℝ} (hx0 : 0 ≤ x) (hx : x * 512 ≤ k) :
    x * mu x * unit ≤ countHi k ∧ countHi k ≤ 2 * unit := by
  have hU := unit_pos
  refine ⟨?_, Nat.sub_le _ _⟩
  have h2 : x ≤ k / 512 := by linarith
  refine le_trans (mul_le_mul_of_nonneg_right (mul_mu_mono hx0 h2) hU.le) ?_
  rw [mul_mu]
  have h4 := expLo_le hk (x := (k : ℝ) / 512) (by linarith)
  have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1024 + k by positivity)
  have h6 := div_cast_le ((1024 + k) * expLo k) 512
  unfold countHi
  refine le_trans ?_ (le_sub_cast _ _)
  push_cast at h6 ⊢
  linarith

/-! ## The bound for one tiny item -/

theorem room_le {S r a z : ℕ} (hS : 1 ≤ S) (ha : 0 < a) (har : a < r) (hz : z ≤ 1536) {s r' a' : ℝ} (hs0 : 0 ≤ s)
    (hs : s * 128 ≤ S) (hr : r ≤ r' * 1440) (ha0 : 0 ≤ a') (ha' : a' * 1440 ≤ a) :
    (room S r a z : ℝ) ≤ roomBound s r' a' * unit := by
  have hU := unit_pos
  have hS0 : (0 : ℝ) < S := by exact_mod_cast hS
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have harR : (a : ℝ) < r := by exact_mod_cast har
  have hrR : (0 : ℝ) < r := haR.trans harR
  have h1 : roomBound (S / 128) (r / 1440) (a / 1440) ≤ roomBound s r' a' :=
    roomBound_mono hs0 (by linarith) (by positivity) (by linarith) ha0 (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 hU.le)
  unfold room
  rw [least_eq]
  set k := min z (4 * S * 1440 / r) with hk
  have hk1 : k ≤ 1536 := (min_le_left _ _).trans hz
  have hk2 : (k : ℝ) * r ≤ 4 * S * 1440 := by
    have h2 : k ≤ 4 * S * 1440 / r := min_le_right _ _
    have h3 := Nat.mul_le_of_le_div _ _ _ h2
    exact_mod_cast h3
  have hra : (0 : ℝ) < (r : ℝ) - a := sub_pos.2 harR
  have h3 := expHi_ge hk1 (x := (k : ℝ) / 512) (by linarith)
  set e := Real.exp (-((k : ℝ) / 512)) with he
  -- the rounded numerator
  have hnum : ((512 * r * (unit - expHi k) - a * k * unit : ℕ) : ℝ) ≤ max 0 ((512 * r * (1 - e) - a * k) * unit) := by
    refine sub_cast_le (le_trans ?_ (le_max_right _ _)) (le_max_left _ _)
    have h4 : ((unit - expHi k : ℕ) : ℝ) ≤ (1 - e) * unit := by
      refine sub_cast_le (by linarith) (mul_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 ?_)) hU.le)
      have : (0 : ℝ) ≤ (k : ℝ) / 512 := by positivity
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 512 * r by positivity)
    push_cast
    linarith
  unfold roomAt
  refine (div_cast_le _ _).trans ?_
  have hden : ((5760 * S * (r - a) : ℕ) : ℝ) = 5760 * S * (r - a) := by
    push_cast [Nat.cast_sub har.le]; ring
  rw [hden, div_le_iff₀ (by positivity), Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left hnum hrR.le).trans ?_
  rcases le_total ((512 * r * (1 - e) - a * k) * unit) 0 with h6 | h6
  · rw [max_eq_left h6, mul_zero]
    exact mul_nonneg (mul_nonneg (roomBound_nonneg _ _ _) hU.le) (by positivity)
  · rw [max_eq_right h6]
    have h2 := roomBound_ge (s := S / 128) (r := r / 1440) (a := a / 1440) (Z := k / 512) (by positivity)
      (by positivity) (by linarith) (by positivity) (by linarith)
    rw [← he] at h2
    have h7 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ unit * (5760 * S * (r - a)) by positivity)
    refine le_trans (le_of_eq ?_) (h7.trans (le_of_eq (by ring)))
    field_simp
    ring

/-- The rounded envelope. -/
theorem envLo_le {g h d : ℕ} {G H d' : ℝ} (hg : (g : ℝ) ≤ G * unit) (hh : (h : ℝ) ≤ H * unit) (h0 : 0 ≤ d')
    (hd : d' * unit ≤ d) (h2 : d ≤ 2 * unit) : (envLo g h d : ℝ) ≤ envelope G H d' * unit := by
  have hU := unit_pos
  have h2' : (d : ℝ) ≤ 2 * unit := by exact_mod_cast h2
  have key := envelope_mono (g := g / unit) (h := h / unit) (d := d / unit) (d' := d') (by positivity) (by positivity)
    ((div_le_iff₀ hU).2 hg) ((div_le_iff₀ hU).2 hh) h0 ((le_div_iff₀ hU).2 hd) ((div_le_iff₀ hU).2 h2')
  refine le_trans ?_ (mul_le_mul_of_nonneg_right key hU.le)
  have hU2 : (0 : ℝ) < 2 * unit := by linarith
  unfold envLo envelope
  by_cases h3 : g ≤ 2 * h
  · have h3' : (g : ℝ) ≤ 2 * h := by exact_mod_cast h3
    rw [Nat.ble_eq_true_of_le h3, Bool.cond_true, max_eq_left (by
      have := div_le_div_of_nonneg_right h3' hU.le
      rw [mul_div_assoc] at this
      linarith)]
    refine (div_cast_le _ _).trans (le_of_eq ?_)
    push_cast [Nat.cast_sub h2]
    field_simp
    ring
  · have h3' : 2 * (h : ℝ) ≤ g := by exact_mod_cast (not_le.1 h3).le
    have hgh : h ≤ g := by omega
    have e3 : Nat.ble g (2 * h) = false := by
      rw [Bool.eq_false_iff]; exact fun hh => h3 (Nat.le_of_ble_eq_true hh)
    have h4 : (0 : ℝ) ≤ g / unit / 2 - h / unit := by
      have := div_le_div_of_nonneg_right h3' hU.le
      rw [mul_div_assoc] at this
      linarith
    rw [e3, Bool.cond_false, max_eq_right h4]
    by_cases h5 : d ≤ unit
    · have h5' : (d : ℝ) ≤ unit := by exact_mod_cast h5
      have h6 : (d : ℝ) / unit ≤ 1 := (div_le_one hU).2 h5'
      rw [Nat.ble_eq_true_of_le h5, Bool.cond_true, min_eq_left (by linarith)]
      refine (div_cast_le _ _).trans ?_
      have h7 : (g - h) * d ≤ g * unit := Nat.mul_le_mul (Nat.sub_le _ _) h5
      push_cast [Nat.cast_sub h7, Nat.cast_sub hgh]
      refine le_of_eq ?_
      field_simp
      ring
    · have h5' : (unit : ℝ) ≤ d := by exact_mod_cast (not_le.1 h5).le
      have h6 : 1 ≤ (d : ℝ) / unit := (one_le_div hU).2 h5'
      have e5 : Nat.ble d unit = false := by
        rw [Bool.eq_false_iff]; exact fun hh => h5 (Nat.le_of_ble_eq_true hh)
      rw [e5, Bool.cond_false, min_eq_right (by linarith)]
      refine (div_cast_le _ _).trans (le_of_eq ?_)
      push_cast [Nat.cast_sub h2]
      field_simp
      ring

end Cert

end AdaptiveTesting
