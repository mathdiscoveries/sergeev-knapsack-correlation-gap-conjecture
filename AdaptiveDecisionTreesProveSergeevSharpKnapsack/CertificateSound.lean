/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.CertificateBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The checks for one size interval are sound

This file treats the parts of the checker that `Cert.cellOK` combines. `Cert.sizeOK_spec` proves the final inequality for
the sizes of one interval, `Cert.mediumOK_spec` and `Cert.tinyOK_spec` pass from a list of intervals to each of them, and
`Cert.medium_rest` and `Cert.restLo_spec` treat the exits caused by big items. `Cover.lean` combines them to
`Cert.cellOK_spec` and `Cert.coverOK_spec`: if `Cert.coverOK` accepts a tree of subdivisions for a cell in `[0,1]²`
whose lower corner has `s + m < 1`, then `Covered s m` holds for all pairs of loads of the cell with `s + m ≤ 1`.

For fixed bounds of the three kinds of blocks the final inequality is affine in the eligibility `b` and concave in the
exit rate `u`, so that the corners of a rectangle of pairs `(b, u)` suffice. Lemma 8 of the written proof is `low_load`.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

namespace Cert

/-! ## The corners -/

/-- The final inequality with the bound `x` for the exits: the left side minus the right side. -/
def surplus (x A b u : ℝ) : ℝ :=
  b * mom0 + x * (mom0 - b * mom1 + u * (mom1 - b * mom2)) + Real.exp (-2) * (A * (1 - b + u * (1 - b / 2))) - mom0

theorem surplus_mono {x x' A A' b u : ℝ} (hb1 : b ≤ 1) (hu : 0 ≤ u) (hx : x ≤ x') (hA : A ≤ A') :
    surplus x A b u ≤ surplus x' A' b u := by
  obtain ⟨h1, h2, h3⟩ := mom_facts
  have k1 : b * mom1 ≤ 1 * mom1 := mul_le_mul_of_nonneg_right hb1 (by linarith)
  have k2 : b * mom2 ≤ 1 * mom2 := mul_le_mul_of_nonneg_right hb1 h1.le
  have k3 := mul_nonneg hu (show 0 ≤ mom1 - b * mom2 by linarith)
  have k4 := mul_le_mul_of_nonneg_right hx (show 0 ≤ mom0 - b * mom1 + u * (mom1 - b * mom2) by linarith)
  have k5 : 0 ≤ 1 - b + u * (1 - b / 2) := add_nonneg (by linarith) (mul_nonneg hu (by linarith))
  have k6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA k5) (Real.exp_pos (-2)).le
  unfold surplus
  linarith

theorem affine_nonneg {p q b b0 b1 : ℝ} (h0 : 0 ≤ p + q * b0) (h1 : 0 ≤ p + q * b1) (hb0 : b0 ≤ b) (hb1 : b ≤ b1) :
    0 ≤ p + q * b := by
  rcases le_total 0 q with h | h
  · linarith [mul_le_mul_of_nonneg_left hb0 h]
  · linarith [mul_le_mul_of_nonpos_left hb1 h]

theorem surplus_affine {x A u b b0 b1 : ℝ} (h0 : 0 ≤ surplus x A b0 u) (h1 : 0 ≤ surplus x A b1 u) (hb0 : b0 ≤ b)
    (hb1 : b ≤ b1) : 0 ≤ surplus x A b u := by
  have key : ∀ t, surplus x A t u = (x * (mom0 + u * mom1) + Real.exp (-2) * (A * (1 + u)) - mom0) +
      (mom0 - x * (mom1 + u * mom2) - Real.exp (-2) * (A * (1 + u / 2))) * t := fun t => by unfold surplus; ring
  rw [key] at h0 h1 ⊢
  exact affine_nonneg h0 h1 hb0 hb1

/-- For exits that shrink linearly with `u` the surplus is concave in `u`. -/
theorem surplus_concave {H B A b u t : ℝ} (hB : 0 ≤ B) (hb1 : b ≤ 1) (h0 : 0 ≤ surplus H A b 0)
    (h1 : 0 ≤ surplus (H - t * B) A b t) (hu0 : 0 ≤ u) (hut : u ≤ t) : 0 ≤ surplus (H - u * B) A b u := by
  obtain ⟨m1, m2, m3⟩ := mom_facts
  rcases (hu0.trans hut).eq_or_lt with ht | ht
  · have hu : u = 0 := by linarith
    rw [hu]; simpa using h0
  have k2 : b * mom2 ≤ 1 * mom2 := mul_le_mul_of_nonneg_right hb1 m1.le
  have k3 := mul_nonneg (mul_nonneg hB (show 0 ≤ mom1 - b * mom2 by linarith))
    (mul_nonneg (mul_nonneg ht.le hu0) (sub_nonneg.2 hut))
  refine nonneg_of_mul_nonneg_right (a := t) ?_ ht
  have e1 : t * surplus (H - u * B) A b u = (t - u) * surplus H A b 0 + u * surplus (H - t * B) A b t +
      B * (mom1 - b * mom2) * (t * u * (t - u)) := by unfold surplus; ring
  rw [e1]
  have := mul_nonneg (sub_nonneg.2 hut) h0
  have := mul_nonneg hu0 h1
  linarith

/-- The subtractions in `corner` do not cut off anything. -/
theorem corner_nat {D bn : ℕ} (un : ℕ) (hb : bn ≤ D) :
    bn * 323325 ≤ 1187984 * D ∧ bn * 1187990 * D ≤ 3458656 * D * D + un * (1187984 * D - bn * 323325) ∧
      bn ≤ 2 * D ∧ 2 * bn * D ≤ 2 * D * D + un * (2 * D - bn) := by
  have h1 : bn * 1187990 * D ≤ 3458656 * D * D := Nat.mul_le_mul_right D (by omega)
  have h2 : 2 * bn * D ≤ 2 * D * D := Nat.mul_le_mul_right D (by omega)
  refine ⟨by omega, ?_, by omega, ?_⟩
  · generalize un * (1187984 * D - bn * 323325) = y
    omega
  · generalize un * (2 * D - bn) = y
    omega

theorem corner_spec {X A bn un : ℕ} (hb : bn ≤ den) (h : corner X A bn un = true) :
    0 ≤ surplus (X / unit) (A / unit) (bn / den) (un / den) := by
  have hU := unit_pos
  have hD : (0 : ℝ) < den := by unfold den; norm_num
  obtain ⟨e1, e2⟩ := exp_two_bounds
  have h1 := Nat.le_of_ble_eq_true h
  obtain ⟨c1, c2, c3, c4⟩ := corner_nat un hb
  have h2 : (2 * unit * 3458660 * ((den : ℝ) - bn) * den) ≤
      2 * X * (3458656 * den * den + un * (1187984 * den - bn * 323325) - bn * 1187990 * den) +
        1082680 * A * (2 * den * den + un * (2 * den - bn) - 2 * bn * den) := by
    have h3 : ((2 * unit * 3458660 * (den - bn) * den : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 h1
    push_cast [Nat.cast_sub hb, Nat.cast_sub c1, Nat.cast_sub c2, Nat.cast_sub c3, Nat.cast_sub c4] at h3
    exact h3
  set β : ℝ := bn / den with hβ
  set ν : ℝ := un / den with hν
  set x : ℝ := X / unit with hx
  set α : ℝ := A / unit with hα
  have eb : (bn : ℝ) = β * den := by rw [hβ]; field_simp
  have eu : (un : ℝ) = ν * den := by rw [hν]; field_simp
  have ex : (X : ℝ) = x * unit := by rw [hx]; field_simp
  have ea : (A : ℝ) = α * unit := by rw [hα]; field_simp
  have hβ0 : 0 ≤ β := by positivity
  have hβ1 : β ≤ 1 := (div_le_one hD).2 (by exact_mod_cast hb)
  have hν0 : 0 ≤ ν := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hα0 : 0 ≤ α := by positivity
  rw [eb, eu, ex, ea] at h2
  have h3 : 3458660 * (1 - β) ≤ x * (3458656 + ν * (1187984 - β * 323325) - β * 1187990) +
      1082680 * (α * (1 - β + ν * (1 - β / 2))) := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * unit * den * den by positivity)
    linarith
  -- the rational constants enclose the integrals
  have q0 := mul_le_mul_of_nonneg_right (show mom0 ≤ 3458660 / 8000000 by unfold mom0; linarith) (sub_nonneg.2 hβ1)
  have k1 := mul_le_mul_of_nonneg_left (show mom1 ≤ 1187990 / 8000000 by unfold mom1; linarith) hβ0
  have k2 := mul_le_mul_of_nonneg_left (show mom2 ≤ 323325 / 8000000 by unfold mom2; linarith) hβ0
  have k3 : 1187984 / 8000000 ≤ mom1 := by unfold mom1; linarith
  have k4 : 3458656 / 8000000 ≤ mom0 := by unfold mom0; linarith
  have k5 := mul_le_mul_of_nonneg_left (show 1187984 / 8000000 - β * (323325 / 8000000) ≤ mom1 - β * mom2 by linarith) hν0
  have q1 := mul_le_mul_of_nonneg_left (show 3458656 / 8000000 - β * (1187990 / 8000000) +
    ν * (1187984 / 8000000 - β * (323325 / 8000000)) ≤ mom0 - β * mom1 + ν * (mom1 - β * mom2) by linarith) hx0
  have q2 := mul_le_mul_of_nonneg_right (show 1082680 / 8000000 ≤ Real.exp (-2) by linarith)
    (mul_nonneg hα0 (show 0 ≤ 1 - β + ν * (1 - β / 2) from add_nonneg (by linarith) (mul_nonneg hν0 (by linarith))))
  unfold surplus
  linarith

theorem cornersOK_spec {H A B b0 b1 u1 : ℕ} (hb : b0 ≤ b1) (hb1 : b1 ≤ den) (h : cornersOK H A B b0 b1 u1 = true)
    {b u X A' : ℝ} (h0 : b0 ≤ b * den) (h1 : b * den ≤ b1) (hu0 : 0 ≤ u) (hu1 : u * den ≤ u1) (hX0 : 0 ≤ X)
    (hX : (H : ℝ) / unit - u * (B / unit) ≤ X) (hA : (A : ℝ) / unit ≤ A') : 0 ≤ surplus X A' b u := by
  have hU := unit_pos
  have hD : (0 : ℝ) < den := by unfold den; norm_num
  have l0 : (b0 : ℝ) / den ≤ b := (div_le_iff₀ hD).2 h0
  have l1 : b ≤ (b1 : ℝ) / den := (le_div_iff₀ hD).2 h1
  have hbn : 0 ≤ b := le_trans (by positivity) l0
  have hbm : b ≤ 1 := l1.trans ((div_le_one hD).2 (by exact_mod_cast hb1))
  have hub : u ≤ (u1 : ℝ) / den := (le_div_iff₀ hD).2 hu1
  have hB0 : (0 : ℝ) ≤ B / unit := by positivity
  simp only [cornersOK, Bool.and_eq_true] at h
  obtain ⟨c0, c1, c2⟩ := h
  have start : 0 ≤ surplus (H / unit) (A / unit) b 0 := by
    have := surplus_affine (corner_spec (hb.trans hb1) c0) (corner_spec hb1 c1) l0 l1
    simpa using this
  by_cases hc : u1 * B ≤ den * H
  · rw [Nat.ble_eq_true_of_le hc, Bool.cond_true, Bool.and_eq_true] at c2
    have k1 := surplus_affine (corner_spec (hb.trans hb1) c2.1) (corner_spec hb1 c2.2) l0 l1
    have hc' : (u1 : ℝ) * B ≤ den * H := by exact_mod_cast hc
    have k2 : ((H - (u1 * B / den + 1) : ℕ) : ℝ) / unit ≤ (H : ℝ) / unit - u1 / den * (B / unit) := by
      rw [div_le_iff₀ hU]
      have e1 : ((H : ℝ) / unit - u1 / den * (B / unit)) * unit = H - u1 * B / den := by field_simp
      rw [e1]
      refine sub_cast_le ?_ ?_
      · have := lt_div_cast (u1 * B) (b := den) (by unfold den; norm_num)
        push_cast at this ⊢
        linarith
      · rw [sub_nonneg, div_le_iff₀ hD]; linarith
    have k3 := k1.trans (surplus_mono hbm (by positivity) k2 le_rfl)
    exact (surplus_concave hB0 hbm start k3 hu0 hub).trans (surplus_mono hbm hu0 hX hA)
  · have hc3 : Nat.ble (u1 * B) (den * H) = false := by
      rw [Bool.eq_false_iff]; exact fun hh => hc (Nat.le_of_ble_eq_true hh)
    rw [hc3, Bool.cond_false, Bool.and_eq_true] at c2
    have k1 := surplus_affine (corner_spec (hb.trans hb1) c2.1) (corner_spec hb1 c2.2) l0 l1
    set t : ℝ := ((den * H / B : ℕ) : ℝ) / den with ht
    have ht0 : 0 ≤ t := by positivity
    have hBpos : (0 : ℝ) < B := by
      rcases Nat.eq_zero_or_pos B with h2 | h2
      · subst h2; simp at hc
      · exact_mod_cast h2
    have k2 : 0 ≤ (H : ℝ) / unit - t * (B / unit) := by
      have h2 := div_cast_le (den * H) B
      rw [le_div_iff₀ hBpos] at h2
      push_cast at h2
      have e1 : (H : ℝ) / unit - t * (B / unit) = (den * H - ((den * H / B : ℕ) : ℝ) * B) / (den * unit) := by
        rw [ht]; field_simp
      rw [e1]
      exact div_nonneg (by linarith) (by positivity)
    rcases le_total u t with h3 | h3
    · have k3 := k1.trans (surplus_mono hbm ht0 (x' := (H : ℝ) / unit - t * (B / unit))
        (by rw [Nat.cast_zero, zero_div]; exact k2) le_rfl)
      exact (surplus_concave hB0 hbm start k3 hu0 h3).trans (surplus_mono hbm hu0 hX hA)
    · refine k1.trans ((?_ : _ ≤ surplus ((0 : ℕ) / unit) (A / unit) b u).trans
        (surplus_mono hbm hu0 (by simpa using hX0) hA))
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1 - b / 2 by linarith)
      have h5 := mul_le_mul_of_nonneg_left (add_le_add_right h4 (1 - b)) (show (0 : ℝ) ≤ A / unit by positivity)
      have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (-2)).le
      unfold surplus
      simp only [Nat.cast_zero, zero_div, zero_mul]
      linarith

/-! ## One size interval -/

theorem exitLo_le {I J A B W y w : ℕ} (hy : y ≤ 16) (hw : w ≤ 16) (hIJ : I + J ≤ 128) (hWA : W ≤ 2 * A)
    (hWB : W ≤ 2 * B) {s m : ℝ} (hs : I ≤ s * 128) (hm : J ≤ m * 128) :
    (exitLo I J A B W y w : ℝ) / unit ≤ exitLow s m (y / 16) (w / 16) (A / unit) (B / unit) (W / unit) := by
  have hU := unit_pos
  rw [div_le_iff₀ hU]
  have e1 : exitLow s m (y / 16) (w / 16) (A / unit) (B / unit) (W / unit) * unit =
      exitLow s m (y / 16) (w / 16) A B W := by unfold exitLow; field_simp
  rw [e1]
  unfold exitLo
  refine (div_cast_le _ _).trans ?_
  have hsub : J ≤ 128 - I := by omega
  rw [div_le_iff₀ (by norm_num)]
  push_cast [Nat.cast_sub hy, Nat.cast_sub hw, Nat.cast_sub hsub, Nat.cast_sub (show I ≤ 128 by omega)]
  have hWA' : (W : ℝ) ≤ 2 * A := by exact_mod_cast hWA
  have hWB' : (W : ℝ) ≤ 2 * B := by exact_mod_cast hWB
  have hy' : (y : ℝ) ≤ 16 := by exact_mod_cast hy
  have hw' : (w : ℝ) ≤ 16 := by exact_mod_cast hw
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have cy : 0 ≤ 2 * ((A : ℝ) * (16 - y) + B * y) - 16 * W := by
    linarith [mul_le_mul_of_nonneg_right hWA' (sub_nonneg.2 hy'), mul_le_mul_of_nonneg_right hWB' hy0]
  have cw : 0 ≤ 2 * ((A : ℝ) * (16 - w) + B * w) - 16 * W := by
    linarith [mul_le_mul_of_nonneg_right hWA' (sub_nonneg.2 hw'), mul_le_mul_of_nonneg_right hWB' hw0]
  have k1 := mul_nonneg cy (sub_nonneg.2 hs)
  have k2 := mul_nonneg cw (sub_nonneg.2 hm)
  unfold exitLow
  linarith

theorem sizeOK_spec {I J y w c a0 a1 X A B W : ℕ} (h : sizeOK I J y w c a0 a1 X A B W = true) (hy : y ≤ 16)
    (hw : w ≤ 16) (hc : c ≤ 16) (ha : a0 ≤ a1) (ha1 : a1 ≤ 720) (hIJ : I + J ≤ 128) (hWA : W ≤ 2 * A)
    {s m a x A' B' : ℝ} (hs0 : 0 ≤ s) (hm0 : 0 ≤ m) (hs : I ≤ s * 128) (hm : J ≤ m * 128) (hsm : s + m ≤ 1)
    (hx : x * 128 ≤ X) (hx2 : x * c ≤ s * y + m * w) (h0 : a0 ≤ a * 1440) (h1 : a * 1440 ≤ a1)
    (hA : (A : ℝ) ≤ A' * unit) (hB : (B : ℝ) ≤ B' * unit) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 2 * a * (c / 16))
    (hu2 : u ≤ 2 * x * (c / 16)) :
    mom0 ≤ focal (2 * a * (c / 16)) u
      (exitLow s m (y / 16) (w / 16) A' B' ((least W (2 * B) : ℕ) / unit)) A' B' := by
  have hU := unit_pos
  have hdc : (den : ℝ) = 11520 := by unfold den; norm_num
  have hy' : (y : ℝ) ≤ 16 := by exact_mod_cast hy
  have hw' : (w : ℝ) ≤ 16 := by exact_mod_cast hw
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hA' : (A : ℝ) / unit ≤ A' := (div_le_iff₀ hU).2 hA
  have hB' : (B : ℝ) / unit ≤ B' := (div_le_iff₀ hU).2 hB
  have hA0 : 0 ≤ A' := le_trans (by positivity) hA'
  have hB0 : 0 ≤ B' := le_trans (by positivity) hB'
  set W0 := least W (2 * B) with hW0
  have hW1 : W0 ≤ W := by rw [hW0, least_eq]; exact min_le_left _ _
  have hW2 : W0 ≤ 2 * B := by rw [hW0, least_eq]; exact min_le_right _ _
  have hWn : (0 : ℝ) ≤ (W0 : ℝ) / unit := by positivity
  have hexit := exitLo_le (A := A) (B := B) (W := W0) hy hw hIJ (hW1.trans hWA) hW2 hs hm
  -- the coefficients of the three bounds
  have k1 : 0 ≤ 2 * (s * (1 - y / 16) + m * (1 - w / 16)) :=
    mul_nonneg two_pos.le (add_nonneg (mul_nonneg hs0 (by linarith)) (mul_nonneg hm0 (by linarith)))
  have k2 : 0 ≤ 2 * (s * (y / 16) + m * (w / 16)) - u := by linarith
  have hexit2 : exitLow s m (y / 16) (w / 16) (A / unit) (B / unit) (W0 / unit) - u * (B / unit) ≤
      exitLow s m (y / 16) (w / 16) A' B' (W0 / unit) - u * B' := by
    have := mul_le_mul_of_nonneg_left hA' k1
    have := mul_le_mul_of_nonneg_left hB' k2
    unfold exitLow
    linarith
  have hpos : 0 ≤ exitLow s m (y / 16) (w / 16) A' B' (W0 / unit) - u * B' := by
    have := mul_nonneg k1 hA0
    have := mul_nonneg k2 hB0
    have := mul_nonneg (show 0 ≤ 1 - s - m by linarith) hWn
    unfold exitLow
    linarith
  have hb1 : a1 * c ≤ den := (Nat.mul_le_mul ha1 hc).trans (by unfold den; norm_num)
  have key := cornersOK_spec (Nat.mul_le_mul_right c ha) hb1 h (b := 2 * a * (c / 16)) (u := u)
    (X := exitLow s m (y / 16) (w / 16) A' B' (W0 / unit) - u * B') (A' := A')
    (by rw [hdc]; push_cast; linarith [mul_le_mul_of_nonneg_right h0 hc0])
    (by rw [hdc]; push_cast; linarith [mul_le_mul_of_nonneg_right h1 hc0]) hu0
    (by
      rw [least_eq, Nat.cast_min]
      refine le_min ?_ ?_
      · rw [hdc]; push_cast; linarith [mul_le_mul_of_nonneg_right h1 hc0]
      · have h2 := lt_div_cast (X * c * 45) (b := 4) (by norm_num)
        rw [hdc]
        push_cast at h2 ⊢
        linarith [mul_le_mul_of_nonneg_right hx hc0])
    hpos (le_trans (by linarith) hexit2) hA'
  unfold surplus at key
  unfold focal
  linarith

/-! ## Medium items -/

theorem mediumOK_spec {I J M y w A B : ℕ} : ∀ L, mediumOK I J M y w A B L = true → ∀ x ∈ L,
    sizeOK I J y w w x.1 x.2 M A B ((1440 - 2 * x.2) * A / (1440 - x.2)) = true := by
  intro L
  induction L with
  | nil => intro _ x hx; exact absurd hx List.not_mem_nil
  | cons z zs ih =>
    intro h x hx
    simp only [mediumOK, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

/-- The intervals of a list follow each other from `e` to `f`. -/
def linked : ℕ → List (ℕ × ℕ) → ℕ → Prop
  | e, [], f => e = f
  | e, x :: xs, f => x.1 = e ∧ x.1 ≤ x.2 ∧ x.2 ≤ f ∧ linked x.2 xs f

theorem linked_spec : ∀ (L : List (ℕ × ℕ)) (e f : ℕ) (t : ℝ), linked e L f → e < t → t ≤ f →
    ∃ x ∈ L, (x.1 : ℝ) ≤ t ∧ t ≤ x.2 ∧ x.1 ≤ x.2 ∧ x.2 ≤ f := by
  intro L
  induction L with
  | nil => intro e f t h h1 h2; rw [h] at h1; linarith
  | cons x xs ih =>
    intro e f t h h1 h2
    obtain ⟨rfl, h3, h4, h5⟩ := h
    rcases le_or_gt t x.2 with h6 | h6
    · exact ⟨x, List.mem_cons_self, h1.le, h6, h3, h4⟩
    · obtain ⟨z, hz, h7⟩ := ih _ f t h5 h6 h2
      exact ⟨z, List.mem_cons_of_mem _ hz, h7⟩

/-- The bound for the mean of the exits caused by big items, for medium items. -/
theorem medium_rest {A B a1 : ℕ} (ha1 : a1 ≤ 720) {A' B' a r : ℝ} (ha : a * 1440 ≤ a1) (hA : (A : ℝ) / unit ≤ A')
    (hB : (B : ℝ) / unit ≤ B') (hr0 : 0 ≤ r) (hr : r < 1 / 2) :
    (1 - r) * (((least ((1440 - 2 * a1) * A / (1440 - a1)) (2 * B) : ℕ) : ℝ) / unit) ≤
      (1 - 2 * r) * A' + if a ≤ r then B' else 0 := by
  have hU := unit_pos
  have ha1' : (a1 : ℝ) ≤ 720 := by exact_mod_cast ha1
  have hA0 : (0 : ℝ) ≤ A / unit := by positivity
  set W := ((least ((1440 - 2 * a1) * A / (1440 - a1)) (2 * B) : ℕ) : ℝ) / unit with hW
  have hW0 : 0 ≤ W := by positivity
  have h1 : W * (1440 - a1) ≤ (1440 - 2 * a1) * (A / unit) := by
    have h2 : (least ((1440 - 2 * a1) * A / (1440 - a1)) (2 * B) : ℝ) ≤ ((1440 - 2 * a1) * A / (1440 - a1) : ℕ) := by
      rw [least_eq]; exact_mod_cast min_le_left _ _
    have h3 := h2.trans (div_cast_le _ _)
    rw [le_div_iff₀ (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)] at h3
    push_cast [Nat.cast_sub (show 2 * a1 ≤ 1440 by omega), Nat.cast_sub (show a1 ≤ 1440 by omega)] at h3
    rw [hW, div_mul_eq_mul_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h3 hU.le
  have h2 : W ≤ 2 * (B / unit) := by
    rw [hW, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hU.le
    rw [least_eq]; exact_mod_cast min_le_right _ _
  have h1A : W ≤ A / unit := by
    refine le_of_mul_le_mul_right (h1.trans ?_) (show (0 : ℝ) < 1440 - a1 by linarith)
    have : (0 : ℝ) ≤ a1 := Nat.cast_nonneg _
    linarith [mul_nonneg this hA0]
  split_ifs with h
  · have k1 := mul_le_mul_of_nonneg_left (h1A.trans hA) (show 0 ≤ 1 - 2 * r by linarith)
    have k2 := mul_le_mul_of_nonneg_right hr.le hW0
    linarith
  · have k0 : r * 1440 ≤ a1 := by linarith [not_le.1 h]
    have k1 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - r by linarith)
    have k2 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 1 - 2 * r by linarith)
    have k3 := mul_nonneg (sub_nonneg.2 k0) hA0
    have k4 : (1 - r) * W * (1440 - a1) ≤ (1 - 2 * r) * (A / unit) * (1440 - a1) := by linarith
    have k5 := le_of_mul_le_mul_right k4 (show (0 : ℝ) < 1440 - a1 by linarith)
    linarith

/-! ## Tiny items -/

theorem tinyOK_spec {I J S v y w fac k1 d : ℕ} : ∀ L, tinyOK I J S v y w fac k1 d L = true → ∀ x ∈ L,
    sizeOK I J y w y x.1 x.2.1 S (tinyA S v k1 d x.2.1 x.2.2.1 (lastCut x.2.2.2))
      (fac * room S 720 x.2.1 (lastCut x.2.2.2) / unit)
      (least ((1440 - 2 * x.2.1) * tinyA S v k1 d x.2.1 x.2.2.1 (lastCut x.2.2.2) / (1440 - x.2.1))
        (restLo S x.2.1 (tinyA S v k1 d x.2.1 x.2.2.1 (lastCut x.2.2.2)) fac 0 x.2.2.2)) = true := by
  intro L
  induction L with
  | nil => intro _ x hx; exact absurd hx List.not_mem_nil
  | cons z zs ih =>
    intro h x hx
    simp only [tinyOK, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact ih h.2 x hx

/-- The points of a list lead from `r0` to `720`, above the size `a`, and the cutoffs are in the range of the table. -/
def pointsOK (a : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | r0, [] => r0 = 720
  | r0, x :: xs => r0 ≤ x.1 ∧ x.1 ≤ 720 ∧ a < x.1 ∧ x.2 ≤ 1536 ∧ pointsOK a x.1 xs

theorem restLo_spec {S a A fac : ℕ} (hS : 1 ≤ S) (ha : 0 < a) {s a' f : ℝ} (hs0 : 0 ≤ s) (hs : s * 128 ≤ S)
    (ha0 : 0 < a') (ha' : a' * 1440 ≤ a) (hf0 : 0 ≤ f) (hf : (fac : ℝ) ≤ f * unit) :
    ∀ (L : List (ℕ × ℕ)) (r0 pg : ℕ), 0 < r0 → pointsOK a r0 L → (pg : ℝ) ≤ roomBound s (r0 / 1440) a' * unit →
      ∀ r : ℝ, r0 ≤ r * 1440 → r < 1 / 2 →
        (1 - r) * (restLo S a A fac pg L : ℝ) ≤ (1 - 2 * r) * A + f * roomBound s r a' * unit := by
  have hU := unit_pos
  intro L
  induction L with
  | nil =>
    intro r0 pg _ h _ r h1 h2
    have h' : r0 = 720 := h
    rw [h'] at h1
    push_cast at h1
    linarith
  | cons x xs ih =>
    intro r0 pg hr0 h hpg r h1 h2
    obtain ⟨p1, p2, p3, p4, p5⟩ := h
    have hr0' : (0 : ℝ) < r0 := by exact_mod_cast hr0
    have hrpos : 0 < r := by linarith
    rcases le_total (r * 1440) x.1 with h3 | h3
    · set Q := least A (fac * pg / unit) with hQ
      have q1 : (Q : ℝ) ≤ A := by rw [hQ, least_eq]; exact_mod_cast min_le_left _ _
      have q2 : (Q : ℝ) ≤ f * roomBound s r a' * unit := by
        have h4 : (Q : ℝ) ≤ ((fac * pg / unit : ℕ) : ℝ) := by rw [hQ, least_eq]; exact_mod_cast min_le_right _ _
        refine h4.trans ((div_cast_le _ _).trans ?_)
        rw [div_le_iff₀ hU]
        have h5 : roomBound s (r0 / 1440) a' ≤ roomBound s r a' :=
          roomBound_mono hs0 le_rfl (by positivity) (by linarith) ha0.le le_rfl
        have h6 := mul_le_mul hf (hpg.trans (mul_le_mul_of_nonneg_right h5 hU.le)) (Nat.cast_nonneg _)
          (mul_nonneg hf0 hU.le)
        push_cast
        linarith
      have hx1 : (x.1 : ℝ) ≤ 720 := by exact_mod_cast p2
      have h4 : (restLo S a A fac pg (x :: xs) : ℝ) * (1440 - x.1) ≤ (1440 - 2 * x.1) * A + 1440 * Q := by
        have h5 : (restLo S a A fac pg (x :: xs) : ℝ) ≤
            ((((1440 - 2 * x.1) * A + 1440 * Q) / (1440 - x.1) : ℕ) : ℝ) := by
          simp only [restLo]
          rw [least_eq]
          exact_mod_cast min_le_left _ _
        have h6 := h5.trans (div_cast_le _ _)
        rw [le_div_iff₀ (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)] at h6
        push_cast [Nat.cast_sub (show 2 * x.1 ≤ 1440 by omega), Nat.cast_sub (show x.1 ≤ 1440 by omega)] at h6
        exact h6
      have k1 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1 - r by linarith)
      have k2 := mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 q1)
      have k3 : (1 - r) * (restLo S a A fac pg (x :: xs) : ℝ) * (1440 - x.1) ≤
          ((1 - 2 * r) * A + Q) * (1440 - x.1) := by linarith
      have k4 := le_of_mul_le_mul_right k3 (show (0 : ℝ) < 1440 - x.1 by linarith)
      linarith
    · have h4 : (restLo S a A fac pg (x :: xs) : ℝ) ≤ restLo S a A fac (room S x.1 a x.2) xs := by
        simp only [restLo]
        rw [least_eq]
        exact_mod_cast min_le_right _ _
      have h5 := ih x.1 (room S x.1 a x.2) (by omega) p5
        (room_le hS ha p3 p4 hs0 hs (by linarith) ha0.le ha') r h3 h2
      exact (mul_le_mul_of_nonneg_left h4 (by linarith)).trans h5

/-- What the checker needs to know about the list of the tiny sizes. -/
def tinyListOK (x : ℕ × ℕ × ℕ × List (ℕ × ℕ)) : Prop :=
  0 < x.2.1 ∧ x.2.2.1 ≤ 1536 ∧ lastCut x.2.2.2 ≤ 1536 ∧ pointsOK x.2.1 x.2.1 x.2.2.2

/-! ## Small loads -/

/-- `1 - x² / 2 ≤ μ(x)`. -/
theorem mu_ge {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ mu x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, mu_zero]; norm_num
  · refine le_of_mul_le_mul_left ?_ h
    rw [mul_mu]
    have := mul_le_mul_of_nonneg_left (exp_neg_le_quadratic hx) (show 0 ≤ 2 + x by linarith)
    linarith

/-- **Lemma 8 of the written proof.** For total loads at most `1/8` the policy `(1, 1, 1, 1)` works for all medium
sizes. -/
theorem low_load {s m a : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m) (hsm : s + m ≤ 1 / 8) (ha : 1 / 3 < a) (ha2 : a ≤ 1 / 2) :
    SizeCovered s m 1 1 1 1 a 1 m := by
  obtain ⟨m1, m2, m3⟩ := mom_facts
  obtain ⟨e1, e2⟩ := exp_two_bounds
  set A := mu (3 * m) with hA
  set B := kap (3 * m) with hB
  have hA1 : A ≤ 1 := mu_le_one (by linarith)
  have hA0 : 92 / 100 ≤ A := by
    refine le_trans ?_ (mu_ge (by linarith))
    have : (3 * m) ^ 2 ≤ (3 / 8) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    linarith
  have hB0 : 13 / 16 ≤ B := by
    have := kap_sub_le le_rfl (show 0 ≤ 3 * m by linarith)
    rw [zero_add, kap_zero] at this
    linarith
  have hrA : rowA 1 s m a = A := by
    unfold rowA; rw [ite_eq_right (not_le.2 ha), ite_eq_left ha2]; ring
  have hrB : ∀ r, rowB 1 s m a r = if a ≤ r then B else 0 := fun r => by
    unfold rowB; rw [ite_eq_right (not_le.2 ha)]; simp only [ha2, true_and, one_mul]; rfl
  set ε := 1 / 2 - a with hε
  have hε0 : 0 ≤ ε := by linarith
  have hε1 : ε ≤ 1 / 6 := by linarith
  refine ⟨3 * ε * A, fun r hr0 hr => ?_, fun u hu0 _ hu2 => ?_⟩
  · rw [hrA, hrB]
    split_ifs with h
    · have h1 : 3 * ε * A ≤ 1 / 2 * 1 := mul_le_mul (by linarith) hA1 (by linarith) (by norm_num)
      have h2 : (1 - r) * (3 * ε * A) ≤ 1 * (1 / 2) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) zero_le_one
      have h3 := mul_nonneg (show 0 ≤ 1 - 2 * r by linarith) (show 0 ≤ A by linarith)
      linarith
    · have h1 : (1 - r) * (3 * ε) ≤ 1 - 2 * r := by
        have h2 := mul_nonneg (show 0 ≤ a - r by linarith [not_le.1 h]) (show 0 ≤ 2 - 3 * ε by linarith)
        have h3 := mul_nonneg hε0 (show 0 ≤ 1 / 6 - ε by linarith)
        have h4 : a = 1 / 2 - ε := by rw [hε]; ring
        rw [h4] at h2
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ A by linarith)
      linarith
  · rw [hrA, hrB, ite_eq_left ha2]
    have hb : 2 * a * 1 = 1 - 2 * ε := by rw [hε]; ring
    rw [hb]
    have hεA : 0 ≤ ε * A := mul_nonneg hε0 (by linarith)
    have h1 : 7 / 8 * (3 * (ε * A)) ≤ exitLow s m 1 1 A B (3 * ε * A) - u * B := by
      have h2 := mul_nonneg (show 0 ≤ 2 * (s + m) - u by linarith) (show 0 ≤ B by linarith)
      have h3 := mul_nonneg (show 0 ≤ 1 / 8 - s - m by linarith) hεA
      unfold exitLow
      linarith
    have h2 := mul_nonneg hε0 (show 0 ≤ mom1 by linarith)
    have h3 := mul_nonneg hu0 (show 0 ≤ mom1 - (1 - 2 * ε) * mom2 by linarith [mul_nonneg hε0 m1.le])
    have h4 : mom0 - mom1 ≤ mom0 - (1 - 2 * ε) * mom1 + u * (mom1 - (1 - 2 * ε) * mom2) := by linarith
    have h5 := mul_le_mul h1 h4 (by linarith) (le_trans (by linarith) h1)
    have h6 : A * (2 * ε) ≤ A * (1 - (1 - 2 * ε) + u * (1 - (1 - 2 * ε) / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hu0 (show 0 ≤ 1 / 2 + ε by linarith)]) (by linarith)
    have h7 := mul_le_mul_of_nonneg_left h6 (Real.exp_pos (-2)).le
    have h8 : 2 * mom0 ≤ A * (21 / 8 * (mom0 - mom1) + 2 * Real.exp (-2)) := by
      have h9 : 21 / 8 * (mom0 - mom1) + 2 * Real.exp (-2) = 21 / 32 + 85 / 32 * Real.exp (-2) := by
        unfold mom0 mom1; ring
      rw [h9]
      have h10 := mul_le_mul_of_nonneg_right hA0 (show 0 ≤ 21 / 32 + 85 / 32 * Real.exp (-2) by linarith)
      refine le_trans ?_ h10
      unfold mom0
      linarith
    have h9 := mul_le_mul_of_nonneg_left h8 hε0
    unfold focal
    linarith

end Cert

end AdaptiveTesting
