/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.CertificateSound
import AdaptiveDecisionTreesProveSergeevSharpKnapsack.CoverDataA
import AdaptiveDecisionTreesProveSergeevSharpKnapsack.CoverDataB
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One policy for each pair of loads

This is Lemma 9 of the written proof: `covered` says that `Covered s m` holds for all loads `s, m ≥ 0` with
`s + m ≤ 1`. The cover differs from the one in the written proof. It has fewer and coarser cells, and the kernel of
Lean checks all of them.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

namespace Cert

theorem medium_linked : linked 480 mediumSizes 720 := by
  simp [mediumSizes, linked]

theorem tiny_linked : linked 0 (tinySizes.map fun x => (x.1, x.2.1)) 480 := by
  simp [tinySizes, linked]

theorem tiny_lists : ∀ x ∈ tinySizes, tinyListOK x := by
  simp [tinySizes, tinyListOK, pointsOK, lastCut]

/-- One cell. -/
theorem cellOK_spec {I J S M l v y w : ℕ} (h : cellOK I J S M l v y w = true) (hS : 1 ≤ S) (hM : 1 ≤ M)
    (hS1 : S ≤ 128) (hM1 : M ≤ 128) (hIJ : I + J ≤ 128) {s m : ℝ} (hs0 : 0 ≤ s) (hm0 : 0 ≤ m) (hsm : s + m ≤ 1)
    (hIs : I ≤ s * 128) (hsS : s * 128 ≤ S) (hJm : J ≤ m * 128) (hmM : m * 128 ≤ M) : Covered s m := by
  have hU := unit_pos
  simp only [cellOK, Bool.and_eq_true] at h
  obtain ⟨⟨hl, hv, hy, hw⟩, hmed, htiny⟩ := h
  replace hl := Nat.le_of_ble_eq_true hl
  replace hv := Nat.le_of_ble_eq_true hv
  replace hy := Nat.le_of_ble_eq_true hy
  replace hw := Nat.le_of_ble_eq_true hw
  have hl' : (l : ℝ) ≤ 16 := by exact_mod_cast hl
  have hv' : (v : ℝ) ≤ 16 := by exact_mod_cast hv
  have hy' : (y : ℝ) ≤ 16 := by exact_mod_cast hy
  have hw' : (w : ℝ) ≤ 16 := by exact_mod_cast hw
  have fr : ∀ k : ℕ, (k : ℝ) ≤ 16 → 0 ≤ (k : ℝ) / 16 ∧ (k : ℝ) / 16 ≤ 1 := fun k hk =>
    ⟨by positivity, by linarith⟩
  -- the bounds that do not depend on the size
  have b1 := kapLo_le (k := 6 * S) (by omega) (by omega) (x := 3 / 2 * s) (by linarith) (by push_cast; linarith)
  have b2 := kapLo_le (k := 8 * M) (by omega) (by omega) (x := 2 * m) (by linarith) (by push_cast; linarith)
  have b3 := kapLo_le (k := 12 * M) (by omega) (by omega) (x := 3 * m) (by linarith) (by push_cast; linarith)
  have b4 := muLo_le (k := 12 * M) (by omega) (by omega) (x := 3 * m) (by linarith) (by push_cast; linarith)
  have b5 := expLo_le (k := 6 * S) (by omega) (x := 3 / 2 * s) (by push_cast; linarith)
  have b6 := expLo_le (k := 12 * M) (by omega) (x := 3 * m) (by push_cast; linarith)
  obtain ⟨b7, b8⟩ := le_countHi (k := 12 * M) (by omega) (x := 3 * m) (by linarith) (by push_cast; linarith)
  refine ⟨l / 16, v / 16, y / 16, w / 16, fr l hl', fr v hv', fr y hy', fr w hw', fun a ha0 ha1 => ?_,
    fun a ha0 ha1 => ?_⟩
  · -- tiny items
    obtain ⟨x', hx', hxa, hxb, hxc, hxd⟩ := linked_spec _ _ _ (a * 1440) tiny_linked (by push_cast; linarith)
      (by push_cast; linarith)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
    obtain ⟨p1, p2, p3, p4⟩ := tiny_lists x hx
    have hsize := tinyOK_spec _ htiny x hx
    obtain ⟨a0, a1, z1, pts⟩ := x
    dsimp only at hxa hxb hxc hxd p1 p2 p3 p4 hsize
    set A := tinyA S v (kapLo (6 * S)) (countHi (12 * M)) a1 z1 (lastCut pts) with hA
    set fac := (16 * unit - l * (unit - expLo (12 * M))) / 16 with hfac
    have hrow : rowA (v / 16) s m a = (1 - v / 16) * kap (3 / 2 * s) +
        v / 16 * envelope (roomBound s 1 a) (roomBound s (1 / 2) a) (3 * m * mu (3 * m)) := by
      unfold rowA; rw [ite_eq_left ha1]
    have hrowB : ∀ r, rowB (l / 16) s m a r = (1 - l / 16 * (1 - Real.exp (-(3 * m)))) * roomBound s r a := fun r => by
      unfold rowB; rw [ite_eq_left ha1]
    have g1 := room_le hS p1 (show a1 < 1440 by omega) p2 hs0 hsS (r' := 1) (by norm_num) ha0.le hxb
    have g2 := room_le hS p1 (show a1 < 720 by omega) p3 hs0 hsS (r' := 1 / 2) (by norm_num) ha0.le hxb
    have hAle : (A : ℝ) ≤ rowA (v / 16) s m a * unit := by
      have h1 := envLo_le g1 g2 (mul_mu_mem (show 0 ≤ 3 * m by linarith)).1 b7 b8
      rw [hrow, hA, tinyA]
      refine (div_cast_le _ _).trans ?_
      rw [div_le_iff₀ (by norm_num)]
      push_cast [Nat.cast_sub hv]
      have h2 := mul_le_mul_of_nonneg_left b1 (sub_nonneg.2 hv')
      have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) v)
      linarith
    set f := 1 - l / 16 * (1 - Real.exp (-(3 * m))) with hf
    have hf0 : 0 ≤ f := tiny_factor_nonneg (fr l hl').2 hm0
    have hfacle : (fac : ℝ) ≤ f * unit := by
      rw [hfac]
      refine (div_cast_le _ _).trans ?_
      rw [div_le_iff₀ (by norm_num)]
      refine sub_cast_le ?_ (mul_nonneg (mul_nonneg hf0 hU.le) (by norm_num))
      have h1 := mul_le_mul_of_nonneg_left ((sub_le_sub_left b6 (unit : ℝ)).trans (le_sub_cast _ _))
        (Nat.cast_nonneg (α := ℝ) l)
      push_cast
      rw [hf]
      linarith
    have hBle : ((fac * room S 720 a1 (lastCut pts) / unit : ℕ) : ℝ) ≤ rowB (l / 16) s m a (1 / 2) * unit := by
      rw [hrowB]
      refine (div_cast_le _ _).trans ?_
      rw [div_le_iff₀ hU]
      have := mul_le_mul hfacle g2 (Nat.cast_nonneg _) (mul_nonneg hf0 hU.le)
      push_cast
      linarith
    set W := least ((1440 - 2 * a1) * A / (1440 - a1)) (restLo S a1 A fac 0 pts) with hW
    set B := fac * room S 720 a1 (lastCut pts) / unit with hB
    have ha1' : (a1 : ℝ) ≤ 480 := by exact_mod_cast hxd
    have hfirst : (W : ℝ) * (1440 - a1) ≤ (1440 - 2 * a1) * A := by
      have h2 : (W : ℝ) ≤ ((1440 - 2 * a1) * A / (1440 - a1) : ℕ) := by
        rw [hW, least_eq]; exact_mod_cast min_le_left _ _
      have h3 := h2.trans (div_cast_le _ _)
      rw [le_div_iff₀ (by rw [Nat.cast_sub (by omega)]; push_cast; linarith)] at h3
      push_cast [Nat.cast_sub (show 2 * a1 ≤ 1440 by omega), Nat.cast_sub (show a1 ≤ 1440 by omega)] at h3
      exact h3
    have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
    have hWA : W ≤ 2 * A := by
      have h1 : (W : ℝ) ≤ A := by
        refine le_of_mul_le_mul_right (hfirst.trans ?_) (show (0 : ℝ) < 1440 - a1 by linarith)
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a1) hA0]
      have h2 : W ≤ A := by exact_mod_cast h1
      omega
    refine ⟨((least W (2 * B) : ℕ) : ℝ) / unit, fun r hr0 hr => ?_, fun u hu0 hu1 hu2 => ?_⟩
    · have h1 : ((least W (2 * B) : ℕ) : ℝ) ≤ W := by rw [least_eq]; exact_mod_cast min_le_left _ _
      have h2 : (1 - r) * (W : ℝ) ≤ (1 - 2 * r) * A + f * roomBound s r a * unit := by
        rcases le_total (r * 1440) a1 with h3 | h3
        · have k1 := mul_le_mul_of_nonneg_left hfirst (show 0 ≤ 1 - r by linarith)
          have k2 := mul_nonneg (sub_nonneg.2 h3) hA0
          have k3 : (1 - r) * (W : ℝ) * (1440 - a1) ≤ (1 - 2 * r) * A * (1440 - a1) := by linarith
          have k4 := le_of_mul_le_mul_right k3 (show (0 : ℝ) < 1440 - a1 by linarith)
          have k5 := mul_nonneg (mul_nonneg hf0 (roomBound_nonneg s r a)) hU.le
          linarith
        · have k1 := restLo_spec (A := A) hS p1 hs0 hsS ha0 hxb hf0 hfacle pts a1 0 p1 p4
            (by rw [Nat.cast_zero]; exact mul_nonneg (roomBound_nonneg _ _ _) hU.le) r h3 hr
          have k2 : (W : ℝ) ≤ restLo S a1 A fac 0 pts := by rw [hW, least_eq]; exact_mod_cast min_le_right _ _
          exact (mul_le_mul_of_nonneg_left k2 (by linarith)).trans k1
      have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - r by linarith)
      have h4 := mul_le_mul_of_nonneg_left hAle (show 0 ≤ 1 - 2 * r by linarith)
      rw [← mul_div_assoc, div_le_iff₀ hU, hrowB]
      linarith
    · exact sizeOK_spec hsize hy hw hy hxc (by omega) hIJ hWA hs0 hm0 hIs hJm hsm hsS
        (by linarith [mul_nonneg hm0 (Nat.cast_nonneg (α := ℝ) w)]) hxa hxb hAle hBle hu0 hu1 hu2
  · -- medium items
    have hrow : rowA (v / 16) s m a = (1 - v / 16) * (max 0 ((4 * Real.exp (-(3 / 2 * s)) - 1) / 3) * kap (2 * m)) +
        v / 16 * mu (3 * m) := by
      unfold rowA; rw [ite_eq_right (not_le.2 ha0), ite_eq_left ha1]
    have hrowB : ∀ r, rowB (l / 16) s m a r = if a ≤ r then l / 16 * kap (3 * m) else 0 := fun r => by
      unfold rowB; rw [ite_eq_right (not_le.2 ha0)]; simp only [ha1, true_and]
    by_cases hlow : S + M ≤ 16
    · rw [Nat.ble_eq_true_of_le hlow, Bool.cond_true] at hmed
      simp only [Bool.and_eq_true, Nat.beq_eq] at hmed
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hmed
      have h1 : (S : ℝ) + M ≤ 16 := by exact_mod_cast hlow
      have h2 := low_load hs0 hm0 (by linarith) ha0 ha1
      have h3 : ((16 : ℕ) : ℝ) / 16 = 1 := by norm_num
      rw [h3]
      exact h2
    · have hlow' : Nat.ble (S + M) 16 = false := by
        rw [Bool.eq_false_iff]; exact fun hh => hlow (Nat.le_of_ble_eq_true hh)
      rw [hlow', Bool.cond_false] at hmed
      obtain ⟨x, hx, hxa, hxb, hxc, hxd⟩ := linked_spec _ _ _ (a * 1440) medium_linked (by push_cast; linarith)
        (by push_cast; linarith)
      have hsize := mediumOK_spec _ hmed x hx
      obtain ⟨a0, a1⟩ := x
      dsimp only at hxa hxb hxc hxd hsize
      set A := ((16 - v) * ((4 * expLo (6 * S) - unit) / 3 * kapLo (8 * M) / unit) + v * muLo (12 * M)) / 16 with hA
      set B := l * kapLo (12 * M) / 16 with hB
      have hAle : (A : ℝ) ≤ rowA (v / 16) s m a * unit := by
        set E := max 0 ((4 * Real.exp (-(3 / 2 * s)) - 1) / 3) with hE
        have hE0 : 0 ≤ E := le_max_left _ _
        have h1 : (((4 * expLo (6 * S) - unit) / 3 : ℕ) : ℝ) ≤ E * unit := by
          refine (div_cast_le _ _).trans ?_
          rw [div_le_iff₀ (by norm_num)]
          refine sub_cast_le ?_ (mul_nonneg (mul_nonneg hE0 hU.le) (by norm_num))
          have h2 := mul_le_mul_of_nonneg_right (le_max_right 0 ((4 * Real.exp (-(3 / 2 * s)) - 1) / 3)) hU.le
          rw [← hE] at h2
          push_cast
          linarith
        have h2 : (((4 * expLo (6 * S) - unit) / 3 * kapLo (8 * M) / unit : ℕ) : ℝ) ≤ E * kap (2 * m) * unit := by
          refine (div_cast_le _ _).trans ?_
          rw [div_le_iff₀ hU]
          have := mul_le_mul h1 b2 (Nat.cast_nonneg _) (mul_nonneg hE0 hU.le)
          push_cast at this ⊢
          linarith
        rw [hrow, hA]
        refine (div_cast_le _ _).trans ?_
        rw [div_le_iff₀ (by norm_num)]
        have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hv')
        have h4 := mul_le_mul_of_nonneg_left b4 (Nat.cast_nonneg (α := ℝ) v)
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hv]
        push_cast at h3 h4 ⊢
        linarith
      have hBle' : (B : ℝ) ≤ l / 16 * kap (3 * m) * unit := by
        rw [hB]
        refine (div_cast_le _ _).trans ?_
        rw [div_le_iff₀ (by norm_num)]
        have := mul_le_mul_of_nonneg_left b3 (Nat.cast_nonneg (α := ℝ) l)
        push_cast
        linarith
      have hBle : (B : ℝ) ≤ rowB (l / 16) s m a (1 / 2) * unit := by
        rw [hrowB, ite_eq_left ha1]; exact hBle'
      have ha1' : (a1 : ℝ) ≤ 720 := by exact_mod_cast hxd
      have hWA : (1440 - 2 * a1) * A / (1440 - a1) ≤ 2 * A := by
        refine Nat.div_le_of_le_mul ?_
        have h1 : 1440 - 2 * a1 ≤ (1440 - a1) * 2 := by omega
        calc (1440 - 2 * a1) * A ≤ (1440 - a1) * 2 * A := Nat.mul_le_mul_right A h1
          _ = (1440 - a1) * (2 * A) := Nat.mul_assoc _ _ _
      refine ⟨((least ((1440 - 2 * a1) * A / (1440 - a1)) (2 * B) : ℕ) : ℝ) / unit, fun r hr0 hr => ?_,
        fun u hu0 hu1 hu2 => ?_⟩
      · rw [hrowB]
        exact medium_rest hxd hxb ((div_le_iff₀ hU).2 hAle) ((div_le_iff₀ hU).2 hBle') hr0 hr
      · exact sizeOK_spec hsize hy hw hw hxc hxd hIJ hWA hs0 hm0 hIs hJm hsm hmM
          (by linarith [mul_nonneg hs0 (Nat.cast_nonneg (α := ℝ) y)]) hxa hxb hAle hBle hu0 hu1 hu2

/-- A cell with its tree of subdivisions. -/
theorem coverOK_spec : ∀ (t : Cover) (k I J : ℕ), coverOK t k I J = true → I + J < 128 → I + 2 ^ k ≤ 128 →
    J + 2 ^ k ≤ 128 → ∀ s m : ℝ, 0 ≤ s → 0 ≤ m → s + m ≤ 1 → I ≤ s * 128 → s * 128 ≤ I + 2 ^ k → J ≤ m * 128 →
      m * 128 ≤ J + 2 ^ k → Covered s m := by
  intro t
  induction t with
  | leaf l v y w =>
    intro k I J h h1 h2 h3 s m hs hm hsm a1 a2 a3 a4
    have hp : 0 < 2 ^ k := by positivity
    simp only [coverOK, Bool.or_eq_true] at h
    rcases h with h | h
    · exact absurd (Nat.le_of_ble_eq_true h) (by omega)
    · exact cellOK_spec h (by omega) (by omega) h2 h3 h1.le hs hm hsm a1 (by push_cast; exact a2) a3
        (by push_cast; exact a4)
  | split a b c d iha ihb ihc ihd =>
    intro k I J h h1 h2 h3 s m hs hm hsm a1 a2 a3 a4
    simp only [coverOK, Bool.and_eq_true] at h
    obtain ⟨ha, hb, hc, hd⟩ := h
    cases k with
    | zero => exact iha 0 I J ha h1 h2 h3 s m hs hm hsm a1 a2 a3 a4
    | succ k =>
      rw [Nat.add_sub_cancel] at ha hb hc hd
      have e : (2 : ℕ) ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      have e' : (2 : ℝ) ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
      rw [e] at h2 h3
      rw [e'] at a2 a4
      have out : ∀ {I' J' : ℕ}, (I' : ℝ) + J' < (s + m) * 128 → I' + J' < 128 := fun {I' J'} h => by
        have : (I' : ℝ) + J' < 128 := by linarith
        exact_mod_cast this
      rcases le_or_gt (s * 128) (I + 2 ^ k) with g1 | g1 <;> rcases le_or_gt (m * 128) (J + 2 ^ k) with g2 | g2
      · exact iha k I J ha h1 (by omega) (by omega) s m hs hm hsm a1 g1 a3 g2
      · exact ihb k I (J + 2 ^ k) hb (out (by push_cast; linarith)) (by omega) (by omega) s m hs hm hsm a1 g1
          (by push_cast; exact g2.le) (by push_cast; linarith)
      · exact ihc k (I + 2 ^ k) J hc (out (by push_cast; linarith)) (by omega) (by omega) s m hs hm hsm
          (by push_cast; exact g1.le) (by push_cast; linarith) a3 g2
      · exact ihd k (I + 2 ^ k) (J + 2 ^ k) hd (out (by push_cast; linarith)) (by omega) (by omega) s m hs hm hsm
          (by push_cast; exact g1.le) (by push_cast; linarith) (by push_cast; exact g2.le) (by push_cast; linarith)

theorem split_ok {a b c d : Cover} {k I J : ℕ} (ha : coverOK a k I J = true) (hb : coverOK b k I (J + 2 ^ k) = true)
    (hc : coverOK c k (I + 2 ^ k) J = true) (hd : coverOK d k (I + 2 ^ k) (J + 2 ^ k) = true) :
    coverOK (.split a b c d) (k + 1) I J = true := by
  simp only [coverOK, Nat.add_sub_cancel, ha, hb, hc, hd, Bool.and_self]

theorem out_ok {k I J : ℕ} (h : 128 ≤ I + J) : coverOK (.leaf 0 0 0 0) k I J = true := by
  simp only [coverOK, Nat.ble_eq_true_of_le h, Bool.true_or]

/-- The whole triangle. -/
theorem triangle_ok : ∃ t, coverOK t 7 0 0 = true := by
  have h00 := split_ok (k := 5) (I := 0) (J := 0) cover00_ok cover01_ok cover10_ok cover11_ok
  have h01 := split_ok (k := 5) (I := 0) (J := 64) cover02_ok cover03_ok cover12_ok (out_ok (by norm_num))
  have h10 := split_ok (k := 5) (I := 64) (J := 0) cover20_ok cover21_ok cover30_ok (out_ok (by norm_num))
  exact ⟨_, split_ok (k := 6) (I := 0) (J := 0) h00 h01 h10 (out_ok (k := 6) (by norm_num))⟩

end Cert

/-- **Lemma 9 of the written proof.** For all loads `s` and `m` of the tiny and of the medium items there is one policy
that works for all sizes. -/
theorem covered (s m : ℝ) (hs : 0 ≤ s) (hm : 0 ≤ m) (hsm : s + m ≤ 1) : Covered s m := by
  obtain ⟨t, ht⟩ := Cert.triangle_ok
  exact Cert.coverOK_spec t 7 0 0 ht (by norm_num) (by norm_num) (by norm_num) s m hs hm hsm (by push_cast; linarith)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)

end AdaptiveTesting
