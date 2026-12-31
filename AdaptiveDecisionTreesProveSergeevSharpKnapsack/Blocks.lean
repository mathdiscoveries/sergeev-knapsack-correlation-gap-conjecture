/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Loads
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two blocks

This is Lemma 4 of the written proof, as lower bounds for the values of blocks with fixed gains `G i`. For a set `J` of
available items, the value `B J r` of a block with the remaining capacity `r` is at least the sum of
`G i * rowB l s m (a i) r` over `J` (`Game.block_rest`), and the value `B J 1` of a block with full capacity is at least
the sum of `G i * rowA v s m (a i)` over `J` (`Game.block_full`). Items of size at most `1/3`
are tiny, larger ones of size at most `1/2` are medium. The parameters `s` and `m` bound the total loads of the
tiny and of the medium items of `J`, and `l` and `v` are the probabilities of the two kinds of blocks that begin with
medium items.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset

/-! ## The bounds for one item -/

/-- The function `G(s, r, a)` of the written proof: the bound for a tiny item of size `a` in the capacity `r`. -/
def roomBound (s r a : ℝ) : ℝ := if a < r then ∫ t in (0 : ℝ)..1, Game.share r 0 s (r - a) t else 0

/-- The lower envelope of the heights `g`, `h` and `0` at `0`, `1` and `2`, evaluated at `d`. -/
def envelope (g h d : ℝ) : ℝ := g * (1 - d / 2) - max 0 (g / 2 - h) * min d (2 - d)

/-- The bound for an item of size `a` in a block with the remaining capacity `r`. -/
def rowB (l s m a r : ℝ) : ℝ :=
  if a ≤ 1 / 3 then (1 - l * (1 - Real.exp (-(3 * m)))) * roomBound s r a
  else if a ≤ 1 / 2 ∧ a ≤ r then l * kap (3 * m) else 0

/-- The bound for an item of size `a` in a block with full capacity. -/
def rowA (v s m a : ℝ) : ℝ :=
  if a ≤ 1 / 3 then (1 - v) * kap (3 / 2 * s) +
    v * envelope (roomBound s 1 a) (roomBound s (1 / 2) a) (3 * m * mu (3 * m))
  else if a ≤ 1 / 2 then
    (1 - v) * (max 0 ((4 * Real.exp (-(3 / 2 * s)) - 1) / 3) * kap (2 * m)) + v * mu (3 * m)
  else 0

theorem integral_exp_neg (x : ℝ) : ∫ t in (0 : ℝ)..1, Real.exp (-(x * t)) = kap x := by
  by_cases hx : x = 0
  · subst hx; simp [kap]
  · have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -(Real.exp (-(x * t)) / x)) (Real.exp (-(x * t))) t := fun t => by
      have h2 : HasDerivAt (fun t : ℝ => -(x * t)) (-x) t := by
        simpa using ((hasDerivAt_id' t).const_mul x).fun_neg
      refine (h2.exp.div_const x).fun_neg.congr_deriv ?_
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)
      ((by fun_prop : Continuous fun t : ℝ => Real.exp (-(x * t))).intervalIntegrable _ _), kap, ite_eq_right hx]
    simp
    ring

theorem roomBound_nonneg (s r a : ℝ) : 0 ≤ roomBound s r a := by
  unfold roomBound
  split_ifs
  · exact intervalIntegral.integral_nonneg zero_le_one fun t _ => le_max_left _ _
  · exact le_rfl

/-- The integrand of `roomBound`. -/
theorem share_room {s r a t : ℝ} (hr : 0 < r) (ha : a < r) :
    Game.share r 0 s (r - a) t = max 0 (1 - (1 - Real.exp (-(s * t / r))) / (1 - a / r)) := by
  have h1 : r - a ≠ 0 := (sub_pos.2 ha).ne'
  unfold Game.share
  congr 1
  field_simp
  ring

/-- `roomBound` grows with the capacity and decreases in the load and in the size. -/
theorem roomBound_mono {s s' r r' a a' : ℝ} (hs : 0 ≤ s') (hss : s' ≤ s) (hr : 0 < r) (hrr : r ≤ r') (ha : 0 ≤ a')
    (haa : a' ≤ a) : roomBound s r a ≤ roomBound s' r' a' := by
  by_cases h : a < r
  · have h' : a' < r' := haa.trans_lt (h.trans_le hrr)
    have hr' := hr.trans_le hrr
    rw [roomBound, roomBound, ite_eq_left h, ite_eq_left h']
    refine intervalIntegral.integral_mono_on zero_le_one ((Game.continuous_share _ _ _ _).intervalIntegrable _ _)
      ((Game.continuous_share _ _ _ _).intervalIntegrable _ _) fun t ht => ?_
    rw [share_room hr h, share_room hr' h']
    refine max_le_max le_rfl (sub_le_sub_left ?_ _)
    have h1 : s' * t / r' ≤ s * t / r :=
      div_le_div₀ (mul_nonneg (hs.trans hss) ht.1) (mul_le_mul_of_nonneg_right hss ht.1) hr hrr
    have h2 : a' / r' ≤ a / r := div_le_div₀ (ha.trans haa) haa hr hrr
    have h3 : 0 < 1 - a / r := by rw [sub_pos, div_lt_one hr]; exact h
    have h4 : Real.exp (-(s * t / r)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [div_nonneg (mul_nonneg (hs.trans hss) ht.1) hr.le])
    exact div_le_div₀ (by linarith) (by linarith [Real.exp_le_exp.2 (neg_le_neg h1)]) h3 (by linarith)
  · rw [roomBound, ite_eq_right h]
    exact roomBound_nonneg _ _ _

/-- A supporting affine minorant: an affine function below the heights `g`, `h` and `0` at `0`, `1` and `2` that attains the
envelope at the given `d`. The envelope itself need not be affine. -/
theorem exists_affine {g h d : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) :
    ∃ α β : ℝ, 0 ≤ β ∧ α ≤ g ∧ α - β ≤ h ∧ α ≤ 2 * β ∧ α - β * d = envelope g h d := by
  unfold envelope
  by_cases h1 : g / 2 ≤ h
  · refine ⟨g, g / 2, by linarith, le_rfl, by linarith, by linarith, ?_⟩
    rw [max_eq_left (by linarith)]
    ring
  · rw [max_eq_right (by linarith)]
    rcases le_total d 1 with h2 | h2
    · refine ⟨g, g - h, by linarith, le_rfl, by linarith, by linarith, ?_⟩
      rw [min_eq_left (by linarith)]
      ring
    · refine ⟨2 * h, h, hh, by linarith, by linarith, le_rfl, ?_⟩
      rw [min_eq_right (by linarith)]
      ring

namespace Game

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Game ι)

/-- The tiny items of `J`. -/
def tiny (J : Finset ι) : Finset ι := J.filter fun i => g.a i ≤ 1 / 3

/-- The medium items of `J`. -/
def medium (J : Finset ι) : Finset ι := J.filter fun i => 1 / 3 < g.a i ∧ g.a i ≤ 1 / 2

theorem disjoint_tiny_medium (J : Finset ι) : Disjoint (g.tiny J) (g.medium J) := by
  rw [Finset.disjoint_left]
  intro i h1 h2
  exact absurd (mem_filter.1 h1).2 (not_le.2 (mem_filter.1 h2).2.1)

theorem tiny_subset (J : Finset ι) : g.tiny J ⊆ J := filter_subset _ _

theorem medium_subset (J : Finset ι) : g.medium J ⊆ J := filter_subset _ _

theorem sum_p_medium {J : Finset ι} {m : ℝ} (h : ∑ i ∈ g.medium J, g.d i ≤ m) :
    ∑ i ∈ g.medium J, g.p i ≤ 3 * m := by
  refine le_trans (sum_le_sum fun i hi => ?_) (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left h (by norm_num))
  have h1 := (mem_filter.1 hi).2.1
  have h2 := g.load i
  have h3 := mul_le_mul_of_nonneg_right h1.le (g.p_pos i).le
  linarith

/-- The tiny items alone, when nothing of the capacity `r` has been consumed. -/
theorem tiny_block {J : Finset ι} {s : ℝ} (r : ℝ) (hs : ∑ i ∈ g.tiny J, g.d i ≤ s) :
    ∑ i ∈ g.tiny J, g.G i * roomBound s r (g.a i) ≤ g.B (g.tiny J) r := by
  by_cases hr : 0 < r
  · set I := (g.tiny J).filter fun i => g.a i < r with hI
    have hsub : I ⊆ g.tiny J := filter_subset _ _
    have h1 := g.floor_avg (I := I) (X := ∅) (disjoint_empty_right _) hr le_rfl hr.le (r := r) (s := s)
      (κ := fun i => r - g.a i) (fun i hi => by
        have h2 := (mem_filter.1 hi).2
        have h3 := (mem_filter.1 (hsub hi)).2
        have h4 := g.a_pos i
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩)
      ((sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (g.d_pos i).le).trans hs)
    have h2 : ∑ i ∈ g.tiny J, g.G i * roomBound s r (g.a i) =
        ∑ i ∈ I, g.G i * ∫ t in (0 : ℝ)..1, share r 0 s (r - g.a i) t := by
      rw [hI, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      unfold roomBound
      split_ifs <;> simp
    have hs0 : 0 ≤ s := (sum_nonneg fun i _ => (g.d_pos i).le).trans hs
    have h3 := g.floorValue_nonneg ∅ r (m := r - (r - 0) * Real.exp (-(s / r))) (by
      have h4 : Real.exp (-(s / r)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [div_nonneg hs0 hr.le])
      have := mul_le_mul_of_nonneg_left h4 hr.le
      linarith)
    have h4 := g.floorValue_le (g.mem_lawValues_zero (I ∪ ∅) r le_rfl)
    have h5 := g.B_mono r (show I ∪ ∅ ⊆ g.tiny J by rw [union_empty]; exact hsub)
    rw [h2]
    linarith
  · have h1 : ∀ i ∈ g.tiny J, g.G i * roomBound s r (g.a i) = 0 := fun i _ => by
      rw [roomBound, ite_eq_right (by have := g.a_pos i; linarith), mul_zero]
    rw [sum_congr rfl h1, sum_const_zero]
    exact g.B_nonneg _ _

theorem sum_split (J : Finset ι) (f : ι → ℝ → ℝ) (t u : ℝ → ℝ)
    (h : ∀ i a, f i a = if a ≤ 1 / 3 then g.G i * t a else if a ≤ 1 / 2 then g.G i * u a else 0) :
    ∑ i ∈ J, f i (g.a i) = ∑ i ∈ g.tiny J, g.G i * t (g.a i) + ∑ i ∈ g.medium J, g.G i * u (g.a i) := by
  unfold tiny medium
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [h]
  by_cases h1 : g.a i ≤ 1 / 3
  · simp [h1, not_lt.2 h1, -one_div]
  · by_cases h2 : g.a i ≤ 1 / 2
    · simp [h1, h2, not_le.1 h1, -one_div]
    · simp [h1, h2, -one_div]

/-- **The block in the remaining capacity `r`.** -/
theorem block_rest {J : Finset ι} {l s m r : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hs : ∑ i ∈ g.tiny J, g.d i ≤ s)
    (hm : ∑ i ∈ g.medium J, g.d i ≤ m) :
    ∑ i ∈ J, g.G i * rowB l s m (g.a i) r ≤ g.B J r := by
  have hY := g.tiny_block r hs
  set Y := ∑ i ∈ g.tiny J, g.G i * roomBound s r (g.a i) with hYd
  have hY0 : 0 ≤ Y := sum_nonneg fun i _ => mul_nonneg (g.G_nonneg i) (roomBound_nonneg _ _ _)
  set F := (g.medium J).filter fun i => g.a i ≤ r with hF
  have hFm : F ⊆ g.medium J := filter_subset _ _
  have h1 := g.one_success (J := J) (F := F) (r := r) (lam := 3 * m) (y := Y) (hFm.trans (g.medium_subset J))
    (fun i hi => ⟨(mem_filter.1 (hFm hi)).2.1, (mem_filter.1 (hFm hi)).2.2, (mem_filter.1 hi).2⟩)
    ((sum_le_sum_of_subset_of_nonneg hFm fun i _ _ => (g.p_pos i).le).trans (g.sum_p_medium hm)) hY0
    (hY.trans (g.B_mono r fun i hi => mem_sdiff.2 ⟨g.tiny_subset J hi, fun h =>
      (Finset.disjoint_left.1 (g.disjoint_tiny_medium J)) hi (hFm h)⟩))
  have h2 : Y ≤ g.B J r := hY.trans (g.B_mono r (g.tiny_subset J))
  have h3 := mul_le_mul_of_nonneg_left h1 hl0
  have h4 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 hl1)
  have h5 := g.sum_split J (fun i a => g.G i * rowB l s m a r)
    (fun a => (1 - l * (1 - Real.exp (-(3 * m)))) * roomBound s r a)
    (fun a => if a ≤ r then l * kap (3 * m) else 0) (fun i a => by
      unfold rowB
      by_cases h1 : a ≤ 1 / 3 <;> by_cases h2 : a ≤ 1 / 2 <;> by_cases h3 : a ≤ r <;> simp [h1, h2, h3, -one_div])
  have h6 : ∑ i ∈ g.tiny J, g.G i * ((1 - l * (1 - Real.exp (-(3 * m)))) * roomBound s r (g.a i)) =
      (1 - l * (1 - Real.exp (-(3 * m)))) * Y := by
    rw [hYd, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have h7 : ∑ i ∈ g.medium J, g.G i * (if g.a i ≤ r then l * kap (3 * m) else 0) =
      l * (kap (3 * m) * ∑ i ∈ F, g.G i) := by
    rw [hF, sum_filter, mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by split_ifs <;> ring
  rw [h5, h6, h7]
  linarith

/-- The first kind of block with full capacity: the tiny items up to the consumption `2/3`, then the medium items up
to the consumption `1/2`. -/
theorem block_full_loads {J : Finset ι} {s m : ℝ} (hs : ∑ i ∈ g.tiny J, g.d i ≤ s)
    (hm : ∑ i ∈ g.medium J, g.d i ≤ m) :
    kap (3 / 2 * s) * ∑ i ∈ g.tiny J, g.G i +
      max 0 ((4 * Real.exp (-(3 / 2 * s)) - 1) / 3) * kap (2 * m) * ∑ i ∈ g.medium J, g.G i ≤ g.B J 1 := by
  have hs0 : 0 ≤ s := (sum_nonneg fun i _ => (g.d_pos i).le).trans hs
  set E := Real.exp (-(3 / 2 * s)) with hE
  have hE1 : E ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h1 := g.floor_avg (g.disjoint_tiny_medium J) (show (0 : ℝ) < 2 / 3 by norm_num) le_rfl
    (by norm_num) (r := 1) (s := s) (κ := fun _ => 2 / 3) (fun i hi => by
      have h3 := (mem_filter.1 hi).2
      exact ⟨by linarith, by norm_num, le_rfl, by linarith⟩) hs
  have e1 : Real.exp (-(s / (2 / 3))) = E := by rw [hE]; congr 1; ring
  have i1 : ∫ t in (0 : ℝ)..1, share (2 / 3) 0 s (2 / 3) t = kap (3 / 2 * s) := by
    rw [← integral_exp_neg]
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold share
    rw [show -(s * t / (2 / 3)) = -(3 / 2 * s * t) by ring,
      show ((2 / 3 - 0) * Real.exp (-(3 / 2 * s * t)) - (2 / 3 - 2 / 3)) / (2 / 3) = Real.exp (-(3 / 2 * s * t)) by ring]
    exact max_eq_right (Real.exp_pos _).le
  rw [i1, e1, ← sum_mul] at h1
  have h2 := g.floorValue_le (g.mem_lawValues_zero (g.tiny J ∪ g.medium J) 1 le_rfl)
  have h3 := g.B_mono 1 (union_subset (g.tiny_subset J) (g.medium_subset J))
  have hU0 : 0 ≤ 2 / 3 - (2 / 3 - 0) * E := by linarith
  by_cases hU : 2 / 3 - (2 / 3 - 0) * E ≤ 1 / 2
  · have h4 := g.floor_avg (I := g.medium J) (X := ∅) (disjoint_empty_right _) (show (0 : ℝ) < 1 / 2 by norm_num)
      hU0 hU (r := 1) (s := m) (κ := fun _ => 1 / 2) (fun i hi => by
        have h3 := (mem_filter.1 hi).2.2
        exact ⟨by linarith, by norm_num, le_rfl, by linarith⟩) hm
    have hm0 : 0 ≤ m := (sum_nonneg fun i _ => (g.d_pos i).le).trans hm
    have i2 : ∫ t in (0 : ℝ)..1, share (1 / 2) (2 / 3 - (2 / 3 - 0) * E) m (1 / 2) t =
        (4 * E - 1) / 3 * kap (2 * m) := by
      rw [← integral_exp_neg, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      unfold share
      rw [show -(m * t / (1 / 2)) = -(2 * m * t) by ring]
      rw [max_eq_right]
      · ring
      · refine div_nonneg ?_ (by norm_num)
        have := mul_nonneg (sub_nonneg.2 hU) (Real.exp_pos (-(2 * m * t))).le
        linarith
    rw [i2, ← sum_mul, union_empty] at h4
    have h5 := g.floorValue_nonneg ∅ 1 (m := 1 / 2 - (1 / 2 - (2 / 3 - (2 / 3 - 0) * E)) * Real.exp (-(m / (1 / 2)))) (by
      have h6 : Real.exp (-(m / (1 / 2))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have := mul_le_mul_of_nonneg_left h6 (sub_nonneg.2 hU)
      linarith)
    rw [max_eq_right (by linarith)]
    linarith
  · have h5 := g.floorValue_nonneg (g.medium J) 1 hU0
    rw [max_eq_left (by linarith)]
    linarith

/-- The second kind of block with full capacity: the medium items until the second success, then the tiny items in the
capacity that is left. -/
theorem block_full_two {J : Finset ι} {s m : ℝ} (hs : ∑ i ∈ g.tiny J, g.d i ≤ s)
    (hm : ∑ i ∈ g.medium J, g.d i ≤ m) :
    ∑ i ∈ g.tiny J, g.G i * envelope (roomBound s 1 (g.a i)) (roomBound s (1 / 2) (g.a i)) (3 * m * mu (3 * m)) +
      mu (3 * m) * ∑ i ∈ g.medium J, g.G i ≤ g.B J 1 := by
  choose α β hβ hα h1 h2 henv using fun i => exists_affine (d := 3 * m * mu (3 * m))
    (roomBound_nonneg s 1 (g.a i)) (roomBound_nonneg s (1 / 2) (g.a i))
  have hsub : g.tiny J ⊆ J \ g.medium J := fun i hi => mem_sdiff.2 ⟨g.tiny_subset J hi, fun h =>
    (Finset.disjoint_left.1 (g.disjoint_tiny_medium J)) hi h⟩
  have h3 := g.two_successes (J := J) (F := g.medium J) (lam := 3 * m) (α := ∑ i ∈ g.tiny J, g.G i * α i)
    (β := ∑ i ∈ g.tiny J, g.G i * β i) (g.medium_subset J) (fun i hi => (mem_filter.1 hi).2) (g.sum_p_medium hm)
    (sum_nonneg fun i _ => mul_nonneg (g.G_nonneg i) (hβ i))
    ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hα i) (g.G_nonneg i)).trans
      ((g.tiny_block 1 hs).trans (g.B_mono 1 hsub)))
    (by
      rw [← sum_sub_distrib]
      refine (sum_le_sum fun i _ => ?_).trans ((g.tiny_block (1 / 2) hs).trans (g.B_mono _ hsub))
      have := mul_le_mul_of_nonneg_left (h1 i) (g.G_nonneg i)
      linarith)
    (by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      have := mul_le_mul_of_nonneg_left (h2 i) (g.G_nonneg i)
      linarith)
  refine le_trans (le_of_eq ?_) h3
  rw [add_comm, sum_mul, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [← henv]
  ring

/-- **The block with full capacity.** -/
theorem block_full {J : Finset ι} {v s m : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hs : ∑ i ∈ g.tiny J, g.d i ≤ s)
    (hm : ∑ i ∈ g.medium J, g.d i ≤ m) :
    ∑ i ∈ J, g.G i * rowA v s m (g.a i) ≤ g.B J 1 := by
  have h1 := mul_le_mul_of_nonneg_left (g.block_full_loads hs hm) (sub_nonneg.2 hv1)
  have h2 := mul_le_mul_of_nonneg_left (g.block_full_two hs hm) hv0
  have h3 := g.sum_split J (fun i a => g.G i * rowA v s m a)
    (fun a => (1 - v) * kap (3 / 2 * s) +
      v * envelope (roomBound s 1 a) (roomBound s (1 / 2) a) (3 * m * mu (3 * m)))
    (fun _ => (1 - v) * (max 0 ((4 * Real.exp (-(3 / 2 * s)) - 1) / 3) * kap (2 * m)) + v * mu (3 * m))
    (fun i a => by
      unfold rowA
      split_ifs <;> simp)
  rw [h3]
  simp only [mul_add, sum_add_distrib, ← sum_mul] at h1 h2 ⊢
  have h4 : ∑ i ∈ g.tiny J, g.G i * (v * envelope (roomBound s 1 (g.a i)) (roomBound s (1 / 2) (g.a i))
      (3 * m * mu (3 * m))) = v * ∑ i ∈ g.tiny J, g.G i * envelope (roomBound s 1 (g.a i))
        (roomBound s (1 / 2) (g.a i)) (3 * m * mu (3 * m)) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [h4]
  linarith

end Game

end AdaptiveTesting
