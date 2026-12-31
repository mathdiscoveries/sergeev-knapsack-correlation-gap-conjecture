/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The functions `κ` and `μ`

`κ(x) = (1 - e^(-x)) / x` and `μ(x) = (2 - (2 + x) e^(-x)) / x` are the averages over `t ∈ [0, 1]` of
the probabilities `e^(-x t)` that a Poisson process has no point before `t`, and `(1 + x t) e^(-x t)`
that it has at most one point before `t`. Both functions appear when features are tested in the
order of decreasing density.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

/-- `κ(x) = (1 - e^(-x)) / x`, and `κ(0) = 1`. -/
def kap (x : ℝ) : ℝ := if x = 0 then 1 else (1 - Real.exp (-x)) / x

/-- `μ(x) = (2 - (2 + x) e^(-x)) / x`, and `μ(0) = 1`. -/
def mu (x : ℝ) : ℝ := if x = 0 then 1 else (2 - (2 + x) * Real.exp (-x)) / x

theorem kap_zero : kap 0 = 1 := by simp [kap]

theorem mu_zero : mu 0 = 1 := by simp [mu]

theorem mul_kap (x : ℝ) : x * kap x = 1 - Real.exp (-x) := by
  unfold kap
  split_ifs with h
  · simp [h]
  · field_simp

theorem mul_mu (x : ℝ) : x * mu x = 2 - (2 + x) * Real.exp (-x) := by
  unfold mu
  split_ifs with h
  · simp [h]
  · field_simp

theorem exp_neg_facts {x : ℝ} (hx : 0 ≤ x) :
    0 < Real.exp (-x) ∧ Real.exp (-x) ≤ 1 ∧ 1 - x ≤ Real.exp (-x) ∧
      (1 + x) * Real.exp (-x) ≤ 1 := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (by linarith), by
    linarith [Real.add_one_le_exp (-x)], ?_⟩
  have h1 := Real.add_one_le_exp x
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x)).le
  linarith

theorem kap_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ kap x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, kap_zero]; exact zero_le_one
  · have h1 := mul_kap x
    have h2 := (exp_neg_facts hx).2.1
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ x * kap x) h

theorem kap_le_one {x : ℝ} (hx : 0 ≤ x) : kap x ≤ 1 := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, kap_zero]
  · have h1 := mul_kap x
    have h2 := (exp_neg_facts hx).2.2.1
    exact le_of_mul_le_mul_left (by linarith : x * kap x ≤ x * 1) h

theorem kap_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : kap y ≤ kap x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, kap_zero]; exact kap_le_one (h ▸ hxy)
  · have hy : 0 < y := h.trans_le hxy
    have h1 := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-y))
      (show 0 ≤ 1 - x / y by rw [sub_nonneg, div_le_one hy]; exact hxy)
      (show 0 ≤ x / y by positivity) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h1
    rw [show x / y * -y = -x by field_simp] at h1
    have h2 := mul_kap x
    have h3 := mul_kap y
    have h4 : x * kap y = x / y * (y * kap y) := by field_simp
    rw [h3] at h4
    refine le_of_mul_le_mul_left ?_ h
    rw [h2, h4]
    linarith

theorem mu_concave : ConcaveOn ℝ (Set.Ici 0) fun x : ℝ => 2 - (2 + x) * Real.exp (-x) := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => 2 - (2 + x) * Real.exp (-x))
      ((1 + x) * Real.exp (-x)) x := fun x => by
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-x) * -1) x :=
      (hasDerivAt_neg x).exp
    have h3 := (((hasDerivAt_id x).const_add 2).mul h2).const_sub 2
    refine h3.congr_deriv ?_
    simp only [id]
    ring
  have h2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (1 + x) * Real.exp (-x))
      (-(x * Real.exp (-x))) x := fun x => by
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-x) * -1) x :=
      (hasDerivAt_neg x).exp
    have h3 := ((hasDerivAt_id x).const_add 1).mul h2
    refine h3.congr_deriv ?_
    simp only [id]
    ring
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Ici 0)
    (continuous_iff_continuousAt.2 fun x => (h1 x).continuousAt).continuousOn
    (fun x _ => (h1 x).hasDerivWithinAt) (fun x _ => (h2 x).hasDerivWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx
  have : 0 < x * Real.exp (-x) := mul_pos hx (Real.exp_pos _)
  linarith

theorem kap_le_mu {x : ℝ} (hx : 0 ≤ x) : kap x ≤ mu x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, kap_zero, mu_zero]
  · have h1 := mul_kap x
    have h2 := mul_mu x
    have h3 := (exp_neg_facts hx).2.2.2
    exact le_of_mul_le_mul_left (by linarith : x * kap x ≤ x * mu x) h

theorem mu_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ mu x := (kap_nonneg hx).trans (kap_le_mu hx)

/-- `2 - (2 + x) e^(-x) ≤ x`. -/
theorem mu_aux {x : ℝ} (hx : 0 ≤ x) : 2 - (2 + x) * Real.exp (-x) ≤ x := by
  -- this is `e^x (2 - x) ≤ 2 + x`
  have h1 : ConcaveOn ℝ (Set.Ici 0) fun x : ℝ => 2 - (2 + x) * Real.exp (-x) := mu_concave
  by_contra hlt
  rw [not_le] at hlt
  have hx0 : 0 < x := lt_of_le_of_ne hx fun h => by rw [← h] at hlt; simp at hlt
  -- the slope of the chord at a small point is larger than one, but the function is at most `x`
  set c := (2 - (2 + x) * Real.exp (-x)) / x with hc
  have hc1 : 1 < c := by rw [hc, lt_div_iff₀ hx0]; linarith
  have h2 : ∀ t : ℝ, 0 < t → t ≤ x → c * t ≤ 2 - (2 + t) * Real.exp (-t) := by
    intro t ht htx
    have h3 := h1.2 (Set.mem_Ici.2 le_rfl : (0 : ℝ) ∈ Set.Ici 0) (Set.mem_Ici.2 hx)
      (show 0 ≤ 1 - t / x by rw [sub_nonneg, div_le_one hx0]; exact htx)
      (show 0 ≤ t / x by positivity) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero, neg_zero, Real.exp_zero, mul_one,
      sub_self] at h3
    rw [show t / x * x = t by field_simp] at h3
    have h4 : c * t = t / x * (2 - (2 + x) * Real.exp (-x)) := by rw [hc]; ring
    linarith
  -- `(2 + t) e^(-t) ≥ (2 + t) (1 - t) = 2 - t - t²`
  have hmin : 0 < min x ((c - 1) / 2) := lt_min hx0 (by linarith)
  have h5 := h2 _ hmin (min_le_left _ _)
  set t := min x ((c - 1) / 2)
  have h6 := mul_le_mul_of_nonneg_left (exp_neg_facts hmin.le).2.2.1 (show 0 ≤ 2 + t by linarith)
  have h7 : t ≤ (c - 1) / 2 := min_le_right _ _
  have h8 : 0 < t * ((c - 1) - t) := mul_pos hmin (by linarith)
  linarith

theorem mu_le_one {x : ℝ} (hx : 0 ≤ x) : mu x ≤ 1 := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, mu_zero]
  · have h1 := mul_mu x
    exact le_of_mul_le_mul_left (by linarith [mu_aux hx] : x * mu x ≤ x * 1) h

theorem mu_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : mu y ≤ mu x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, mu_zero]; exact mu_le_one (h ▸ hxy)
  · have hy : 0 < y := h.trans_le hxy
    have h1 := mu_concave.2 (Set.mem_Ici.2 le_rfl : (0 : ℝ) ∈ Set.Ici 0) (Set.mem_Ici.2 hy.le)
      (show 0 ≤ 1 - x / y by rw [sub_nonneg, div_le_one hy]; exact hxy)
      (show 0 ≤ x / y by positivity) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, add_zero, neg_zero, Real.exp_zero, mul_one,
      sub_self] at h1
    rw [show x / y * y = x by field_simp] at h1
    have h4 : x * mu y = x / y * (y * mu y) := by field_simp
    rw [mul_mu y] at h4
    refine le_of_mul_le_mul_left ?_ h
    rw [mul_mu x, h4]
    exact h1

/-- `e^(-y) ≤ 1 - y + y²/2`. -/
theorem exp_neg_le_quadratic {y : ℝ} (hy : 0 ≤ y) : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
  have h7 := Real.quadratic_le_exp_of_nonneg hy
  have h8 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
  have h9 : 0 < 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
  have h10 := mul_le_mul_of_nonneg_right h7 h9.le
  have h11 : 1 ≤ (1 + y + y ^ 2 / 2) * (1 - y + y ^ 2 / 2) := by
    have : (1 + y + y ^ 2 / 2) * (1 - y + y ^ 2 / 2) = 1 + y ^ 4 / 4 := by ring
    rw [this]; linarith [show 0 ≤ y ^ 4 by positivity]
  have h12 : Real.exp y * Real.exp (-y) ≤ Real.exp y * (1 - y + y ^ 2 / 2) := by linarith
  exact le_of_mul_le_mul_left h12 (Real.exp_pos y)

/-- `κ` has slope at least `-1/2`. -/
theorem kap_sub_le {x d : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) : kap x - d / 2 ≤ kap (x + d) := by
  -- `(x + d) κ(x + d) = x κ(x) + e^(-x) d κ(d)`, and `κ(d) ≥ 1 - d / 2`
  rcases (add_nonneg hx hd).eq_or_lt with h | h
  · have h1 : x = 0 := by linarith
    have h2 : d = 0 := by linarith
    subst h1; subst h2; simp
  have h1 := mul_kap (x + d)
  have h2 := mul_kap x
  have hE : Real.exp (-(x + d)) = Real.exp (-x) * Real.exp (-d) := by rw [← Real.exp_add]; ring_nf
  obtain ⟨a1, a2, a3, a4⟩ := exp_neg_facts hx
  obtain ⟨b1, b2, b3, b4⟩ := exp_neg_facts hd
  have h5 := kap_le_one hx
  have h6 := kap_nonneg hx
  -- `d (κ(x) - e^(-x)) ≤ x d / 2`, as `x κ(x) - x e^(-x) = 1 - (1 + x) e^(-x) ≤ x² / 2`
  have hk : kap x - Real.exp (-x) ≤ x / 2 := by
    rcases hx.eq_or_lt with h0 | h0
    · rw [← h0]; simp [kap_zero]
    · refine le_of_mul_le_mul_left (?_ : x * (kap x - Real.exp (-x)) ≤ x * (x / 2)) h0
      have h7 := Real.add_one_le_exp x
      have h8 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
      -- `1 - (1 + x) e^(-x) ≤ x² / 2`
      have h9 : 1 - x ^ 2 / 2 ≤ (1 + x) * Real.exp (-x) := by
        have h10 := (exp_neg_facts hx).2.2.1
        have h11 := mu_aux hx
        have h12 := mul_nonneg hx hx
        -- `(1 + x) e^(-x) - 1 + x² / 2` is nonnegative
        by_cases hx2 : x ≤ 1
        · have h13 := mul_le_mul_of_nonneg_left h10 (show (0 : ℝ) ≤ 1 + x by linarith)
          -- `2 ((1 + x) e^(-x)) ≥ ...` from `h11`
          have h14 : 2 - x ≤ (2 + x) * Real.exp (-x) := by linarith
          have h15 : (2 + x) * (1 - x ^ 2 / 2) ≤ (1 + x) * (2 - x) + x ^ 3 * 0 := by nlinarith
          have h16 : (1 + x) * (2 - x) ≤ (1 + x) * ((2 + x) * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left h14 (by linarith)
          have h17 : (2 + x) * (1 - x ^ 2 / 2) ≤ (2 + x) * ((1 + x) * Real.exp (-x)) := by
            linarith
          exact le_of_mul_le_mul_left h17 (by linarith)
        · have h14 : 2 - x ≤ (2 + x) * Real.exp (-x) := by linarith
          have h15 : (2 + x) * (1 - x ^ 2 / 2) ≤ (1 + x) * (2 - x) := by
            nlinarith [mul_nonneg hx h12]
          have h16 : (1 + x) * (2 - x) ≤ (1 + x) * ((2 + x) * Real.exp (-x)) :=
            mul_le_mul_of_nonneg_left h14 (by linarith)
          have h17 : (2 + x) * (1 - x ^ 2 / 2) ≤ (2 + x) * ((1 + x) * Real.exp (-x)) := by
            linarith
          exact le_of_mul_le_mul_left h17 (by linarith)
      linarith
  have h7 := exp_neg_le_quadratic hd
  refine le_of_mul_le_mul_left ?_ h
  rw [h1, hE]
  have h8 := mul_le_mul_of_nonneg_left h7 a1.le
  have h9 := mul_le_mul_of_nonneg_left hk hd
  have h10 : Real.exp (-x) * (d ^ 2 / 2) ≤ d ^ 2 / 2 := mul_le_of_le_one_left (show 0 ≤ d ^ 2 / 2 by positivity) a2
  linarith

end AdaptiveTesting
