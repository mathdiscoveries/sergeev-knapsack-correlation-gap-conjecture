/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Linarith

/-!
# From prices to one distribution on trees

If for every choice of nonnegative prices some tree of a finite class earns at least the value of the target
vector `τ`, then one distribution on the class tests every item `i` with probability at least `τ i`. This is linear
programming duality, proved here by separating the convex hull of the finitely many vectors of testing
probabilities from the vectors that are at least `τ`. The converse estimate `sum_testProb_le` is used for the
reverse bounds.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset

variable {n : ℕ}

/-- A distribution given by finitely many weights has the corresponding mixture of testing probabilities. -/
theorem exists_testProb_eq (p : Fin n → ℝ) (𝒯 : Finset (DTree n)) (w : DTree n → ℝ)
    (h0 : ∀ T ∈ 𝒯, 0 ≤ w T) (h1 : ∑ T ∈ 𝒯, w T = 1) :
    ∃ μ : PMF (DTree n), (∀ T ∈ μ.support, T ∈ 𝒯) ∧
      ∀ i, testProb p μ i = ∑ T ∈ 𝒯, w T * treeTestProb p T i := by
  classical
  let f : DTree n → ENNReal := fun T => if T ∈ 𝒯 then ENNReal.ofReal (w T) else 0
  have hf : ∑ T ∈ 𝒯, f T = 1 := by
    rw [sum_congr rfl fun T hT => (ite_eq_left hT : f T = ENNReal.ofReal (w T)),
      ← ENNReal.ofReal_sum_of_nonneg h0, h1, ENNReal.ofReal_one]
  refine ⟨PMF.ofFinset f 𝒯 hf fun T hT => ite_eq_right hT, fun T hT => ?_, fun i => ?_⟩
  · by_contra h
    exact (PMF.mem_support_iff _ _).1 hT (by rw [PMF.ofFinset_apply]; exact ite_eq_right h)
  · unfold testProb
    rw [tsum_eq_sum (s := 𝒯) fun T hT => by
      rw [PMF.ofFinset_apply, show f T = 0 from ite_eq_right hT, ENNReal.toReal_zero, zero_mul]]
    refine sum_congr rfl fun T hT => ?_
    rw [PMF.ofFinset_apply, show f T = ENNReal.ofReal (w T) from ite_eq_left hT,
      ENNReal.toReal_ofReal (h0 T hT)]

/-- Duality: a class of trees that beats `τ` for all nonnegative prices carries a distribution that beats `τ` in every
coordinate. -/
theorem exists_testProb_ge (p : Fin n → ℝ) {𝒯 : Set (DTree n)} (hfin : 𝒯.Finite) (τ : Fin n → ℝ)
    (h : ∀ g : Fin n → ℝ, (∀ i, 0 ≤ g i) →
      ∃ T ∈ 𝒯, ∑ i, g i * τ i ≤ ∑ i, g i * treeTestProb p T i) :
    ∃ μ : PMF (DTree n), (∀ T ∈ μ.support, T ∈ 𝒯) ∧ ∀ i, τ i ≤ testProb p μ i := by
  classical
  let V : Set (Fin n → ℝ) := (fun T => treeTestProb p T) '' 𝒯
  have hV : V.Finite := hfin.image _
  let P : Set (Fin n → ℝ) := {y | ∀ i, τ i ≤ y i}
  by_cases hd : Disjoint (convexHull ℝ V) P
  · exfalso
    have hP : IsClosed P := by
      simp only [P, Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have hPc : Convex ℝ P := fun x hx y hy a b ha hb hab i => by
      have h1 := mul_le_mul_of_nonneg_left (hx i) ha
      have h2 := mul_le_mul_of_nonneg_left (hy i) hb
      have h3 : τ i = a * τ i + b * τ i := by rw [← add_mul, hab, one_mul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    obtain ⟨f, u, v, hu, huv, hv⟩ := geometric_hahn_banach_compact_closed
      (convex_convexHull ℝ V)
      (hV.isCompact_convexHull ℝ) hPc hP hd
    have hf : ∀ y : Fin n → ℝ, f y = ∑ i, f (Pi.single i 1) * y i := fun y => by
      conv_lhs => rw [← Finset.univ_sum_single y]
      rw [map_sum]
      refine sum_congr rfl fun i _ => ?_
      have : (Pi.single i (y i) : Fin n → ℝ) = y i • Pi.single i 1 := by
        rw [← Pi.single_smul]; simp
      rw [this, map_smul, smul_eq_mul, mul_comm]
    have hg : ∀ i, 0 ≤ f (Pi.single i 1) := fun i => by
      by_contra hn
      push Not at hn
      have hτ := hv τ fun _ => le_rfl
      set c := f (Pi.single i 1) with hc
      have hs : 0 ≤ (f τ - v) / -c := div_nonneg (by linarith) (by linarith)
      have h1 := hv (τ + ((f τ - v) / -c) • Pi.single i 1) fun j => by
        have : (0 : ℝ) ≤ (Pi.single i 1 : Fin n → ℝ) j := by
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [mul_nonneg hs this]
      rw [map_add, map_smul, smul_eq_mul, ← hc] at h1
      have h2 : (f τ - v) / -c * c = -(f τ - v) := by
        rw [div_neg, neg_mul, div_mul_cancel₀ _ hn.ne]
      linarith
    obtain ⟨T, hT, hle⟩ := h _ hg
    have h1 := hu _ (subset_convexHull ℝ V ⟨T, hT, rfl⟩)
    have h2 := hv τ fun _ => le_rfl
    rw [hf] at h1 h2
    linarith
  · obtain ⟨y, hy, hyP⟩ := Set.not_disjoint_iff.1 hd
    have hy' : y ∈ convexHull ℝ (hV.toFinset : Set (Fin n → ℝ)) := by rwa [hV.coe_toFinset]
    obtain ⟨w, hw0, hw1, hwy⟩ := Finset.mem_convexHull'.1 hy'
    have hs : ∀ y : Fin n → ℝ, ∃ T, y ∈ V → T ∈ 𝒯 ∧ treeTestProb p T = y := fun y => by
      by_cases hyV : y ∈ V
      · obtain ⟨T, hT, rfl⟩ := hyV
        exact ⟨T, fun _ => ⟨hT, rfl⟩⟩
      · exact ⟨DTree.leaf, fun h => absurd h hyV⟩
    choose sel hsel using hs
    have hinj : Set.InjOn sel (hV.toFinset : Set (Fin n → ℝ)) := fun x hx y hy hxy => by
      rw [hV.coe_toFinset] at hx hy
      rw [← (hsel x hx).2, ← (hsel y hy).2, hxy]
    have hback : ∀ y ∈ hV.toFinset, treeTestProb p (sel y) = y := fun y hy =>
      (hsel y (hV.mem_toFinset.1 hy)).2
    obtain ⟨μ, hμ, hμt⟩ := exists_testProb_eq p (hV.toFinset.image sel)
      (fun T => w (treeTestProb p T))
      (fun T hT => by
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hT
        rw [hback y hy]
        exact hw0 y hy)
      (by rw [sum_image hinj, ← hw1]; exact sum_congr rfl fun y hy => by rw [hback y hy])
    refine ⟨μ, fun T hT => ?_, fun i => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 (hμ T hT)
      exact (hsel y (hV.mem_toFinset.1 hy)).1
    · rw [hμt, sum_image hinj]
      refine (hyP i).trans (le_of_eq ?_)
      rw [← hwy, Finset.sum_apply]
      exact sum_congr rfl fun y hy => by rw [hback y hy, Pi.smul_apply, smul_eq_mul]

/-- The converse: a distribution on a finite class of trees earns at most the largest value of a tree of the class. -/
theorem sum_testProb_le (p : Fin n → ℝ) {𝒯 : Set (DTree n)} (hfin : 𝒯.Finite) {μ : PMF (DTree n)}
    (hμ : ∀ T ∈ μ.support, T ∈ 𝒯) {g : Fin n → ℝ} {V : ℝ} (hV : ∀ T ∈ 𝒯, ∑ i, g i * treeTestProb p T i ≤ V) :
    ∑ i, g i * testProb p μ i ≤ V := by
  classical
  have hzero : ∀ T ∉ hfin.toFinset, μ T = 0 := fun T hT => by
    by_contra h
    exact hT (hfin.mem_toFinset.2 (hμ T ((PMF.mem_support_iff _ _).2 h)))
  have h1 : ∀ i, testProb p μ i = ∑ T ∈ hfin.toFinset, (μ T).toReal * treeTestProb p T i := fun i =>
    tsum_eq_sum fun T hT => by rw [hzero T hT, ENNReal.toReal_zero, zero_mul]
  have h2 : ∑ T ∈ hfin.toFinset, (μ T).toReal = 1 := by
    have h3 : ∑' T, μ T = ∑ T ∈ hfin.toFinset, μ T := tsum_eq_sum hzero
    rw [← ENNReal.toReal_sum fun T _ => PMF.apply_ne_top μ T, ← h3, PMF.tsum_coe, ENNReal.toReal_one]
  simp only [h1, mul_sum]
  rw [sum_comm]
  calc ∑ T ∈ hfin.toFinset, ∑ i, g i * ((μ T).toReal * treeTestProb p T i)
      = ∑ T ∈ hfin.toFinset, (μ T).toReal * ∑ i, g i * treeTestProb p T i := sum_congr rfl fun T _ => by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring
    _ ≤ ∑ T ∈ hfin.toFinset, (μ T).toReal * V := sum_le_sum fun T hT =>
        mul_le_mul_of_nonneg_left (hV T (hfin.mem_toFinset.1 hT)) ENNReal.toReal_nonneg
    _ = V := by rw [← sum_mul, h2, one_mul]

end AdaptiveTesting
