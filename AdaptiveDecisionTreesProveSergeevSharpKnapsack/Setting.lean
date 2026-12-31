/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Maxima
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The definitions agree with probability theory

The testing probability and the explained variance are defined through finite sums over the values of the bits and,
for `testProb`, a sum over all trees. For independent measurable bits on any probability space, and for `testProb`
an independent random tree, they are the probability of a test and `Var f - E[Var(f | leaf)]`. The second statement
is for means in `(0,1)`.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset MeasureTheory ProbabilityTheory

variable {n : ℕ}

section Space

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Fin n → Ω → Bool}

theorem measurable_vec (hX : ∀ i, Measurable (X i)) : Measurable fun ω => (fun i => X i ω) :=
  measurable_pi_iff.2 hX

/-- The law of the vector of the bits. -/
theorem measure_vec {p : Fin n → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hp : ∀ i, μ.real {ω | X i ω = true} = p i) (x : Fin n → Bool) :
    μ.real {ω | (fun i => X i ω) = x} = outcomeProb p x := by
  have h1 : {ω | (fun i => X i ω) = x} = ⋂ i ∈ (univ : Finset (Fin n)), X i ⁻¹' {x i} := by
    ext ω
    simp [funext_iff]
  rw [h1, measureReal_def, hind.measure_inter_preimage_eq_mul univ fun i _ => measurableSet_singleton _,
    ENNReal.toReal_prod]
  refine prod_congr rfl fun i _ => ?_
  cases hx : x i
  · have h2 : X i ⁻¹' {false} = {ω | X i ω = true}ᶜ := by
      ext ω
      simp
    have h3 : MeasurableSet {ω | X i ω = true} := hX i (measurableSet_singleton true)
    have h4 := probReal_compl_eq_one_sub (μ := μ) h3
    rw [h2, ← measureReal_def, h4, hp i]
    simp
  · simp only [ite_true]
    exact hp i

theorem integral_vec {p : Fin n → ℝ} (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hp : ∀ i, μ.real {ω | X i ω = true} = p i) (F : (Fin n → Bool) → ℝ) :
    ∫ ω, F (fun i => X i ω) ∂μ = expect p F := by
  have hm := measurable_vec hX
  rw [← integral_map (φ := fun ω => (fun i => X i ω)) hm.aemeasurable
    (measurable_of_finite F).aestronglyMeasurable]
  have : IsProbabilityMeasure (μ.map fun ω => (fun i => X i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  rw [integral_fintype (Integrable.of_finite)]
  refine sum_congr rfl fun x _ => ?_
  rw [map_measureReal_apply hm (measurableSet_singleton x), smul_eq_mul]
  congr 1
  exact measure_vec hX hind hp x

theorem integrable_vec (hX : ∀ i, Measurable (X i)) (F : (Fin n → Bool) → ℝ) :
    Integrable (fun ω => F (fun i => X i ω)) μ := by
  have hm := measurable_vec hX
  have : IsProbabilityMeasure (μ.map fun ω => (fun i => X i ω)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  exact (Integrable.of_finite (μ := μ.map fun ω => (fun i => X i ω)) (f := F)).comp_measurable hm

/-- On every union of leaves the prediction has the same mean as the target. -/
theorem expect_prediction {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (w : Fin n → ℝ)
    (T : DTree n) (a : List Bool → ℝ) :
    expect p (fun x => a (T.route x) * prediction p w T x) =
      expect p (fun x => a (T.route x) * target w x) := by
  have hn := outcomeProb_nonneg h0 h1
  have e1 : expect p (fun x => a (T.route x) * prediction p w T x) =
      ∑ x, ∑ y, if T.route y = T.route x then outcomeProb p x * (a (T.route x) *
        (outcomeProb p y * target w y / ∑ z, if T.route z = T.route x then outcomeProb p z else 0))
        else 0 := by
    unfold expect prediction
    refine sum_congr rfl fun x _ => ?_
    beta_reduce
    rw [sum_div, mul_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    split_ifs <;> ring
  rw [e1, sum_comm]
  unfold expect
  refine sum_congr rfl fun y _ => ?_
  have e2 : ∀ x, (if T.route y = T.route x then outcomeProb p x * (a (T.route x) *
      (outcomeProb p y * target w y / ∑ z, if T.route z = T.route x then outcomeProb p z else 0))
      else 0) = (if T.route x = T.route y then outcomeProb p x else 0) * (a (T.route y) *
      (outcomeProb p y * target w y /
        ∑ z, if T.route z = T.route y then outcomeProb p z else 0)) := by
    intro x
    by_cases h : T.route x = T.route y
    · rw [ite_eq_left h.symm, ite_eq_left h, h]
    · rw [ite_eq_right (Ne.symm h), ite_eq_right h, zero_mul]
  rw [sum_congr rfl fun x _ => e2 x, ← sum_mul]
  by_cases hD : (∑ z, if T.route z = T.route y then outcomeProb p z else 0) = 0
  · have h3 := (sum_eq_zero_iff_of_nonneg fun z _ => by
      split_ifs
      · exact hn z
      · exact le_rfl).1 hD y (mem_univ y)
    simp only [ite_true] at h3
    rw [h3, hD]
    ring
  · field_simp

/-- The σ-algebra generated by the leaf that `X` reaches. -/
@[reducible] def leafAlgebra (T : DTree n) (X : Fin n → Ω → Bool) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω => T.route (fun i => X i ω)) ⊤

theorem measurableSet_leaf (T : DTree n) (hX : ∀ i, Measurable (X i)) (A : Set (List Bool)) :
    MeasurableSet {ω | T.route (fun i => X i ω) ∈ A} :=
  measurable_vec hX (Set.toFinite {x | T.route x ∈ A}).measurableSet

theorem leafAlgebra_le (T : DTree n) (hX : ∀ i, Measurable (X i)) :
    leafAlgebra T X ≤ ‹MeasurableSpace Ω› := by
  rintro s ⟨A, -, rfl⟩
  exact measurableSet_leaf T hX A

/-- The prediction is the conditional expectation of the target given the leaf. -/
theorem prediction_ae_eq {p : Fin n → ℝ} (hq : ∀ i, 0 < p i ∧ p i < 1) (w : Fin n → ℝ)
    (T : DTree n) (hX : ∀ i, Measurable (X i))
    (hind : iIndepFun X μ) (hp : ∀ i, μ.real {ω | X i ω = true} = p i) :
    (fun ω => prediction p w T (fun i => X i ω)) =ᵐ[μ]
      μ[fun ω => target w (fun i => X i ω) | leafAlgebra T X] := by
  have h0 : ∀ i, 0 ≤ p i := fun i => (hq i).1.le
  have h1 : ∀ i, p i ≤ 1 := fun i => (hq i).2.le
  refine ae_eq_condExp_of_forall_setIntegral_eq (leafAlgebra_le T hX)
    (integrable_vec hX (target w))
    (fun s _ _ => (integrable_vec hX (prediction p w T)).integrableOn) ?_ ?_
  · rintro s ⟨A, -, rfl⟩ -
    classical
    have e (G : (Fin n → Bool) → ℝ) :
        ∫ ω in (fun ω => T.route (fun i => X i ω)) ⁻¹' A, G (fun i => X i ω) ∂μ =
          expect p (fun x => (if T.route x ∈ A then 1 else 0) * G x) := by
      change ∫ ω in {ω | T.route (fun i => X i ω) ∈ A}, G (fun i => X i ω) ∂μ = _
      rw [← integral_indicator (measurableSet_leaf T hX A), ← integral_vec hX hind hp]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs <;> simp
    rw [e, e (target w)]
    exact expect_prediction h0 h1 w T fun v => if v ∈ A then 1 else 0
  · refine StronglyMeasurable.aestronglyMeasurable ?_
    have hmeas : Measurable[leafAlgebra T X] fun ω => prediction p w T (fun i => X i ω) := by
      intro s _
      exact ⟨(fun v => (∑ y, if T.route y = v then outcomeProb p y * target w y else 0) /
          ∑ y, if T.route y = v then outcomeProb p y else 0) ⁻¹' s, trivial, rfl⟩
    exact hmeas.stronglyMeasurable

/-- `explainedVariance` is `Var f - E[Var(f | leaf)]`. -/
theorem variance_sub (p w : Fin n → ℝ) (hq : ∀ i, 0 < p i ∧ p i < 1) (T : DTree n)
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X μ) (hp : ∀ i, μ.real {ω | X i ω = true} = p i) :
    Var[fun ω => target w (fun i => X i ω); μ] -
        ∫ ω, (Var[fun ω => target w (fun i => X i ω); μ |
          MeasurableSpace.comap (fun ω => T.route (fun i => X i ω)) ⊤]) ω ∂μ =
      explainedVariance p w T := by
  have hvar : Var[fun ω => target w (fun i => X i ω); μ] = expect p
      (fun x => (target w x - expect p (target w)) ^ 2) := by
    rw [variance_eq_integral (integrable_vec hX (target w)).aemeasurable,
      integral_vec hX hind hp (target w),
      ← integral_vec hX hind hp fun x => (target w x - expect p (target w)) ^ 2]
  have hres : ∫ ω, (Var[fun ω => target w (fun i => X i ω); μ | leafAlgebra T X]) ω ∂μ =
      expect p (fun x => (target w x - prediction p w T x) ^ 2) := by
    unfold condVar
    rw [integral_condExp (leafAlgebra_le T hX), ← integral_vec hX hind hp]
    refine integral_congr_ae ?_
    filter_upwards [prediction_ae_eq hq w T hX hind hp] with ω hω
    simp only [Pi.pow_apply, Pi.sub_apply, ← hω]
  rw [hvar, hres, explainedVariance]

end Space

/-! ## The two statements about the definitions -/

theorem explainedVariance_eq_variance.{u} {n : ℕ} (p w : Fin n → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 1)
    (T : DTree n) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Fin n → Ω → Bool) (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.real {ω | X i ω = true} = p i) :
    Var[fun ω => target w (fun i => X i ω); P] -
        ∫ ω, (Var[fun ω => target w (fun i => X i ω); P |
          MeasurableSpace.comap (fun ω => T.route (fun i => X i ω)) ⊤]) ω ∂P =
      explainedVariance p w T :=
  variance_sub p w hp T hX hind hlaw

instance (n : ℕ) : Countable (DTree n) := by
  rw [← Set.countable_univ_iff]
  have h : (Set.univ : Set (DTree n)) = ⋃ S : ℕ, {T | T.splits ≤ S} := by
    ext T
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_ofPred_eq, true_iff]
    exact ⟨T.splits, le_rfl⟩
  rw [h]
  exact Set.countable_iUnion fun S => (finite_splits_le n S).countable

theorem testProb_eq_probability.{u} {n : ℕ} (p : Fin n → ℝ) (μ : PMF (DTree n)) (i : Fin n) (Ω : Type u)
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Fin n → Ω → Bool) (R : Ω → DTree n)
    (hX : ∀ j, Measurable (X j)) (hind : iIndepFun X P) (hp : ∀ j, P.real {ω | X j ω = true} = p j)
    (hR : ∀ T, MeasurableSet {ω | R ω = T}) (hlaw : ∀ T, P {ω | R ω = T} = μ T)
    (hRX : ∀ (T : DTree n) (x : Fin n → Bool),
      P {ω | R ω = T ∧ ∀ j, X j ω = x j} = P {ω | R ω = T} * P {ω | ∀ j, X j ω = x j}) :
    P.real {ω | i ∈ (R ω).tested fun j => X j ω} = testProb p μ i := by
  classical
  have hv : ∀ x : Fin n → Bool, MeasurableSet {ω | ∀ j, X j ω = x j} := fun x => by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => hX j (measurableSet_singleton (x j))
  have hx : ∀ x : Fin n → Bool, P.real {ω | ∀ j, X j ω = x j} = outcomeProb p x := fun x => by
    rw [← measure_vec hX hind hp x]
    simp only [funext_iff]
  have hm : ∀ T : DTree n, MeasurableSet {ω | R ω = T ∧ i ∈ T.tested fun j => X j ω} := fun T =>
    (hR T).inter (measurable_vec hX (Set.toFinite {x | i ∈ T.tested x}).measurableSet)
  have h1 : {ω | i ∈ (R ω).tested fun j => X j ω} =
      ⋃ T : DTree n, {ω | R ω = T ∧ i ∈ T.tested fun j => X j ω} := by
    ext ω
    simp
  have h2 : ∀ T : DTree n, P.real {ω | R ω = T ∧ i ∈ T.tested fun j => X j ω} =
      (μ T).toReal * treeTestProb p T i := fun T => by
    have h3 : {ω | R ω = T ∧ i ∈ T.tested fun j => X j ω} =
        ⋃ x ∈ univ.filter (fun x : Fin n → Bool => i ∈ T.tested x),
          {ω | R ω = T ∧ ∀ j, X j ω = x j} := by
      ext ω
      simp only [Set.mem_ofPred_eq, mem_filter, mem_univ, true_and, Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨_, h', h, fun _ => rfl⟩
      · rintro ⟨x, h', h, hx⟩
        exact ⟨h, by rwa [show (fun j => X j ω) = x from funext hx]⟩
    rw [h3, measureReal_biUnion_finset]
    · rw [treeTestProb, expect, mul_sum, sum_filter]
      refine sum_congr rfl fun x _ => ?_
      split_ifs
      · rw [measureReal_def, hRX, ENNReal.toReal_mul, hlaw, ← measureReal_def, hx, mul_one]
      · simp
    · intro x _ y _ hxy
      refine Set.disjoint_left.2 fun ω h h' => hxy (funext fun j => ?_)
      exact (h.2 j).symm.trans (h'.2 j)
    · exact fun x _ => (hR T).inter (hv x)
  rw [h1, measureReal_def, measure_iUnion ?_ hm, ENNReal.tsum_toReal_eq fun T => measure_ne_top P _]
  · exact tsum_congr h2
  · intro S T hST
    exact Set.disjoint_left.2 fun ω h h' => hST (h.1.symm.trans h'.1)

end AdaptiveTesting
