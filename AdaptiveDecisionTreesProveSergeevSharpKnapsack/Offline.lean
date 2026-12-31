/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Knapsack
public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Maxima
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The offline knapsack

This is the second part of Section 5 of the written proof. The items that a tree of the knapsack model tests with the
outcome `1` form a feasible subset of the random set, see `sum_selected_le`, and testing an item is independent of its
own bit, see `expect_selected`. So a good tree for the prices `v i * z i` proves `offline_knapsack` for positive sizes
and positive probabilities. The general case follows by a limit. `sergeev_conjecture` is the same bound for the
correlation gap.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset

variable {n : ℕ}

/-- The items that the tree tests with the outcome `1`. -/
def selected (T : DTree n) (x : Fin n → Bool) : Finset (Fin n) := univ.filter fun i => x i = true ∧ i ∈ T.tested x

theorem selected_subset (T : DTree n) (x : Fin n → Bool) : selected T x ⊆ sampled x := fun i hi => by
  simp only [selected, sampled, mem_filter, mem_univ, true_and] at hi ⊢
  exact hi.1

/-- The selected items fit into the capacity. -/
theorem sum_selected_le {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) (x : Fin n → Bool) (T : DTree n) :
    ∀ {r : ℝ}, 0 ≤ r → T.Fits a r → ∑ i ∈ selected T x, a i ≤ r := by
  induction T with
  | leaf =>
    intro r hr _
    simpa [selected, DTree.tested] using hr
  | node i s f ihs ihf =>
    intro r hr h
    by_cases hx : x i = true
    · have h1 : selected (DTree.node i s f) x ⊆ insert i (selected s x) := fun j hj => by
        simp only [selected, DTree.tested, hx, ite_true, mem_filter, mem_univ, true_and, List.mem_cons,
          mem_insert] at hj ⊢
        rcases hj.2 with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hj.1, h⟩
      have h2 : ∑ j ∈ insert i (selected s x), a j ≤ a i + ∑ j ∈ selected s x, a j := by
        by_cases hi : i ∈ selected s x
        · rw [insert_eq_of_mem hi]
          linarith [ha i]
        · rw [sum_insert hi]
      have h3 := ihs (sub_nonneg.2 h.1) h.2.1
      linarith [sum_le_sum_of_subset_of_nonneg h1 fun j _ _ => ha j]
    · have h1 : selected (DTree.node i s f) x ⊆ selected f x := fun j hj => by
        simp only [selected, DTree.tested, hx, mem_filter, mem_univ, true_and, List.mem_cons] at hj ⊢
        rcases hj.2 with h | h
        · exact absurd (h ▸ hj.1) hx
        · exact ⟨hj.1, by simpa using h⟩
      exact (sum_le_sum_of_subset_of_nonneg h1 fun j _ _ => ha j).trans (ihf hr h.2.2)

/-- Whether an item is tested is independent of its own bit. This is Lemma 1 of the written proof for a tree. -/
theorem expect_selected (i : Fin n) (T : DTree n) : ∀ p : Fin n → ℝ,
    expect p (fun x => if i ∈ selected T x then 1 else 0) = p i * treeTestProb p T i := by
  induction T with
  | leaf =>
    intro p
    rw [treeTestProb_leaf, mul_zero]
    simp [selected, DTree.tested, expect]
  | node j s f ihs ihf =>
    intro p
    rcases eq_or_ne i j with rfl | hij
    · rw [treeTestProb_node_self, mul_one]
      have h1 : (fun x : Fin n → Bool => if i ∈ selected (DTree.node i s f) x then (1 : ℝ) else 0) =
          fun x => dev p i x + p i := by
        funext x
        by_cases hx : x i = true <;> simp [selected, DTree.tested, dev, hx]
      rw [h1, expect_add, expect_dev, expect_const, zero_add]
    · rw [treeTestProb_node_ne p hij, expect_split p j]
      have h1 : expect (fixTo p j true) (fun x => if i ∈ selected (DTree.node j s f) x then (1 : ℝ) else 0) =
          expect (fixTo p j true) fun x => if i ∈ selected s x then 1 else 0 :=
        expect_fixTo_congr p j true fun x hx => by simp [selected, DTree.tested, hx, hij]
      have h2 : expect (fixTo p j false) (fun x => if i ∈ selected (DTree.node j s f) x then (1 : ℝ) else 0) =
          expect (fixTo p j false) fun x => if i ∈ selected f x then 1 else 0 :=
        expect_fixTo_congr p j false fun x hx => by simp [selected, DTree.tested, hx, hij]
      rw [h1, h2, ihs, ihf, fixTo_ne p true hij, fixTo_ne p false hij]
      ring

theorem expect_mono {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) {F G : (Fin n → Bool) → ℝ}
    (h : ∀ x, F x ≤ G x) : expect p F ≤ expect p G :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (outcomeProb_nonneg h0 h1 x)

/-- The expected value of the items that a tree of the knapsack model selects is at most the offline optimum. -/
theorem tree_le_expectedBest {a z : Fin n → ℝ} (v : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (h0 : ∀ i, 0 ≤ z i)
    (h1 : ∀ i, z i ≤ 1) {T : DTree n} (hT : T.Fits a 1) :
    ∑ i, v i * z i * treeTestProb z T i ≤ expectedBest a v z := by
  have h2 : ∑ i, v i * z i * treeTestProb z T i = expect z fun x => ∑ i ∈ selected T x, v i := by
    have h3 : (fun x => ∑ i ∈ selected T x, v i) = fun x => ∑ i, v i * (if i ∈ selected T x then 1 else 0) := by
      funext x
      simp only [mul_ite, mul_one, mul_zero]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [h3, expect_sum]
    exact sum_congr rfl fun i _ => by rw [expect_const_mul, expect_selected, mul_assoc]
  rw [h2]
  exact expect_mono h0 h1 fun x => (bestValue_isGreatest a v (sampled x)).2
    ⟨selected T x, ⟨selected_subset T x, sum_selected_le ha x T zero_le_one hT⟩, rfl⟩

/-- Smaller sizes give a larger optimum. -/
theorem bestValue_anti {a a' : Fin n → ℝ} (v : Fin n → ℝ) (h : ∀ i, a i ≤ a' i) (Q : Finset (Fin n)) :
    bestValue a' v Q ≤ bestValue a v Q := by
  obtain ⟨⟨B, ⟨hB, hs⟩, hv⟩, -⟩ := bestValue_isGreatest a' v Q
  exact hv ▸ (bestValue_isGreatest a v Q).2 ⟨B, ⟨hB, (sum_le_sum fun i _ => h i).trans hs⟩, rfl⟩

theorem continuous_expectedBest (a v : Fin n → ℝ) : Continuous (expectedBest a v) := by
  unfold expectedBest expect outcomeProb
  refine continuous_finsetSum _ fun x _ => Continuous.mul (continuous_finsetProd _ fun i _ => ?_) continuous_const
  by_cases h : x i = true
  · exact (continuous_apply i).congr fun z => by simp [h]
  · exact ((continuous_const (y := (1 : ℝ))).sub (continuous_apply i)).congr fun z => by simp [h]

/-- **Offline knapsack.** Let the sizes `a` lie in `[0,1]ⁿ` and the values `v` in `[0,∞)ⁿ`, and let `z` be a point
of the fractional knapsack polytope. Let `R` contain each item `i` independently with probability `z i`. Then
the expected largest value of a subset of `R` with total size at most `1` is at least
`(1 - e⁻²) / 2 * ∑ i, v i * z i`. -/
theorem offline_knapsack {n : ℕ} (a v z : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hv : ∀ i, 0 ≤ v i)
    (hz : z ∈ fractionalPolytope a) : sharpConst * ∑ i, v i * z i ≤ expectedBest a v z := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  let y : ℝ → Fin n → ℝ := fun ε i => (1 - ε) * z i + ε * (1 / (2 * (n + 1)))
  have hy : Continuous y := continuous_pi fun i =>
    ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.mul continuous_const)
  have hclosed : IsClosed {ε : ℝ | sharpConst * ∑ i, v i * y ε i ≤ expectedBest a v (y ε)} :=
    isClosed_le (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_apply i).comp hy))) ((continuous_expectedBest a v).comp hy)
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {ε : ℝ | sharpConst * ∑ i, v i * y ε i ≤ expectedBest a v (y ε)} := by
    rintro ε ⟨h0, h1⟩
    set δ : ℝ := ε * (1 / (2 * (n + 1))) with hδ
    have hδ0 : 0 < δ := by positivity
    have hδn : (n : ℝ) * δ ≤ ε / 2 := by
      rw [hδ, show (n : ℝ) * (ε * (1 / (2 * (n + 1)))) = ε / 2 * (n / (n + 1)) by field_simp]
      exact mul_le_of_le_one_right (by linarith) ((div_le_one hn).2 (by linarith))
    have hδ1 : δ ≤ ε / 2 := by
      rw [hδ, show ε * (1 / (2 * ((n : ℝ) + 1))) = ε / 2 * (1 / (n + 1)) by field_simp]
      exact mul_le_of_le_one_right (by linarith)
        ((div_le_one hn).2 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
    have hy0 : ∀ i, 0 < y ε i := fun i => add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (hz.1 i).1) hδ0
    have hy1 : ∀ i, y ε i ≤ 1 := fun i => by
      have := mul_le_mul_of_nonneg_left (hz.1 i).2 (show 0 ≤ 1 - ε by linarith)
      change (1 - ε) * z i + δ ≤ 1
      linarith
    let a' : Fin n → ℝ := fun i => max (a i) δ
    have ha' : ∀ i, 0 < a' i ∧ a' i ≤ 1 := fun i =>
      ⟨lt_max_of_lt_right hδ0, max_le (ha i).2 (by linarith)⟩
    have hload : ∑ i, a' i * y ε i * 1 ≤ 1 := by
      have h2 : ∑ i, a' i * y ε i * 1 ≤ ∑ i, ((1 - ε) * (a i * z i) + (δ + δ)) := sum_le_sum fun i _ => by
        have h3 : a' i ≤ a i + δ := max_le (by linarith) (by linarith [(ha i).1])
        have h4 := mul_le_mul_of_nonneg_right h3 (hy0 i).le
        have h5 : a i * δ ≤ δ := mul_le_of_le_one_left hδ0.le (ha i).2
        have h6 : δ * y ε i ≤ δ := mul_le_of_le_one_right hδ0.le (hy1 i)
        have h7 : a i * y ε i = (1 - ε) * (a i * z i) + a i * δ := by
          change a i * ((1 - ε) * z i + δ) = _
          ring
        linarith
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      linarith [mul_le_mul_of_nonneg_left hz.2 (show 0 ≤ 1 - ε by linarith)]
    obtain ⟨T, hT, h⟩ := exists_knapsack_tree a' (y ε) (fun _ => 1) (fun i => v i * y ε i) ha'
      (fun i => ⟨hy0 i, hy1 i⟩) (fun _ => ⟨zero_le_one, le_rfl⟩) hload fun i => mul_nonneg (hv i) (hy0 i).le
    have h2 := h.trans (tree_le_expectedBest v (fun i => (ha' i).1.le) (fun i => (hy0 i).le) hy1 hT.2)
    have h3 : ∑ i, v i * y ε i * (sharpConst * 1) = sharpConst * ∑ i, v i * y ε i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    rw [h3] at h2
    exact h2.trans (expect_mono (fun i => (hy0 i).le) hy1 fun x => bestValue_anti v (fun i => le_max_left _ _) _)
  have hmem : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  have h := hclosed.closure_subset_iff.2 hsub hmem
  have hy00 : y 0 = z := by
    funext i
    change (1 - 0) * z i + 0 * (1 / (2 * ((n : ℝ) + 1))) = z i
    ring
  rwa [Set.mem_ofPred_eq, hy00] at h

theorem sharpConst_le_one : sharpConst ≤ 1 := by
  unfold sharpConst
  linarith [Real.exp_pos (-2)]

/-- **Sergeev's Conjecture 4.2.** For sizes `a` in `[0,1]ⁿ` and positive values `v`, the correlation gap is at least
`(1 - e⁻²) / 2` at every point `z` of the fractional knapsack polytope. -/
theorem sergeev_conjecture {n : ℕ} (a v z : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hv : ∀ i, 0 < v i)
    (hz : z ∈ fractionalPolytope a) : sharpConst ≤ correlationGap a v z := by
  unfold correlationGap
  split_ifs with h
  · exact sharpConst_le_one
  · have h0 : 0 < ∑ i, v i * z i :=
      lt_of_le_of_ne (sum_nonneg fun i _ => mul_nonneg (hv i).le (hz.1 i).1) (Ne.symm h)
    rw [le_div_iff₀ h0]
    exact offline_knapsack a v z ha (fun i => (hv i).le) hz

end AdaptiveTesting
