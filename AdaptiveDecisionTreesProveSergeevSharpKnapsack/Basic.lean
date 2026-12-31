/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The explained variance of a tree

Splitting on item `i` replaces the law with the means `p` by the mixture, with the weights `p i` and `1 - p i`, of
the laws in which `p i` is replaced by `1` and by `0`. This gives recursions over the tree for the testing
probabilities and for the squared error of the predictions. The main result is `explainedVariance_eq`: for a tree
that tests no item twice on a path, and for `p` in `(0,1)ⁿ`, the explained variance is
`∑ i, w i ^ 2 * p i * (1 - p i) * treeTestProb p T i`.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset

variable {n : ℕ}

/-! ## Nodes and their probabilities -/

/-- The internal nodes of a tree. Each is given by its address, the list of the outcomes on the path to it, and
the item that it tests. -/
def DTree.nodes : DTree n → List (List Bool × Fin n)
  | leaf => []
  | node i a b => ([], i) ::
      (a.nodes.map (fun u => (true :: u.1, u.2)) ++ b.nodes.map (fun u => (false :: u.1, u.2)))

/-- The probability that the bits lead to the node of `T` with the address `v`, an internal node or a leaf. -/
def reach (p : Fin n → ℝ) (T : DTree n) (v : List Bool) : ℝ :=
  ∑ x, if v <+: T.route x then outcomeProb p x else 0

/-- The sum of the probabilities of the internal nodes that test item `i`. For a tree that tests no item twice on
a path this is `treeTestProb p T i`, see `treeTestProb_eq`. -/
def testMass (p : Fin n → ℝ) (T : DTree n) (i : Fin n) : ℝ :=
  ((T.nodes.filter (fun u => u.2 = i)).map (fun u => reach p T u.1)).sum

/-! ## The product law -/

/-- The product law factorises. -/
theorem expect_prod (p : Fin n → ℝ) (φ : Fin n → Bool → ℝ) :
    expect p (fun x => ∏ i, φ i (x i)) = ∏ i, (p i * φ i true + (1 - p i) * φ i false) := by
  have h := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
    (fun i b => (if b = true then p i else 1 - p i) * φ i b)
  rw [Fintype.piFinset_univ] at h
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at h
  rw [h]
  unfold expect outcomeProb
  exact sum_congr rfl fun x _ => (prod_mul_distrib).symm

theorem sum_outcomeProb (p : Fin n → ℝ) : ∑ x, outcomeProb p x = 1 := by
  have h := expect_prod p fun _ _ => 1
  simpa [expect] using h

theorem expect_add (p : Fin n → ℝ) (F G : (Fin n → Bool) → ℝ) :
    expect p (fun x => F x + G x) = expect p F + expect p G := by
  simp only [expect, mul_add, sum_add_distrib]

theorem expect_const_mul (p : Fin n → ℝ) (c : ℝ) (F : (Fin n → Bool) → ℝ) :
    expect p (fun x => c * F x) = c * expect p F := by
  simp only [expect, mul_sum]
  exact sum_congr rfl fun x _ => by ring

theorem expect_const (p : Fin n → ℝ) (c : ℝ) : expect p (fun _ => c) = c := by
  simp only [expect, ← sum_mul, sum_outcomeProb, one_mul]

theorem expect_sum {ι : Type*} (s : Finset ι) (p : Fin n → ℝ) (F : ι → (Fin n → Bool) → ℝ) :
    expect p (fun x => ∑ i ∈ s, F i x) = ∑ i ∈ s, expect p (F i) := by
  simp only [expect, mul_sum]
  exact sum_comm

/-- The deviation of item `i` from its mean. -/
def dev (p : Fin n → ℝ) (i : Fin n) (x : Fin n → Bool) : ℝ := (if x i = true then 1 else 0) - p i

/-- Deviations have mean zero. -/
theorem expect_dev (p : Fin n → ℝ) (i : Fin n) : expect p (dev p i) = 0 := by
  have h := expect_prod p fun k b => if k = i then (if b = true then 1 else 0) - p i else 1
  have h1 : (fun x : Fin n → Bool => ∏ k, if k = i then (if x k = true then (1 : ℝ) else 0) - p i
      else 1) = dev p i := by
    funext x
    rw [prod_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
    simp [dev]
  rw [h1] at h
  rw [h]
  refine prod_eq_zero (mem_univ i) ?_
  simp
  ring

/-- Different items are uncorrelated. -/
theorem expect_dev_mul_dev (p : Fin n → ℝ) (i j : Fin n) :
    expect p (fun x => dev p i x * dev p j x) = if i = j then p i * (1 - p i) else 0 := by
  have h := expect_prod p fun k b =>
    (if k = i then (if b = true then 1 else 0) - p i else 1) *
      (if k = j then (if b = true then 1 else 0) - p j else 1)
  have h1 : (fun x : Fin n → Bool => ∏ k,
      (if k = i then (if x k = true then (1 : ℝ) else 0) - p i else 1) *
      (if k = j then (if x k = true then (1 : ℝ) else 0) - p j else 1)) =
      fun x => dev p i x * dev p j x := by
    funext x
    rw [prod_mul_distrib, prod_eq_single i (fun k _ hk => by simp [hk]) (by simp),
      prod_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    simp [dev]
  rw [h1] at h
  rw [h]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, prod_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
    simp
    ring
  · rw [ite_eq_right hij]
    refine prod_eq_zero (mem_univ i) ?_
    simp [hij]
    ring

theorem target_eq (p w : Fin n → ℝ) (x : Fin n → Bool) :
    target w x = ∑ i, w i * p i + ∑ i, w i * dev p i x := by
  rw [target, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold dev
  split_ifs <;> ring

theorem expect_target (p w : Fin n → ℝ) : expect p (target w) = ∑ i, w i * p i := by
  have h : target w = fun x => ∑ i, w i * p i + ∑ i, w i * dev p i x := funext (target_eq p w)
  rw [h, expect_add, expect_const, expect_sum]
  simp only [expect_const_mul, expect_dev, mul_zero, sum_const_zero, add_zero]

/-- The variance of the target is the sum of all gains. This holds for all real `p i`. -/
theorem variance_target (p w : Fin n → ℝ) :
    expect p (fun x => (target w x - expect p (target w)) ^ 2) = ∑ i, gain p w i := by
  have h : (fun x => (target w x - expect p (target w)) ^ 2) =
      fun x => ∑ i, ∑ j, (w i * w j) * (dev p i x * dev p j x) := by
    funext x
    rw [expect_target, target_eq p w x, add_sub_cancel_left, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h, expect_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [expect_sum]
  simp only [expect_const_mul, expect_dev_mul_dev, mul_ite, mul_zero, sum_ite_eq, mem_univ,
    ite_true]
  unfold gain
  ring

/-! ## Conditioning on one item -/

/-- The parameters of the law conditioned on the value `b` of item `i`. -/
def fixTo (p : Fin n → ℝ) (i : Fin n) (b : Bool) : Fin n → ℝ :=
  Function.update p i (if b = true then 1 else 0)

theorem fixTo_ne (p : Fin n → ℝ) {i j : Fin n} (b : Bool) (h : j ≠ i) : fixTo p i b j = p j := by
  simp [fixTo, h]

theorem outcomeProb_fixTo (p : Fin n → ℝ) (i : Fin n) (b : Bool) (x : Fin n → Bool) :
    outcomeProb (fixTo p i b) x =
      if x i = b then ∏ j ∈ univ.erase i, (if x j = true then p j else 1 - p j) else 0 := by
  unfold outcomeProb
  rw [← mul_prod_erase univ _ (mem_univ i)]
  have h : ∏ j ∈ univ.erase i, (if x j = true then fixTo p i b j else 1 - fixTo p i b j) =
      ∏ j ∈ univ.erase i, (if x j = true then p j else 1 - p j) :=
    prod_congr rfl fun j hj => by rw [fixTo_ne p b (ne_of_mem_erase hj)]
  rw [h]
  cases b <;> cases hx : x i <;> simp [fixTo]

/-- On the event that item `i` has the value `b`, the law is a multiple of the conditioned law.
-/
theorem outcomeProb_of_eq (p : Fin n → ℝ) (i : Fin n) (x : Fin n → Bool) :
    outcomeProb p x = (if x i = true then p i else 1 - p i) * outcomeProb (fixTo p i (x i)) x := by
  rw [outcomeProb_fixTo, ite_eq_left rfl]
  unfold outcomeProb
  rw [← mul_prod_erase univ _ (mem_univ i)]

/-- Total probability. -/
theorem outcomeProb_split (p : Fin n → ℝ) (i : Fin n) (x : Fin n → Bool) :
    outcomeProb p x =
      p i * outcomeProb (fixTo p i true) x + (1 - p i) * outcomeProb (fixTo p i false) x := by
  rw [outcomeProb_of_eq p i x, outcomeProb_fixTo, outcomeProb_fixTo, outcomeProb_fixTo]
  cases x i <;> simp

theorem outcomeProb_fixTo_of_ne (p : Fin n → ℝ) {i : Fin n} {b : Bool} {x : Fin n → Bool}
    (h : x i ≠ b) : outcomeProb (fixTo p i b) x = 0 := by
  rw [outcomeProb_fixTo, ite_eq_right h]

theorem expect_split (p : Fin n → ℝ) (i : Fin n) (F : (Fin n → Bool) → ℝ) :
    expect p F = p i * expect (fixTo p i true) F + (1 - p i) * expect (fixTo p i false) F := by
  simp only [expect, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [outcomeProb_split p i x]; ring

theorem expect_fixTo_congr (p : Fin n → ℝ) (i : Fin n) (b : Bool) {F G : (Fin n → Bool) → ℝ}
    (h : ∀ x, x i = b → F x = G x) : expect (fixTo p i b) F = expect (fixTo p i b) G := by
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x i = b
  · rw [h x hx]
  · rw [outcomeProb_fixTo_of_ne p hx, zero_mul, zero_mul]

theorem gain_fixTo_self (p w : Fin n → ℝ) (i : Fin n) (b : Bool) : gain (fixTo p i b) w i = 0 := by
  cases b <;> simp [gain, fixTo]

theorem gain_fixTo_ne (p w : Fin n → ℝ) {i j : Fin n} (b : Bool) (h : j ≠ i) :
    gain (fixTo p i b) w j = gain p w j := by
  rw [gain, gain, fixTo_ne p b h]

/-! ## Recursion for the reaching probabilities -/

theorem reach_eq_expect (p : Fin n → ℝ) (T : DTree n) (v : List Bool) :
    reach p T v = expect p (fun x => if v <+: T.route x then 1 else 0) := by
  simp only [reach, expect, mul_ite, mul_one, mul_zero]

theorem reach_nil (p : Fin n → ℝ) (T : DTree n) : reach p T [] = 1 := by
  simp [reach, sum_outcomeProb]

/-- The value `c` of item `i` has the probability `p i` or `1 - p i`. -/
theorem reach_node (p : Fin n → ℝ) (i : Fin n) (a b : DTree n) (c : Bool) (v : List Bool) :
    reach p (DTree.node i a b) (c :: v) =
      if c = true then p i * reach (fixTo p i true) a v
      else (1 - p i) * reach (fixTo p i false) b v := by
  rw [reach_eq_expect, expect_split p i]
  cases c
  · rw [expect_fixTo_congr p i true (G := fun _ => 0) (fun x hx => by simp [DTree.route, hx]),
      expect_fixTo_congr p i false (G := fun x => if v <+: b.route x then 1 else 0)
        (fun x hx => by simp [DTree.route, hx]), expect_const, ← reach_eq_expect]
    simp
  · rw [expect_fixTo_congr p i false (G := fun _ => 0) (fun x hx => by simp [DTree.route, hx]),
      expect_fixTo_congr p i true (G := fun x => if v <+: a.route x then 1 else 0)
        (fun x hx => by simp [DTree.route, hx]), expect_const, ← reach_eq_expect]
    simp

theorem outcomeProb_nonneg {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (x : Fin n → Bool) : 0 ≤ outcomeProb p x :=
  prod_nonneg fun i _ => by split_ifs <;> linarith [h0 i, h1 i]

theorem reach_nonneg {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (T : DTree n)
    (v : List Bool) : 0 ≤ reach p T v :=
  sum_nonneg fun x _ => by split_ifs <;> simp [outcomeProb_nonneg h0 h1 x]

/-! ## Recursion for the masses `M_i(T)` -/

theorem testMass_leaf (p : Fin n → ℝ) (i : Fin n) : testMass p DTree.leaf i = 0 := by
  simp [testMass, DTree.nodes]

theorem testMass_node (p : Fin n → ℝ) (j : Fin n) (a b : DTree n) (i : Fin n) :
    testMass p (DTree.node j a b) i = (if j = i then 1 else 0) +
      (p j * testMass (fixTo p j true) a i + (1 - p j) * testMass (fixTo p j false) b i) := by
  have h (c : Bool) (T : DTree n) (r : ℝ) (q : Fin n → ℝ)
      (hr : ∀ v, reach p (DTree.node j a b) (c :: v) = r * reach q T v) :
      (((T.nodes.map (fun u => (c :: u.1, u.2))).filter (fun u => u.2 = i)).map
        (fun u => reach p (DTree.node j a b) u.1)).sum = r * testMass q T i := by
    rw [List.filter_map, List.map_map, testMass, ← List.sum_map_mul_left]
    congr 1
    exact List.map_congr_left fun u _ => hr u.1
  have ha := h true a (p j) (fixTo p j true) fun v => by simp [reach_node]
  have hb := h false b (1 - p j) (fixTo p j false) fun v => by simp [reach_node]
  unfold testMass at ha hb ⊢
  rw [DTree.nodes, List.filter_cons, List.filter_append]
  by_cases hji : j = i
  · simp only [hji, decide_true, ite_true, List.map_cons, List.sum_cons, List.map_append,
      List.sum_append, reach_nil] at ha hb ⊢
    rw [ha, hb]
  · simp only [hji, decide_false, Bool.false_eq_true, ite_false, List.map_append,
      List.sum_append, zero_add] at ha hb ⊢
    rw [ha, hb]

theorem testMass_nonneg {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (T : DTree n)
    (i : Fin n) : 0 ≤ testMass p T i := by
  refine List.sum_nonneg fun r hr => ?_
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hr
  exact reach_nonneg h0 h1 T u.1

/-- An item that stands on no path is not tested. -/
theorem testMass_eq_zero (p : Fin n → ℝ) (T : DTree n) (i : Fin n) (h : ∀ l ∈ T.paths, i ∉ l) :
    testMass p T i = 0 := by
  induction T generalizing p with
  | leaf => exact testMass_leaf p i
  | node j a b iha ihb =>
    have hj : j ≠ i := by
      have hne : ∀ T : DTree n, ∃ l, l ∈ T.paths := by
        intro T
        induction T with
        | leaf => exact ⟨[], by simp [DTree.paths]⟩
        | node k a b iha _ =>
          obtain ⟨l, hl⟩ := iha
          exact ⟨k :: l, by simp [DTree.paths, hl]⟩
      obtain ⟨l, hl⟩ := hne a
      rintro rfl
      exact h (j :: l) (by simp [DTree.paths, hl]) (by simp)
    rw [testMass_node, ite_eq_right hj, iha _ fun l hl hi => h (j :: l) (by simp [DTree.paths, hl])
      (by simp [hi]), ihb _ fun l hl hi => h (j :: l) (by simp [DTree.paths, hl]) (by simp [hi])]
    ring

/-! ## Testing probabilities -/

theorem DTree.exists_path (T : DTree n) : ∃ l, l ∈ T.paths := by
  induction T with
  | leaf => exact ⟨[], by simp [paths]⟩
  | node k a b iha _ =>
    obtain ⟨l, hl⟩ := iha
    exact ⟨k :: l, by simp [paths, hl]⟩

theorem DTree.tested_mem_paths (T : DTree n) (x : Fin n → Bool) : T.tested x ∈ T.paths := by
  induction T with
  | leaf => simp [tested, paths]
  | node k a b iha ihb =>
    simp only [tested, paths, List.mem_map, List.mem_append]
    split_ifs
    · exact ⟨_, Or.inl iha, rfl⟩
    · exact ⟨_, Or.inr ihb, rfl⟩

/-- Both subtrees of a tree that tests no item twice on a path have the same property and do not test the item of
the root. -/
theorem DTree.Distinct.sub {j : Fin n} {a b : DTree n} (h : (DTree.node j a b).Distinct) :
    a.Distinct ∧ b.Distinct ∧ (∀ l ∈ a.paths, j ∉ l) ∧ ∀ l ∈ b.paths, j ∉ l := by
  have ma : ∀ l ∈ a.paths, (j :: l).Nodup := fun l hl => h _ (by simp [paths, hl])
  have mb : ∀ l ∈ b.paths, (j :: l).Nodup := fun l hl => h _ (by simp [paths, hl])
  exact ⟨fun l hl => (List.nodup_cons.1 (ma l hl)).2, fun l hl => (List.nodup_cons.1 (mb l hl)).2,
    fun l hl => (List.nodup_cons.1 (ma l hl)).1, fun l hl => (List.nodup_cons.1 (mb l hl)).1⟩

theorem treeTestProb_leaf (p : Fin n → ℝ) (i : Fin n) : treeTestProb p DTree.leaf i = 0 := by
  simp [treeTestProb, DTree.tested, expect]

theorem treeTestProb_node_self (p : Fin n → ℝ) (i : Fin n) (a b : DTree n) :
    treeTestProb p (DTree.node i a b) i = 1 := by
  simp [treeTestProb, DTree.tested, expect_const]

theorem treeTestProb_node_ne (p : Fin n → ℝ) {i j : Fin n} (h : i ≠ j) (a b : DTree n) :
    treeTestProb p (DTree.node j a b) i =
      p j * treeTestProb (fixTo p j true) a i + (1 - p j) * treeTestProb (fixTo p j false) b i := by
  unfold treeTestProb
  rw [expect_split p j]
  congr 2
  · exact expect_fixTo_congr p j true fun x hx => by simp [DTree.tested, hx, h]
  · exact expect_fixTo_congr p j false fun x hx => by simp [DTree.tested, hx, h]

theorem treeTestProb_eq (p : Fin n → ℝ) {T : DTree n} (hT : T.Distinct) (i : Fin n) :
    treeTestProb p T i = testMass p T i := by
  induction T generalizing p with
  | leaf => rw [treeTestProb_leaf, testMass_leaf]
  | node j a b iha ihb =>
    obtain ⟨ha, hb, na, nb⟩ := hT.sub
    rw [testMass_node]
    by_cases h : i = j
    · subst h
      rw [treeTestProb_node_self, testMass_eq_zero _ a i na, testMass_eq_zero _ b i nb]
      simp
    · rw [treeTestProb_node_ne p h, iha _ ha, ihb _ hb, ite_eq_right (Ne.symm h), zero_add]

/-! ## The squared error of the predictions -/

/-- The expected squared error of the predictions of `T`, that is `E Var(f | leaf)`. -/
def residual (p w : Fin n → ℝ) (T : DTree n) : ℝ :=
  expect p (fun x => (target w x - prediction p w T x) ^ 2)

theorem residual_leaf (p w : Fin n → ℝ) : residual p w DTree.leaf = ∑ i, gain p w i := by
  rw [← variance_target, residual]
  congr 1
  funext x
  simp [prediction, DTree.route, sum_outcomeProb, expect]

/-- Below a split on item `i`, the tree predicts like the subtree under the conditioned law. -/
theorem prediction_node (p w : Fin n → ℝ) (i : Fin n) (a b : DTree n) (h0 : p i ≠ 0)
    (h1 : 1 - p i ≠ 0) (x : Fin n → Bool) :
    prediction p w (DTree.node i a b) x =
      if x i = true then prediction (fixTo p i true) w a x
      else prediction (fixTo p i false) w b x := by
  have key (F : (Fin n → Bool) → ℝ) :
      (∑ y, if (DTree.node i a b).route y = (DTree.node i a b).route x then
        outcomeProb p y * F y else 0) =
      if x i = true then
        p i * ∑ y, if a.route y = a.route x then outcomeProb (fixTo p i true) y * F y else 0
      else (1 - p i) *
        ∑ y, if b.route y = b.route x then outcomeProb (fixTo p i false) y * F y else 0 := by
    cases hx : x i
    · simp only [Bool.false_eq_true, ite_false, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      cases hy : y i
      · rw [outcomeProb_of_eq p i y]
        simp [DTree.route, hx, hy, mul_assoc]
      · rw [outcomeProb_fixTo_of_ne p (b := false) (by simp [hy])]
        simp [DTree.route, hx, hy]
    · simp only [ite_true, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      cases hy : y i
      · rw [outcomeProb_fixTo_of_ne p (b := true) (by simp [hy])]
        simp [DTree.route, hx, hy]
      · rw [outcomeProb_of_eq p i y]
        simp [DTree.route, hx, hy, mul_assoc]
  have k1 := key (target w)
  have k2 := key fun _ => 1
  simp only [mul_one] at k2
  unfold prediction
  rw [k1, k2]
  split_ifs
  · exact mul_div_mul_left _ _ h0
  · exact mul_div_mul_left _ _ h1

theorem residual_node (p w : Fin n → ℝ) (i : Fin n) (a b : DTree n) (h0 : p i ≠ 0)
    (h1 : 1 - p i ≠ 0) :
    residual p w (DTree.node i a b) =
      p i * residual (fixTo p i true) w a + (1 - p i) * residual (fixTo p i false) w b := by
  unfold residual
  rw [expect_split p i]
  congr 2
  · exact expect_fixTo_congr p i true fun x hx => by simp [prediction_node p w i a b h0 h1, hx]
  · exact expect_fixTo_congr p i false fun x hx => by simp [prediction_node p w i a b h0 h1, hx]

/-- The induction behind `explainedVariance_eq`. -/
theorem residual_eq (p w : Fin n → ℝ) (T : DTree n) (hT : ∀ l ∈ T.paths, l.Nodup)
    (hp : ∀ l ∈ T.paths, ∀ i ∈ l, p i ≠ 0 ∧ 1 - p i ≠ 0) :
    residual p w T = ∑ i, gain p w i * (1 - testMass p T i) := by
  induction T generalizing p with
  | leaf => simp [residual_leaf, testMass_leaf]
  | node j a b iha ihb =>
    have ma : ∀ l ∈ a.paths, j :: l ∈ (DTree.node j a b).paths := fun l hl => by
      simp [DTree.paths, hl]
    have mb : ∀ l ∈ b.paths, j :: l ∈ (DTree.node j a b).paths := fun l hl => by
      simp [DTree.paths, hl]
    have na : ∀ l ∈ a.paths, j ∉ l := fun l hl => (List.nodup_cons.1 (hT _ (ma l hl))).1
    have nb : ∀ l ∈ b.paths, j ∉ l := fun l hl => (List.nodup_cons.1 (hT _ (mb l hl))).1
    have hj : p j ≠ 0 ∧ 1 - p j ≠ 0 := by
      have hne : ∀ T : DTree n, ∃ l, l ∈ T.paths := by
        intro T
        induction T with
        | leaf => exact ⟨[], by simp [DTree.paths]⟩
        | node k a b iha _ =>
          obtain ⟨l, hl⟩ := iha
          exact ⟨k :: l, by simp [DTree.paths, hl]⟩
      obtain ⟨l, hl⟩ := hne a
      exact hp _ (ma l hl) j (by simp)
    rw [residual_node p w j a b hj.1 hj.2,
      iha (fixTo p j true) (fun l hl => (List.nodup_cons.1 (hT _ (ma l hl))).2)
        (fun l hl i hi => by
          rw [fixTo_ne p true (fun h => na l hl (by rw [← h]; exact hi))]
          exact hp _ (ma l hl) i (by simp [hi])),
      ihb (fixTo p j false) (fun l hl => (List.nodup_cons.1 (hT _ (mb l hl))).2)
        (fun l hl i hi => by
          rw [fixTo_ne p false (fun h => nb l hl (by rw [← h]; exact hi))]
          exact hp _ (mb l hl) i (by simp [hi])), mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [testMass_node]
    by_cases hij : i = j
    · subst hij
      rw [gain_fixTo_self, gain_fixTo_self, testMass_eq_zero _ a i na, testMass_eq_zero _ b i nb]
      simp
    · rw [gain_fixTo_ne p w true hij, gain_fixTo_ne p w false hij, ite_eq_right (Ne.symm hij)]
      ring

/-- **Lemma 10 of the written proof, the gain.** The explained variance is the sum of the gains times the testing
probabilities. -/
theorem explainedVariance_eq (p w : Fin n → ℝ) {T : DTree n} (hT : T.Distinct)
    (hp : ∀ i, 0 < p i ∧ p i < 1) :
    explainedVariance p w T = ∑ i, gain p w i * treeTestProb p T i := by
  have h := residual_eq p w T hT fun _ _ i _ => ⟨(hp i).1.ne', (sub_pos.2 (hp i).2).ne'⟩
  unfold residual at h
  simp only [treeTestProb_eq p hT]
  rw [explainedVariance, h, variance_target, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem treeTestProb_nonneg {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (T : DTree n)
    (i : Fin n) : 0 ≤ treeTestProb p T i :=
  sum_nonneg fun x _ => mul_nonneg (outcomeProb_nonneg h0 h1 x) (by dsimp only; split_ifs <;> simp)

theorem explainedVariance_leaf (p w : Fin n → ℝ) : explainedVariance p w DTree.leaf = 0 := by
  have h := residual_leaf p w
  unfold residual at h
  rw [explainedVariance, h, variance_target, sub_self]

end AdaptiveTesting
