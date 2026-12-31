/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Basic
public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Maxima
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trees with an initial chain and blocks

The trees of the construction. For each item one outcome counts as a success, given by `o i`. A block tests small items
of an available set `J` within a remaining capacity: a success of item `i` consumes `a i`, and a failure `z i`. A chain
tests items of a set `C` with full capacity, continues after a failure, and ends with a block after the first success
or at any other time. `blockValue` and `chainValue` are the largest weighted sums of the testing probabilities
over these finitely many trees. The lemmas at the end are the inequalities of a dynamic program.
-/

@[expose] public section

noncomputable section

namespace AdaptiveTesting

open Finset

variable {n : ℕ}

/-! ## Trees on a set of items -/

namespace DTree

/-- Every path tests only items of `J`, and no item twice. -/
def Within : DTree n → Finset (Fin n) → Prop
  | leaf, _ => True
  | node i one zero, J => i ∈ J ∧ one.Within (J.erase i) ∧ zero.Within (J.erase i)

theorem Within.mono {T : DTree n} : ∀ {J J' : Finset (Fin n)}, T.Within J → J ⊆ J' → T.Within J' := by
  induction T with
  | leaf => intro _ _ _ _; trivial
  | node i s f ihs ihf =>
    intro J J' h hJ
    exact ⟨hJ h.1, ihs h.2.1 (erase_subset_erase i hJ), ihf h.2.2 (erase_subset_erase i hJ)⟩

theorem Within.paths {T : DTree n} : ∀ {J : Finset (Fin n)}, T.Within J → ∀ l ∈ T.paths, l.Nodup ∧ ∀ i ∈ l, i ∈ J := by
  induction T with
  | leaf => intro J _ l hl; simp [DTree.paths] at hl; subst hl; simp
  | node i s f ihs ihf =>
    intro J h l hl
    simp only [DTree.paths, List.mem_map, List.mem_append] at hl
    obtain ⟨l', hl', rfl⟩ := hl
    have key : l'.Nodup ∧ ∀ k ∈ l', k ∈ J.erase i := by
      rcases hl' with h1 | h1
      · exact ihs h.2.1 l' h1
      · exact ihf h.2.2 l' h1
    refine ⟨List.nodup_cons.2 ⟨fun hi => absurd (key.2 i hi) (notMem_erase i J), key.1⟩, fun k hk => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · exact h.1
    · exact mem_of_mem_erase (key.2 k hk)

theorem Within.distinct {T : DTree n} {J : Finset (Fin n)} (h : T.Within J) : T.Distinct :=
  fun l hl => (h.paths l hl).1

theorem Within.notMem {T : DTree n} {J : Finset (Fin n)} (h : T.Within J) {i : Fin n} (hi : i ∉ J) :
    ∀ l ∈ T.paths, i ∉ l := fun l hl hil => hi ((h.paths l hl).2 i hil)

theorem Within.splits_lt {T : DTree n} : ∀ {J : Finset (Fin n)}, T.Within J → T.splits + 1 ≤ 2 ^ J.card := by
  induction T with
  | leaf => intro J _; simp [splits, Nat.one_le_two_pow]
  | node i s f ihs ihf =>
    intro J h
    have h1 := ihs h.2.1
    have h2 := ihf h.2.2
    have h3 : J.card = (J.erase i).card + 1 := by
      rw [card_erase_of_mem h.1]
      have := card_pos.2 ⟨i, h.1⟩
      omega
    rw [h3, pow_succ]
    simp only [splits]
    omega

/-- A tree that tests no item twice on a path is a tree on the set of all items. -/
theorem Distinct.within {T : DTree n} (h : T.Distinct) : T.Within univ := by
  have key : ∀ (T : DTree n) (J : Finset (Fin n)), T.Distinct → (∀ l ∈ T.paths, ∀ i ∈ l, i ∈ J) → T.Within J := by
    intro T
    induction T with
    | leaf => intro _ _ _; trivial
    | node i s f ihs ihf =>
      intro J hd hJ
      obtain ⟨d1, d2, d3, d4⟩ := hd.sub
      refine ⟨?_, ihs _ d1 fun l hl k hk => ?_, ihf _ d2 fun l hl k hk => ?_⟩
      · obtain ⟨l, hl⟩ := s.exists_path
        exact hJ (i :: l) (by simp [DTree.paths, hl]) i (by simp)
      · refine mem_erase.2 ⟨fun h => d3 l hl (h ▸ hk), hJ (i :: l) (by simp [DTree.paths, hl]) k (by simp [hk])⟩
      · refine mem_erase.2 ⟨fun h => d4 l hl (h ▸ hk), hJ (i :: l) (by simp [DTree.paths, hl]) k (by simp [hk])⟩
  exact key T univ h fun _ _ _ _ => mem_univ _

/-- There are only finitely many trees that test no item twice on a path. -/
theorem finite_distinct : {T : DTree n | T.Distinct}.Finite :=
  (finite_splits_le n (2 ^ (univ : Finset (Fin n)).card)).subset fun T (hT : T.Distinct) => by
    have := hT.within.splits_lt
    exact (Nat.le_succ _).trans this

end DTree

/-! ## The value of a tree -/

/-- The testing probabilities do not depend on the law of an item that the tree does not test. -/
theorem treeTestProb_fixTo {j : Fin n} (b : Bool) (i : Fin n) (T : DTree n) :
    ∀ p : Fin n → ℝ, (∀ l ∈ T.paths, j ∉ l) → treeTestProb (fixTo p j b) T i = treeTestProb p T i := by
  induction T with
  | leaf => intro p _; rw [treeTestProb_leaf, treeTestProb_leaf]
  | node k s f ihs ihf =>
    intro p h
    have hjk : j ≠ k := by
      obtain ⟨l, hl⟩ := s.exists_path
      rintro rfl
      exact h (j :: l) (by simp [DTree.paths, hl]) (by simp)
    by_cases hi : i = k
    · subst hi; rw [treeTestProb_node_self, treeTestProb_node_self]
    · have hs := fun q => ihs q fun l hl hj => h (k :: l) (by simp [DTree.paths, hl]) (by simp [hj])
      have hf := fun q => ihf q fun l hl hj => h (k :: l) (by simp [DTree.paths, hl]) (by simp [hj])
      have comm : ∀ c, fixTo (fixTo p j b) k c = fixTo (fixTo p k c) j b := fun c => by
        unfold fixTo; exact Function.update_comm hjk _ _ _
      rw [treeTestProb_node_ne _ hi, treeTestProb_node_ne _ hi, comm, comm, hs, hf, fixTo_ne p b (Ne.symm hjk)]

/-- The sum of the testing probabilities with the weights `γ`. -/
def treeValue (p γ : Fin n → ℝ) (T : DTree n) : ℝ := ∑ i, γ i * treeTestProb p T i

theorem treeValue_leaf (p γ : Fin n → ℝ) : treeValue p γ DTree.leaf = 0 := by
  simp [treeValue, treeTestProb_leaf]

theorem treeTestProb_within {T : DTree n} {J : Finset (Fin n)} (hT : T.Within J) (p : Fin n → ℝ) {i : Fin n}
    (hi : i ∉ J) : treeTestProb p T i = 0 := by
  rw [treeTestProb_eq p hT.distinct, testMass_eq_zero p T i (hT.notMem hi)]

theorem treeValue_node (p γ : Fin n → ℝ) {i : Fin n} {s f : DTree n} {J : Finset (Fin n)} (hs : s.Within J)
    (hf : f.Within J) (hi : i ∉ J) :
    treeValue p γ (DTree.node i s f) = γ i + (p i * treeValue p γ s + (1 - p i) * treeValue p γ f) := by
  have key : ∀ k, γ k * treeTestProb p (DTree.node i s f) k = (if k = i then γ i else 0) +
      (p i * (γ k * treeTestProb p s k) + (1 - p i) * (γ k * treeTestProb p f k)) := fun k => by
    by_cases hk : k = i
    · subst hk
      rw [treeTestProb_node_self, treeTestProb_within hs p hi, treeTestProb_within hf p hi, ite_eq_left rfl]
      ring
    · rw [treeTestProb_node_ne p hk, treeTestProb_fixTo true k s p (hs.notMem hi),
        treeTestProb_fixTo false k f p (hf.notMem hi), ite_eq_right hk]
      ring
  unfold treeValue
  rw [sum_congr rfl fun k _ => key k, sum_add_distrib, sum_add_distrib, sum_ite_eq' univ i, ite_eq_left (mem_univ i),
    mul_sum, mul_sum]

theorem treeTestProb_le_one {p : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (T : DTree n) (i : Fin n) :
    treeTestProb p T i ≤ 1 := by
  rw [← expect_const p 1]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (outcomeProb_nonneg h0 h1 x)
  dsimp only
  split_ifs <;> norm_num

theorem treeValue_nonneg {p γ : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (hγ : ∀ i, 0 ≤ γ i)
    (T : DTree n) : 0 ≤ treeValue p γ T :=
  sum_nonneg fun i _ => mul_nonneg (hγ i) (treeTestProb_nonneg h0 h1 T i)

theorem treeValue_le {p γ : Fin n → ℝ} (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (hγ : ∀ i, 0 ≤ γ i) {T : DTree n}
    {J : Finset (Fin n)} (hT : T.Within J) : treeValue p γ T ≤ ∑ i ∈ J, γ i := by
  unfold treeValue
  rw [← sum_subset (subset_univ J) fun i _ hi => by rw [treeTestProb_within hT p hi, mul_zero]]
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (hγ i) (treeTestProb_le_one h0 h1 T i)

/-! ## Chains and blocks -/

/-- A test of item `i` with the subtrees `s` after a success and `f` after a failure, where the outcome `o i` counts as
the success. -/
def mkNode (o : Fin n → Bool) (i : Fin n) (s f : DTree n) : DTree n :=
  if o i = true then DTree.node i s f else DTree.node i f s

/-- The probability of a success. -/
def succProb (p : Fin n → ℝ) (o : Fin n → Bool) (i : Fin n) : ℝ := if o i = true then p i else 1 - p i

/-- `Block o a z J r T`: the tree `T` tests small items of `J` in the capacity `r`. A success of item `i` consumes `a i`
and a failure `z i`. The size must fit before the test. -/
inductive Block (o : Fin n → Bool) (a z : Fin n → ℝ) : Finset (Fin n) → ℝ → DTree n → Prop
  | stop (J : Finset (Fin n)) (r : ℝ) : Block o a z J r DTree.leaf
  | test {J : Finset (Fin n)} {r : ℝ} {i : Fin n} {s f : DTree n} (hi : i ∈ J) (h2 : a i ≤ 1 / 2) (hr : a i ≤ r)
      (hs : Block o a z (J.erase i) (r - a i) s) (hf : Block o a z (J.erase i) (r - z i) f) :
      Block o a z J r (mkNode o i s f)

/-- `Chain o a z J C T`: the tree `T` first tests items of `C` until a success. A success of item `i` leaves a block of
capacity `1 - a i`. The chain can also end with a block of full capacity. -/
inductive Chain (o : Fin n → Bool) (a z : Fin n → ℝ) : Finset (Fin n) → Finset (Fin n) → DTree n → Prop
  | exit {J C : Finset (Fin n)} {T : DTree n} (h : Block o a z J 1 T) : Chain o a z J C T
  | test {J C : Finset (Fin n)} {i : Fin n} {s f : DTree n} (hi : i ∈ J) (hC : i ∈ C)
      (hs : Block o a z (J.erase i) (1 - a i) s) (hf : Chain o a z (J.erase i) (C.erase i) f) :
      Chain o a z J C (mkNode o i s f)

variable {o : Fin n → Bool} {a z : Fin n → ℝ}

theorem within_mkNode {J : Finset (Fin n)} {i : Fin n} {s f : DTree n} (hi : i ∈ J) (hs : s.Within (J.erase i))
    (hf : f.Within (J.erase i)) : (mkNode o i s f).Within J := by
  unfold mkNode
  split_ifs
  · exact ⟨hi, hs, hf⟩
  · exact ⟨hi, hf, hs⟩

theorem Block.within {J : Finset (Fin n)} {r : ℝ} {T : DTree n} (h : Block o a z J r T) : T.Within J := by
  induction h with
  | stop => trivial
  | test hi _ _ _ _ ihs ihf => exact within_mkNode hi ihs ihf

theorem Chain.within {J C : Finset (Fin n)} {T : DTree n} (h : Chain o a z J C T) : T.Within J := by
  induction h with
  | exit h => exact h.within
  | test hi _ hs _ ihf => exact within_mkNode hi hs.within ihf

theorem Block.mono {J : Finset (Fin n)} {r : ℝ} {T : DTree n} (h : Block o a z J r T) :
    ∀ {J' : Finset (Fin n)} {r' : ℝ}, J ⊆ J' → r ≤ r' → Block o a z J' r' T := by
  induction h with
  | stop => intro J' r' _ _; exact Block.stop _ _
  | test hi h2 hr _ _ ihs ihf =>
    intro J' r' hJ hrr
    exact Block.test (hJ hi) h2 (hr.trans hrr) (ihs (erase_subset_erase _ hJ) (by linarith))
      (ihf (erase_subset_erase _ hJ) (by linarith))

theorem Chain.mono {J C : Finset (Fin n)} {T : DTree n} (h : Chain o a z J C T) :
    ∀ {J' C' : Finset (Fin n)}, J ⊆ J' → C ⊆ C' → Chain o a z J' C' T := by
  induction h with
  | exit h => intro J' C' hJ _; exact Chain.exit (h.mono hJ le_rfl)
  | test hi hC hs _ ihf =>
    intro J' C' hJ hCC
    exact Chain.test (hJ hi) (hCC hC) (hs.mono (erase_subset_erase _ hJ) le_rfl)
      (ihf (erase_subset_erase _ hJ) (erase_subset_erase _ hCC))

/-- The largest value of a block. -/
def blockValue (p γ : Fin n → ℝ) (o : Fin n → Bool) (a z : Fin n → ℝ) (J : Finset (Fin n)) (r : ℝ) : ℝ :=
  sSup (treeValue p γ '' {T | Block o a z J r T})

/-- The largest value of a chain. -/
def chainValue (p γ : Fin n → ℝ) (o : Fin n → Bool) (a z : Fin n → ℝ) (J C : Finset (Fin n)) : ℝ :=
  sSup (treeValue p γ '' {T | Chain o a z J C T})

variable (p γ : Fin n → ℝ)

theorem blockValue_isGreatest (J : Finset (Fin n)) (r : ℝ) :
    IsGreatest (treeValue p γ '' {T | Block o a z J r T}) (blockValue p γ o a z J r) := by
  have hf : (treeValue p γ '' {T | Block o a z J r T}).Finite :=
    (DTree.finite_distinct.subset fun T (h : Block o a z J r T) => h.within.distinct).image _
  exact ⟨Set.Nonempty.csSup_mem ⟨_, _, Block.stop J r, rfl⟩ hf, fun _ h => le_csSup hf.bddAbove h⟩

theorem chainValue_isGreatest (J C : Finset (Fin n)) :
    IsGreatest (treeValue p γ '' {T | Chain o a z J C T}) (chainValue p γ o a z J C) := by
  have hf : (treeValue p γ '' {T | Chain o a z J C T}).Finite :=
    (DTree.finite_distinct.subset fun T (h : Chain o a z J C T) => h.within.distinct).image _
  exact ⟨Set.Nonempty.csSup_mem ⟨_, _, Chain.exit (Block.stop J 1), rfl⟩ hf, fun _ h => le_csSup hf.bddAbove h⟩

theorem blockValue_nonneg (J : Finset (Fin n)) (r : ℝ) : 0 ≤ blockValue p γ o a z J r := by
  rw [← treeValue_leaf p γ]
  exact (blockValue_isGreatest p γ J r).2 ⟨_, Block.stop J r, rfl⟩

theorem blockValue_mono {J J' : Finset (Fin n)} {r r' : ℝ} (hJ : J ⊆ J') (hr : r ≤ r') :
    blockValue p γ o a z J r ≤ blockValue p γ o a z J' r' := by
  obtain ⟨T, hT, h⟩ := (blockValue_isGreatest (o := o) (a := a) (z := z) p γ J r).1
  rw [← h]
  exact (blockValue_isGreatest p γ J' r').2 ⟨T, Block.mono hT hJ hr, rfl⟩

theorem chainValue_mono {J J' C C' : Finset (Fin n)} (hJ : J ⊆ J') (hC : C ⊆ C') :
    chainValue p γ o a z J C ≤ chainValue p γ o a z J' C' := by
  obtain ⟨T, hT, h⟩ := (chainValue_isGreatest (o := o) (a := a) (z := z) p γ J C).1
  rw [← h]
  exact (chainValue_isGreatest p γ J' C').2 ⟨T, Chain.mono hT hJ hC, rfl⟩

theorem blockValue_le_chainValue (J C : Finset (Fin n)) :
    blockValue p γ o a z J 1 ≤ chainValue p γ o a z J C := by
  obtain ⟨T, hT, h⟩ := (blockValue_isGreatest (o := o) (a := a) (z := z) p γ J 1).1
  rw [← h]
  exact (chainValue_isGreatest p γ J C).2 ⟨T, Chain.exit hT, rfl⟩

theorem treeValue_mkNode {i : Fin n} {s f : DTree n} {J : Finset (Fin n)} (hs : s.Within J) (hf : f.Within J)
    (hi : i ∉ J) : treeValue p γ (mkNode o i s f) =
      γ i + (succProb p o i * treeValue p γ s + (1 - succProb p o i) * treeValue p γ f) := by
  unfold mkNode succProb
  split_ifs
  · exact treeValue_node p γ hs hf hi
  · rw [treeValue_node p γ hf hs hi]; ring

/-- One test in a block. -/
theorem blockValue_step {J : Finset (Fin n)} {i : Fin n} {r : ℝ} (hi : i ∈ J) (h2 : a i ≤ 1 / 2) (hr : a i ≤ r) :
    γ i + (succProb p o i * blockValue p γ o a z (J.erase i) (r - a i) +
      (1 - succProb p o i) * blockValue p γ o a z (J.erase i) (r - z i)) ≤ blockValue p γ o a z J r := by
  obtain ⟨s, hs, es⟩ := (blockValue_isGreatest (o := o) (a := a) (z := z) p γ (J.erase i) (r - a i)).1
  obtain ⟨f, hf, ef⟩ := (blockValue_isGreatest (o := o) (a := a) (z := z) p γ (J.erase i) (r - z i)).1
  rw [← es, ← ef, ← treeValue_mkNode p γ (Block.within hs) (Block.within hf) (notMem_erase i J)]
  exact (blockValue_isGreatest p γ J r).2 ⟨_, Block.test hi h2 hr hs hf, rfl⟩

/-- One test in the chain. -/
theorem chainValue_step {J C : Finset (Fin n)} {i : Fin n} (hi : i ∈ J) (hC : i ∈ C) :
    γ i + (succProb p o i * blockValue p γ o a z (J.erase i) (1 - a i) +
      (1 - succProb p o i) * chainValue p γ o a z (J.erase i) (C.erase i)) ≤ chainValue p γ o a z J C := by
  obtain ⟨s, hs, es⟩ := (blockValue_isGreatest (o := o) (a := a) (z := z) p γ (J.erase i) (1 - a i)).1
  obtain ⟨f, hf, ef⟩ := (chainValue_isGreatest (o := o) (a := a) (z := z) p γ (J.erase i) (C.erase i)).1
  rw [← es, ← ef, ← treeValue_mkNode p γ (Block.within hs) (Chain.within hf) (notMem_erase i J)]
  exact (chainValue_isGreatest p γ J C).2 ⟨_, Chain.test hi hC hs hf, rfl⟩

end AdaptiveTesting
