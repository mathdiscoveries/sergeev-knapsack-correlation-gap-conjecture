/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Certificate
import Mathlib.Tactic.NormNum

/-!
# Data of the cover, part B

The tree `coverIJ` subdivides the cell of all pairs of loads with `I ≤ 4 s ≤ I + 1` and `J ≤ 4 m ≤ J + 1`, and gives a
policy for each part. The kernel runs the checker on it. A leaf `0 0 0 0` stands for a part outside the triangle
`s + m ≤ 1`.
-/

@[expose] public section

namespace AdaptiveTesting

namespace Cert

open Cover

/-- The policies for the loads in `[2/4, 3/4] × [1/4, 2/4]`. -/
def cover21 : Cover :=
  split (split (split (split (leaf 8 6 0 4) (leaf 8 6 0 4) (leaf 8 6 0 4) (leaf 6 6 0 4)) (split (leaf 6 6 0 4)
  (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4)) (split (leaf 8 6 0 4) (leaf 6 6 0 4) (leaf 4 2 0 16) (leaf 6 6
  0 4)) (split (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4))) (split (split (leaf 6 6 0 4)
  (split (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4)) (leaf 6 6 0 4) (split (leaf 6 6 0 4)
  (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4))) (split (split (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4)
  (leaf 6 6 0 4)) (split (leaf 6 6 0 4) (leaf 14 6 2 2) (leaf 16 6 8 0) (leaf 14 6 2 2)) (split (leaf 6 6 0 4)
  (leaf 16 6 8 0) (leaf 6 6 0 4) (leaf 16 6 8 0)) (split (leaf 16 6 8 0) (leaf 16 6 8 0) (leaf 16 6 8 0) (leaf
  16 6 8 0))) (split (split (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4)) (split (leaf 6 6 0 4)
  (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4)) (split (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0
  4)) (split (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 14 6 2 2))) (split (split (leaf 6 6 0 4) (leaf
  14 6 2 2) (leaf 14 6 2 2) (leaf 14 6 2 2)) (split (leaf 14 6 2 2) (leaf 16 6 8 0) (leaf 14 6 2 2) (leaf 14 6
  2 2)) (split (leaf 14 6 2 2) (leaf 14 6 2 2) (leaf 14 6 2 2) (leaf 14 6 2 2)) (split (leaf 14 6 2 2) (leaf 14
  6 2 2) (leaf 14 6 2 2) (leaf 16 4 8 4)))) (split (split (leaf 4 2 0 16) (leaf 4 2 0 16) (leaf 4 2 0 16) (leaf
  4 2 0 16)) (split (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 4 2 0 16) (leaf 4 2 0 16)) (split (leaf 8 6 0 4) (leaf
  8 6 0 4) (leaf 8 6 0 4) (leaf 8 6 0 4)) (split (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 8 6 0 4) (split (leaf 8 6
  0 4) (leaf 6 6 0 4) (leaf 8 6 0 4) (leaf 6 6 0 4)))) (split (split (split (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf
  6 6 0 4) (leaf 6 6 0 4)) (split (leaf 6 6 0 4) (leaf 14 6 2 2) (leaf 6 6 0 4) (leaf 14 6 2 2)) (split (leaf 6
  6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4)) (split (leaf 6 6 0 4) (leaf 14 6 2 2) (leaf 6 6 0 4)
  (leaf 14 6 2 2))) (split (split (leaf 14 6 2 2) (leaf 14 6 2 2) (leaf 16 6 6 0) (leaf 16 6 6 0)) (split (leaf
  16 6 6 0) (leaf 16 4 8 4) (leaf 16 6 6 0) (leaf 16 6 6 0)) (split (leaf 14 6 2 2) (leaf 16 6 6 0) (leaf 14 6
  2 2) (leaf 16 6 6 0)) (split (leaf 16 6 6 0) (leaf 16 6 6 0) (leaf 16 6 6 0) (leaf 16 6 6 0))) (split (split
  (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4)) (split (leaf 6 6 0 4) (leaf 14 6 2 2) (leaf 6 6
  0 4) (leaf 14 6 2 2)) (split (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4)) (split (leaf 6 6 0
  4) (leaf 14 6 2 2) (leaf 6 6 0 4) (leaf 14 6 2 2))) (split (split (leaf 14 6 2 2) (leaf 14 6 2 2) (leaf 14 6
  2 2) (leaf 14 6 2 2)) (split (leaf 16 6 6 0) (leaf 16 6 6 0) (leaf 16 6 6 0) (leaf 16 6 6 0)) (split (leaf 14
  6 2 2) (leaf 14 6 2 2) (leaf 14 6 2 2) (leaf 14 6 2 2)) (split (leaf 14 6 2 2) (leaf 16 6 6 0) (leaf 14 6 2
  2) (leaf 14 6 2 2))))) (split (split (split (split (leaf 14 6 2 2) (leaf 14 6 2 2) (leaf 14 6 2 2) (leaf 14 6
  2 2)) (leaf 14 6 2 2) (leaf 16 6 8 0) (leaf 14 6 2 2)) (split (leaf 16 6 2 2) (leaf 16 6 2 2) (leaf 16 6 2 2)
  (leaf 16 6 2 2)) (split (leaf 16 6 8 0) (leaf 16 6 8 0) (leaf 16 6 8 0) (leaf 16 6 8 0)) (split (leaf 16 6 2
  2) (leaf 16 6 2 2) (leaf 16 6 8 0) (leaf 16 6 8 0))) (split (split (leaf 16 6 2 2) (leaf 16 6 4 2) (leaf 16 6
  2 2) (leaf 16 6 4 2)) (leaf 16 6 4 2) (split (leaf 16 6 2 2) (leaf 16 6 4 2) (leaf 16 6 8 0) (leaf 0 0 0 0))
  (leaf 0 0 0 0)) (split (split (split (leaf 16 6 6 0) (leaf 14 6 2 2) (leaf 16 6 6 0) (leaf 16 6 6 0)) (leaf
  16 6 8 0) (leaf 16 6 6 0) (leaf 16 6 8 0)) (split (leaf 16 6 8 0) (leaf 16 6 8 0) (leaf 16 6 8 0) (leaf 0 0 0
  0)) (split (leaf 16 6 6 0) (leaf 16 6 6 0) (leaf 16 6 6 0) (leaf 0 0 0 0)) (leaf 0 0 0 0)) (leaf 0 0 0 0))
  (split (split (split (leaf 8 6 0 4) (leaf 8 6 0 4) (leaf 8 6 0 4) (leaf 8 6 0 4)) (split (leaf 8 6 0 4)
  (split (leaf 8 6 0 4) (leaf 8 6 0 4) (leaf 8 6 0 4) (leaf 8 6 0 4)) (leaf 8 6 0 4) (split (leaf 8 6 0 4)
  (leaf 8 6 0 4) (leaf 8 6 0 4) (leaf 8 6 0 4))) (split (leaf 10 6 0 4) (leaf 8 6 0 4) (leaf 10 6 0 4) (leaf 8
  6 0 4)) (split (leaf 8 6 0 4) (split (leaf 8 6 0 4) (leaf 8 6 0 4) (leaf 8 6 0 4) (leaf 8 6 0 4)) (leaf 8 6 0
  4) (split (leaf 8 6 0 4) (leaf 8 6 0 4) (leaf 8 6 0 4) (leaf 8 6 0 4)))) (split (split (split (leaf 6 6 0 4)
  (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4)) (split (leaf 6 6 0 4) (leaf 14 6 2 2) (leaf 6 6 0 4) (leaf 14 6
  2 2)) (split (leaf 8 6 0 4) (leaf 6 6 0 4) (leaf 8 6 0 4) (leaf 6 6 0 4)) (split (leaf 6 6 0 4) (leaf 14 6 2
  2) (leaf 6 6 0 4) (leaf 14 6 2 2))) (split (split (leaf 14 6 2 2) (leaf 14 6 2 2) (leaf 14 6 2 2) (leaf 14 6
  2 2)) (split (leaf 14 6 2 2) (leaf 14 6 2 2) (leaf 14 6 2 2) (leaf 0 0 0 0)) (split (leaf 14 6 2 2) (leaf 14
  6 2 2) (leaf 14 6 2 2) (leaf 0 0 0 0)) (leaf 0 0 0 0)) (split (split (leaf 8 6 0 4) (leaf 6 6 0 4) (leaf 8 6
  0 4) (leaf 8 6 0 4)) (split (leaf 6 6 0 4) (leaf 14 6 2 2) (leaf 6 6 0 4) (leaf 0 0 0 0)) (split (leaf 8 6 0
  4) (leaf 16 6 4 0) (leaf 16 6 4 0) (leaf 0 0 0 0)) (leaf 0 0 0 0)) (leaf 0 0 0 0)) (split (split (leaf 10 6 0
  4) (leaf 10 6 0 4) (leaf 6 4 0 12) (leaf 10 6 0 4)) (split (leaf 8 6 0 4) (leaf 8 6 0 4) (leaf 8 6 0 4) (leaf
  0 0 0 0)) (split (leaf 6 4 0 12) (leaf 10 6 0 4) (leaf 6 4 0 12) (leaf 0 0 0 0)) (leaf 0 0 0 0)) (leaf 0 0 0
  0)) (leaf 0 0 0 0)

theorem cover21_ok : coverOK cover21 5 64 32 = true := by decide +kernel

end Cert

end AdaptiveTesting
