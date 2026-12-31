/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdaptiveDecisionTreesProveSergeevSharpKnapsack.Certificate
import Mathlib.Tactic.NormNum

/-!
# Data of the cover, part A

The tree `coverIJ` subdivides the cell of all pairs of loads with `I ≤ 4 s ≤ I + 1` and `J ≤ 4 m ≤ J + 1`, and gives a
policy for each part. The kernel runs the checker on it. A leaf `0 0 0 0` stands for a part outside the triangle
`s + m ≤ 1`.
-/

@[expose] public section

namespace AdaptiveTesting

namespace Cert

open Cover

/-- The policies for the loads in `[0/4, 1/4] × [0/4, 1/4]`. -/
def cover00 : Cover :=
  split (split (split (leaf 16 16 16 16) (leaf 16 16 16 16) (leaf 16 16 16 16) (leaf 16 16 16 16)) (split (leaf
  16 16 16 16) (leaf 4 16 14 16) (leaf 4 6 12 16) (leaf 4 2 10 16)) (split (leaf 16 16 16 16) (leaf 16 14 16
  16) (leaf 16 0 16 16) (leaf 16 0 16 16)) (leaf 4 4 14 16)) (split (leaf 4 10 14 16) (leaf 4 10 14 16) (leaf 4
  6 14 16) (leaf 6 6 14 16)) (split (leaf 16 0 16 16) (leaf 16 2 16 16) (leaf 16 0 16 14) (leaf 14 0 16 16))
  (split (leaf 12 4 16 16) (leaf 8 6 16 16) (leaf 8 4 16 16) (leaf 6 6 16 16))

theorem cover00_ok : coverOK cover00 5 0 0 = true := by decide +kernel

/-- The policies for the loads in `[0/4, 1/4] × [1/4, 2/4]`. -/
def cover01 : Cover :=
  split (leaf 6 6 14 16) (leaf 8 6 14 16) (split (leaf 8 6 16 16) (leaf 8 6 16 16) (leaf 6 6 16 16) (leaf 8 6
  16 14)) (split (leaf 8 6 16 16) (leaf 8 6 16 16) (leaf 8 6 16 14) (leaf 10 6 12 10))

theorem cover01_ok : coverOK cover01 5 0 32 = true := by decide +kernel

/-- The policies for the loads in `[0/4, 1/4] × [2/4, 3/4]`. -/
def cover02 : Cover :=
  split (split (leaf 10 4 10 16) (leaf 10 4 10 16) (leaf 8 6 12 16) (leaf 10 6 10 12)) (split (leaf 10 4 10 16)
  (leaf 14 4 2 8) (leaf 12 6 6 8) (leaf 12 8 6 4)) (split (leaf 8 6 14 16) (leaf 12 6 8 8) (leaf 10 6 12 10)
  (leaf 12 6 6 6)) (split (leaf 12 6 2 6) (leaf 10 8 4 4) (leaf 12 8 4 2) (leaf 12 8 4 2))

theorem cover02_ok : coverOK cover02 5 0 64 = true := by decide +kernel

/-- The policies for the loads in `[0/4, 1/4] × [3/4, 4/4]`. -/
def cover03 : Cover :=
  split (split (leaf 12 8 4 4) (leaf 12 8 4 4) (leaf 12 8 4 4) (leaf 14 8 2 2)) (split (leaf 14 8 0 2) (leaf 14
  8 0 2) (leaf 14 8 0 2) (leaf 0 0 0 0)) (split (leaf 12 8 2 2) (leaf 12 8 0 2) (leaf 12 8 4 2) (leaf 0 0 0 0))
  (leaf 0 0 0 0)

theorem cover03_ok : coverOK cover03 5 0 96 = true := by decide +kernel

/-- The policies for the loads in `[1/4, 2/4] × [0/4, 1/4]`. -/
def cover10 : Cover :=
  split (split (leaf 10 0 16 16) (leaf 10 0 16 16) (split (leaf 8 0 16 16) (leaf 16 0 16 8) (leaf 8 0 16 16)
  (leaf 14 0 16 8)) (split (leaf 16 0 16 8) (leaf 14 0 16 10) (leaf 14 2 16 8) (leaf 12 2 16 10))) (split (leaf
  10 0 16 16) (split (leaf 14 4 16 10) (leaf 12 4 16 12) (leaf 12 4 16 10) (leaf 12 4 16 10)) (split (leaf 14 0
  16 10) (leaf 12 4 16 10) (leaf 4 0 0 16) (leaf 6 0 0 16)) (split (leaf 10 6 16 10) (leaf 12 6 16 8) (split
  (leaf 6 0 0 16) (leaf 6 0 0 16) (leaf 6 0 0 16) (leaf 14 4 16 6)) (split (leaf 12 4 16 8) (leaf 12 4 16 8)
  (leaf 14 4 16 6) (leaf 12 4 16 8)))) (split (split (leaf 2 0 0 16) (leaf 4 0 0 16) (leaf 2 2 0 14) (leaf 4 2
  0 14)) (split (leaf 4 0 0 16) (split (leaf 6 0 0 16) (leaf 6 0 0 16) (leaf 4 2 0 14) (leaf 4 2 0 14)) (leaf 4
  2 0 14) (leaf 4 2 0 14)) (split (leaf 2 2 0 16) (leaf 2 2 0 16) (leaf 2 2 0 16) (leaf 2 2 0 16)) (split (leaf
  2 2 0 16) (leaf 2 2 0 16) (leaf 2 2 0 16) (leaf 2 2 0 16))) (split (split (split (leaf 6 0 0 16) (leaf 6 0 0
  16) (leaf 4 2 0 14) (leaf 4 2 0 14)) (split (leaf 6 0 0 16) (leaf 4 2 0 14) (leaf 4 2 0 14) (leaf 4 2 0 14))
  (leaf 4 2 0 14) (split (leaf 6 2 0 14) (leaf 6 2 0 14) (leaf 6 2 0 14) (leaf 6 2 0 14))) (split (split (leaf
  4 2 0 14) (leaf 4 2 0 14) (leaf 4 2 0 14) (leaf 4 2 0 14)) (split (leaf 4 2 0 14) (leaf 4 2 0 14) (leaf 4 2 0
  14) (leaf 4 2 0 14)) (split (leaf 6 2 0 14) (leaf 6 2 0 14) (leaf 6 2 0 14) (leaf 6 2 0 14)) (split (leaf 6 2
  0 14) (leaf 6 2 0 14) (leaf 6 2 0 14) (leaf 6 2 0 14))) (split (split (leaf 6 2 0 14) (leaf 6 2 0 14) (leaf 2
  2 0 16) (leaf 2 2 0 16)) (split (leaf 6 2 0 14) (leaf 6 2 0 14) (leaf 2 2 0 16) (leaf 2 2 0 16)) (leaf 2 2 0
  16) (leaf 2 2 0 16)) (split (split (leaf 6 2 0 14) (leaf 6 2 0 14) (leaf 6 4 0 10) (leaf 6 4 0 10)) (split
  (leaf 6 2 0 14) (leaf 6 2 0 14) (leaf 6 4 0 10) (leaf 6 4 0 10)) (split (leaf 2 2 0 16) (leaf 2 2 0 16) (leaf
  2 2 0 16) (leaf 2 2 0 16)) (split (leaf 2 2 0 16) (leaf 6 4 0 10) (leaf 2 2 0 16) (leaf 6 4 0 10))))

theorem cover10_ok : coverOK cover10 5 32 0 = true := by decide +kernel

/-- The policies for the loads in `[1/4, 2/4] × [1/4, 2/4]`. -/
def cover11 : Cover :=
  split (split (split (leaf 12 4 16 12) (leaf 10 6 14 10) (leaf 10 6 16 10) (leaf 10 6 16 10)) (split (leaf 10
  6 14 10) (leaf 10 6 14 10) (leaf 10 6 16 10) (leaf 8 8 16 10)) (split (leaf 10 6 16 10) (leaf 10 6 16 10)
  (split (leaf 12 4 16 8) (leaf 12 4 16 8) (leaf 10 6 16 8) (leaf 10 6 16 8)) (split (leaf 12 4 16 8) (leaf 12
  6 14 6) (leaf 10 6 16 8) (leaf 10 6 16 8))) (split (split (leaf 10 6 16 10) (leaf 10 6 14 8) (leaf 10 6 14 8)
  (leaf 10 6 14 8)) (leaf 10 6 14 8) (split (leaf 12 6 14 6) (leaf 12 6 14 6) (leaf 10 6 16 8) (leaf 10 6 16
  8)) (split (leaf 14 6 12 4) (leaf 10 6 16 8) (leaf 14 4 12 6) (leaf 8 6 0 4)))) (split (split (leaf 10 6 14
  10) (leaf 10 6 14 10) (leaf 10 6 12 8) (leaf 10 6 12 8)) (split (leaf 10 6 10 8) (leaf 10 6 10 8) (leaf 10 6
  12 8) (leaf 12 6 10 6)) (split (leaf 10 6 14 8) (leaf 12 6 12 6) (split (leaf 10 6 10 6) (leaf 10 6 2 4)
  (leaf 8 6 0 4) (leaf 8 6 0 4)) (split (leaf 10 6 2 4) (leaf 10 6 2 4) (leaf 8 6 0 4) (leaf 8 6 0 4))) (split
  (leaf 12 8 10 2) (leaf 10 6 0 4) (leaf 10 6 2 4) (leaf 12 6 6 4))) (split (split (split (leaf 4 2 0 14) (leaf
  10 6 16 8) (leaf 6 2 0 14) (leaf 6 2 0 14)) (split (leaf 10 6 16 8) (leaf 10 6 16 8) (split (leaf 6 2 0 14)
  (leaf 10 6 0 4) (leaf 6 2 0 14) (leaf 10 6 0 4)) (split (leaf 10 6 0 4) (leaf 10 6 0 4) (leaf 10 6 0 4) (leaf
  8 6 0 4))) (split (leaf 6 2 0 14) (leaf 6 2 0 14) (leaf 6 2 0 14) (leaf 6 2 0 14)) (split (leaf 6 2 0 14)
  (leaf 8 6 0 4) (leaf 6 2 0 14) (leaf 8 6 0 4))) (split (split (leaf 10 6 16 8) (leaf 8 6 0 4) (leaf 8 6 0 4)
  (leaf 8 6 0 4)) (split (leaf 8 6 0 4) (leaf 10 8 14 4) (leaf 8 6 0 4) (leaf 6 6 0 4)) (split (leaf 8 6 0 4)
  (leaf 8 6 0 4) (leaf 8 6 0 4) (leaf 6 6 0 4)) (split (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0
  4))) (split (split (leaf 6 2 0 14) (leaf 6 2 0 14) (leaf 6 4 0 10) (leaf 6 2 0 14)) (split (leaf 6 2 0 14)
  (leaf 6 2 0 14) (leaf 6 2 0 14) (leaf 6 6 0 4)) (split (leaf 6 4 0 10) (leaf 6 4 0 10) (leaf 8 6 0 4) (leaf 8
  6 0 4)) (split (leaf 6 4 0 10) (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4))) (split (split (leaf 6 6 0 4)
  (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4)) (split (leaf 6 6 0 4) (split (leaf 6 6 0 4) (leaf 6 6 0 4)
  (leaf 6 6 0 4) (leaf 6 6 0 4)) (split (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4)) (split
  (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4))) (split (leaf 6 6 0 4) (split (leaf 6 6 0 4)
  (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4)) (leaf 6 6 0 4) (split (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0
  4) (leaf 6 6 0 4))) (split (split (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4)) (split (leaf 6
  6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4)) (split (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4)
  (leaf 6 6 0 4)) (split (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4))))) (split (split (split
  (leaf 8 6 0 4) (leaf 8 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4)) (split (leaf 8 6 0 4) (leaf 8 6 0 4) (leaf 8 6 0
  4) (leaf 8 6 0 4)) (split (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4)) (split (leaf 12 6 12
  4) (leaf 8 6 0 4) (leaf 6 6 0 4) (leaf 8 6 0 4))) (split (leaf 8 6 0 4) (leaf 12 6 8 4) (leaf 8 6 0 4) (leaf
  16 6 6 2)) (split (split (leaf 14 6 10 2) (leaf 14 6 10 2) (split (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0
  4) (leaf 6 6 0 4)) (leaf 6 6 0 4)) (split (leaf 14 6 10 2) (leaf 14 6 10 2) (leaf 6 6 0 4) (leaf 14 6 8 2))
  (split (split (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4) (leaf 6 6 0 4)) (leaf 6 6 0 4) (split (leaf 6 6 0
  4) (leaf 6 6 0 4) (leaf 14 6 2 2) (leaf 14 6 2 2)) (leaf 6 6 0 4)) (split (leaf 16 6 2 2) (leaf 16 6 2 2)
  (leaf 16 6 2 2) (leaf 16 6 2 2))) (split (split (leaf 16 6 4 2) (leaf 16 6 4 2) (leaf 14 6 8 2) (leaf 16 6 4
  2)) (leaf 16 6 6 2) (split (leaf 14 6 8 2) (leaf 16 6 4 2) (leaf 16 6 2 2) (leaf 16 6 4 2)) (leaf 16 6 6 2)))

theorem cover11_ok : coverOK cover11 5 32 32 = true := by decide +kernel

/-- The policies for the loads in `[1/4, 2/4] × [2/4, 3/4]`. -/
def cover12 : Cover :=
  split (split (split (leaf 12 6 10 6) (leaf 12 6 8 6) (leaf 12 6 10 6) (leaf 14 6 6 4)) (leaf 12 6 8 6) (split
  (leaf 10 6 0 4) (leaf 12 6 2 4) (leaf 10 6 0 4) (leaf 12 8 6 0)) (split (leaf 14 8 6 0) (leaf 14 8 6 0) (leaf
  12 8 6 0) (leaf 12 8 6 0))) (split (leaf 14 8 2 0) (leaf 0 8 0 0) (leaf 12 8 4 0) (leaf 0 0 0 0)) (split
  (split (leaf 10 6 0 4) (leaf 12 8 8 0) (leaf 10 6 0 4) (leaf 12 6 0 4)) (split (leaf 12 8 8 0) (leaf 10 8 6
  0) (leaf 12 6 0 4) (leaf 0 0 0 0)) (split (leaf 16 6 6 2) (leaf 12 6 0 4) (leaf 16 6 6 2) (leaf 0 0 0 0))
  (leaf 0 0 0 0)) (leaf 0 0 0 0)

theorem cover12_ok : coverOK cover12 5 32 64 = true := by decide +kernel

/-- The policies for the loads in `[2/4, 3/4] × [0/4, 1/4]`. -/
def cover20 : Cover :=
  split (split (leaf 2 2 0 16) (split (leaf 4 2 0 16) (leaf 2 2 0 16) (leaf 4 2 0 16) (leaf 4 2 0 16)) (leaf 0
  4 0 16) (split (leaf 2 4 0 14) (leaf 4 2 0 16) (leaf 2 4 0 14) (leaf 2 4 0 14))) (split (split (leaf 2 2 0
  16) (leaf 2 2 0 16) (leaf 4 2 0 16) (leaf 4 2 0 16)) (split (split (leaf 4 2 0 16) (leaf 4 2 0 16) (leaf 4 2
  0 16) (leaf 4 2 0 16)) (split (leaf 4 2 0 16) (leaf 8 6 0 4) (leaf 4 2 0 16) (leaf 8 6 0 4)) (split (leaf 4 2
  0 16) (leaf 4 2 0 16) (leaf 4 2 0 16) (leaf 4 2 0 16)) (split (leaf 4 2 0 16) (leaf 8 6 0 4) (leaf 4 2 0 16)
  (leaf 4 2 0 16))) (split (leaf 4 2 0 16) (leaf 4 2 0 16) (leaf 6 4 0 12) (leaf 4 4 0 12)) (split (leaf 4 2 0
  16) (split (leaf 4 2 0 16) (leaf 4 2 0 16) (leaf 4 2 0 16) (leaf 4 2 0 16)) (split (leaf 4 4 0 12) (leaf 4 4
  0 12) (leaf 4 4 0 12) (leaf 4 4 0 12)) (split (leaf 10 6 0 4) (leaf 8 6 0 4) (leaf 10 6 0 4) (leaf 8 6 0
  4)))) (split (leaf 0 4 0 16) (split (leaf 2 4 0 14) (leaf 2 4 0 14) (leaf 2 4 0 14) (leaf 2 4 0 14)) (leaf 0
  4 0 16) (leaf 2 4 0 14)) (split (split (leaf 6 4 0 12) (leaf 6 4 0 12) (leaf 2 4 0 14) (leaf 6 4 0 12))
  (split (split (leaf 6 4 0 12) (leaf 6 4 0 12) (leaf 6 4 0 12) (leaf 6 4 0 12)) (split (leaf 10 6 0 4) (leaf
  10 6 0 4) (leaf 10 6 0 4) (leaf 10 6 0 4)) (split (leaf 6 4 0 12) (leaf 6 4 0 12) (leaf 6 4 0 12) (leaf 6 4 0
  12)) (split (leaf 6 4 0 12) (leaf 10 6 0 4) (leaf 6 4 0 12) (leaf 10 6 0 4))) (split (leaf 2 4 0 14) (leaf 2
  4 0 14) (leaf 2 4 0 14) (leaf 2 4 0 14)) (split (split (leaf 4 6 0 6) (leaf 6 4 0 12) (leaf 4 6 0 6) (leaf 6
  4 0 12)) (split (leaf 6 4 0 12) (leaf 6 4 0 12) (leaf 6 4 0 12) (leaf 6 4 0 12)) (split (leaf 4 6 0 6) (leaf
  4 6 0 6) (leaf 4 6 0 6) (leaf 4 6 0 6)) (split (leaf 6 4 0 12) (leaf 6 4 0 12) (leaf 16 6 2 2) (leaf 16 6 2
  2))))

theorem cover20_ok : coverOK cover20 5 64 0 = true := by decide +kernel

/-- The policies for the loads in `[3/4, 4/4] × [0/4, 1/4]`. -/
def cover30 : Cover :=
  split (split (leaf 2 4 0 16) (leaf 0 4 0 16) (leaf 2 4 0 16) (leaf 0 4 0 16)) (split (split (leaf 4 4 0 14)
  (leaf 4 4 0 14) (leaf 6 4 0 14) (leaf 4 4 0 14)) (split (leaf 2 4 0 14) (split (leaf 16 6 2 2) (leaf 16 6 2
  2) (leaf 16 6 2 2) (leaf 0 0 0 0)) (leaf 4 4 0 14) (leaf 0 0 0 0)) (split (leaf 0 4 0 16) (leaf 6 4 0 14)
  (leaf 0 4 0 16) (leaf 0 0 0 0)) (leaf 0 0 0 0)) (split (leaf 2 4 0 16) (leaf 2 4 0 16) (leaf 2 4 0 16) (leaf
  0 0 0 0)) (leaf 0 0 0 0)

theorem cover30_ok : coverOK cover30 5 96 0 = true := by decide +kernel

end Cert

end AdaptiveTesting
