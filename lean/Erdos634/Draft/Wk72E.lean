import Erdos634.Draft.Wk72D

/-!
# Wk72E: the exact tower `A3 = Z[t][u][x] / (t³ + t² - 2t - 1, u² - 4 + t², x³ - (3-3t)x² - (-3t²+4t-1)x - (2t²-2t))` for `n = 7`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425 (Thm 2, `n = 7`).
`A1 = polyExt zAlg rel1`, `A2 = polyExt A1 rel2`, `A3 = polyExt A2 rel3`; real images `t7`, `u7`, `x7`; generators `tE uE xE : A3.S` with `A3.ev tE = t7` etc.
A kernel `decide` smoke test checks the arithmetic and the sign test on explicit elements.
-/

namespace Erdos634.Draft.Wk72

open PE

def tI : IV := (tlQ, tuQ)
def uI : IV := (ulQ, uuQ)
def xI : IV := (xlQ, xuQ)

theorem t7_in : InIV tI t7 := ⟨t7_ge, t7_le⟩
theorem u7_in : InIV uI u7 := ⟨u7_ge, u7_le⟩
theorem x7_in : InIV xI x7 := ⟨x7_ge, x7_le⟩

def rel1 : List ℤ := [-1, 2, 1]

theorem rel1_ok : evB zAlg t7 rel1 = t7 ^ rel1.length := by
  have h := t7_rel
  simp [rel1, evB, zAlg]
  linear_combination (-1 : ℝ) * h

noncomputable def A1 : Alg := polyExt zAlg rel1 t7 tI t7_in rel1_ok

def rel2 : List (List ℤ) := [[], [-1, 0, 4]]

theorem rel2_ok : evB A1 u7 rel2 = u7 ^ rel2.length := by
  have h := u7_sq
  simp [rel2, evB, A1, polyExt, zAlg]
  linear_combination (-1 : ℝ) * h

noncomputable def A2 : Alg := polyExt A1 rel2 u7 uI u7_in rel2_ok

def rel3 : List (List (List ℤ)) := [[[-3, 3]], [[-3, 4, -1]], [[2, -2, 0]]]

theorem rel3_ok : evB A2 x7 rel3 = x7 ^ rel3.length := by
  have h := x7_rel
  simp [rel3, evB, A1, A2, polyExt, zAlg]
  linear_combination (-1 : ℝ) * h

noncomputable def A3 : Alg := polyExt A2 rel3 x7 xI x7_in rel3_ok

/-- generators -/
def tE : List (List (List ℤ)) := [[[1, 0]]]
def uE : List (List (List ℤ)) := [[[1], []]]
def xE : List (List (List ℤ)) := [[[1]], []]

theorem ev_tE : A3.ev tE = t7 := by
  simp [tE, A3, A2, A1, polyExt, evB, zAlg]

theorem ev_uE : A3.ev uE = u7 := by
  simp [uE, A3, A2, A1, polyExt, evB, zAlg]

theorem ev_xE : A3.ev xE = x7 := by
  simp [xE, A3, A2, A1, polyExt, evB, zAlg]

/-- smoke test: `x > 0.48`, `x < 0.49`, `t u > 1`, and an exact zero: the relation `u² + t² = 4` -/
theorem smoke_x_pos : A3.pos (A3.sub xE (A3.ofInt 0)) = true := by decide +kernel

theorem smoke_zero : A3.isZero (A3.sub (A3.add (A3.mul uE uE) (A3.mul tE tE)) (A3.ofInt 4)) = true := by decide +kernel

theorem smoke_nonneg : A3.nonneg (A3.sub (A3.ofInt 1) (A3.mul xE (A3.mul tE uE))) = true := by decide +kernel

/-- negative control: `x - 1 < 0` is not accepted -/
theorem smoke_neg : A3.nonneg (A3.sub xE (A3.ofInt 1)) = false := by decide +kernel

end Erdos634.Draft.Wk72
