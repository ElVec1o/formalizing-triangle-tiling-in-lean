import Mathlib
import Erdos634.Draft.Wk65I
import Erdos634.Draft.Wk56E

/-!
# Wk66A: DCG 19 Theorem 3, the elongation case (atom T3-6b): an equilateral triangle on the side frame line

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3.
Our route for the residual `ElongBad` (angles only `pi/3`, `5 pi/3`, `P < R`): delete small equilateral triangles from a side of `A` (each raises `P - R` by 3) until `P = R`, then Lemma 8.
Here: `triB hu O xb L hL : ConvPoly 3`, the equilateral triangle of side `L` with base `[xb, xb + L]` on the frame line `y = 0` and apex above, the vertices being
`fpt O u (xb) 0`, `fpt O u (xb + L/2) (sqrt 3 L / 2)`, `fpt O u (xb + L) 0` (the order of the loop is counterclockwise in the plane: the frame `(u, vv u)` is clockwise);
* `triB_carrier_iff`: its filled region in frame coordinates `0 <= y <= sqrt 3 (x - xb)`, `y <= sqrt 3 (xb + L - x)`;
* `shoe_tri`: its shoelace sum is `sqrt 3 L^2 / 2 > 0`.
-/

namespace Erdos634.Draft.Wk66

open scoped Classical Fin.NatCast RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk25Shoe (shoe)

noncomputable def triX (xb L : ℝ) : Fin 3 → ℝ := ![xb, xb + L / 2, xb + L]
noncomputable def triY (L : ℝ) : Fin 3 → ℝ := ![0, Real.sqrt 3 / 2 * L, 0]

theorem sq3' : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
theorem sq3_pos' : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

theorem cross_eq_oriP (a b z : Plane) : cross2 (b - a) (z - a) = oriP a b z := by
  unfold oriP cross2; simp

noncomputable def triV (u O : Plane) (xb L : ℝ) : Fin 3 → Plane := fun j => fpt O u (triX xb L j) (triY L j)

section
variable {u : Plane} (hu : ‖u‖ = 1) (O : Plane) (xb L : ℝ) (hL : 0 < L)
include hu hL

theorem triV_left (i j : Fin 3) (h1 : j ≠ i) (h2 : j ≠ i + 1) :
    0 < cross2 (triV u O xb L (i + 1) - triV u O xb L i) (triV u O xb L j - triV u O xb L i) := by
  have hs := sq3_pos'
  rw [cross_eq_oriP]
  have key : ∀ a b c : Fin 3, oriP (triV u O xb L a) (triV u O xb L b) (triV u O xb L c) =
      (triY L b - triY L a) * (triX xb L c - triX xb L a) - (triX xb L b - triX xb L a) * (triY L c - triY L a) :=
    fun a b c => oriP_fpt O u hu _ _ _ _ _ _
  have hp : 0 < Real.sqrt 3 / 2 * L * L := by positivity
  fin_cases i <;> fin_cases j
  · exact absurd rfl h1
  · exact (h2 (by decide)).elim
  · show 0 < oriP (triV u O xb L 0) (triV u O xb L 1) (triV u O xb L 2)
    rw [key]; simp only [triX, triY]; simp; nlinarith
  · show 0 < oriP (triV u O xb L 1) (triV u O xb L 2) (triV u O xb L 0)
    rw [key]; simp only [triX, triY]; simp; nlinarith
  · exact absurd rfl h1
  · exact (h2 (by decide)).elim
  · exact (h2 (by decide)).elim
  · show 0 < oriP (triV u O xb L 2) (triV u O xb L 0) (triV u O xb L 1)
    rw [key]; simp only [triX, triY]; simp; nlinarith
  · exact absurd rfl h1

noncomputable def triB : ConvPoly 3 where
  v := triV u O xb L
  three_le := le_rfl
  left := triV_left hu O xb L hL

theorem triB_v (j : Fin 3) : (triB hu O xb L hL).v j = fpt O u (triX xb L j) (triY L j) := rfl

theorem triB_carrier_iff (z : Plane) :
    z ∈ (triB hu O xb L hL).carrier ↔
      0 ≤ fy O u z ∧ fy O u z ≤ Real.sqrt 3 * (fx O u z - xb) ∧ fy O u z ≤ Real.sqrt 3 * (xb + L - fx O u z) := by
  have hs := sq3_pos'
  have key : ∀ (a b : Fin 3), oriP (triV u O xb L a) (triV u O xb L b) z =
      (triY L b - triY L a) * (fx O u z - triX xb L a) - (triX xb L b - triX xb L a) * (fy O u z - triY L a) :=
    fun a b => oriP_fco O u hu _ _ _ _ z
  have c0 := key 0 1
  have c1 := key 1 2
  have c2 := key 2 0
  simp only [triX, triY] at c0 c1 c2
  simp only [ConvPoly.carrier, Set.mem_setOf_eq]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [cross_eq_oriP] at h0 h1 h2
    have e0 : (0 : Fin 3) + 1 = 1 := by decide
    have e1 : (1 : Fin 3) + 1 = 2 := by decide
    have e2 : (2 : Fin 3) + 1 = 0 := by decide
    rw [e0] at h0; rw [e1] at h1; rw [e2] at h2
    have g0 : 0 ≤ oriP (triV u O xb L 0) (triV u O xb L 1) z := h0
    have g1 : 0 ≤ oriP (triV u O xb L 1) (triV u O xb L 2) z := h1
    have g2 : 0 ≤ oriP (triV u O xb L 2) (triV u O xb L 0) z := h2
    rw [c0] at g0; rw [c1] at g1; rw [c2] at g2
    simp at g0 g1 g2
    refine ⟨by nlinarith, ?_, ?_⟩
    · nlinarith
    · nlinarith
  · rintro ⟨a, b, c⟩ i
    rw [cross_eq_oriP]
    fin_cases i
    · show 0 ≤ oriP (triV u O xb L 0) (triV u O xb L 1) z
      rw [c0]; simp; nlinarith
    · show 0 ≤ oriP (triV u O xb L 1) (triV u O xb L 2) z
      rw [c1]; simp; nlinarith
    · show 0 ≤ oriP (triV u O xb L 2) (triV u O xb L 0) z
      rw [c2]; simp; nlinarith

theorem shoe_tri : shoe (triB hu O xb L hL).v = Real.sqrt 3 / 2 * L * L := by
  have hs := sq3_pos'
  rw [Erdos634.Draft.Wk45A.shoe_fan]
  simp only [Fin.sum_univ_three]
  have key : ∀ a b c : Fin 3, oriP (triV u O xb L a) (triV u O xb L b) (triV u O xb L c) =
      (triY L b - triY L a) * (triX xb L c - triX xb L a) - (triX xb L b - triX xb L a) * (triY L c - triY L a) :=
    fun a b c => oriP_fpt O u hu _ _ _ _ _ _
  show oriP (triV u O xb L 0) (triV u O xb L 0) (triV u O xb L (0 + 1)) +
    oriP (triV u O xb L 0) (triV u O xb L 1) (triV u O xb L (1 + 1)) +
    oriP (triV u O xb L 0) (triV u O xb L 2) (triV u O xb L (2 + 1)) = _
  have e1 : (1 : Fin 3) + 1 = 2 := by decide
  have e2 : (2 : Fin 3) + 1 = 0 := by decide
  have e0 : (0 : Fin 3) + 1 = 1 := by decide
  rw [e0, e1, e2, key, key, key]
  simp only [triX, triY]
  simp

end

end Erdos634.Draft.Wk66
