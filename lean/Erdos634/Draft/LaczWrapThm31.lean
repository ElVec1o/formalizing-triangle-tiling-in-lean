import Mathlib
import Erdos634.Draft.LaczFormal9a
import Erdos634.Draft.LaczFormal1990Z3

/-!
# LaczWrap 4a: DM 140 (1995), Theorem 3.1 as one statement (2026-11-21)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Laczkovich (Discrete Math. 140 (1995), Theorem 3.1), Beeson-Zhang.  Statement-match read:
READ_LACZ_DM-Thm3.1_2026-11-21.md (two vertex-specific theorems `thm33_if_rtri_pi3`, `thm33_if_rtri_2pi3`).

`thm31`: for a rational triangle `R` with `vang R.Delta 1 = pi/3 or 2 pi/3` (the printed "beta = pi/3 or beta = 2pi/3" at the SAME
vertex), the equilateral triangle is dissected into congruent triangles whose angles are those of `R` (`Thm33If`: some
`CongruentDissection N`, `Equilateral`, tile angles = `(vang 0, vang 1, vang 2)` in some order).  The `2 pi/3` case at vertex 1 is the
existing vertex-2 theorem applied to `R.rot.rot` followed by the permutation of the angle triple.
Reading of the conclusion (unchanged from the existing theorems): "congruent triangles similar to Delta" is stated as "tile angles = the
angles of Delta", equivalent for triangles (AAA); the literal `scaleTri` form is NOT proved here.
Non-vacuity: `thm31_witness`: a rational triangle (tile (3,5,7) relabelled) with `vang 1 = 2 pi/3`, so the second disjunct is inhabited.
-/

open scoped Classical
open EuclideanGeometry Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement Erdos634.Draft.TheoremPConditional
  Erdos634.LaczL35 Erdos634.LaczL22 Erdos634.LaczThm33If

namespace Erdos634.Draft.LaczWrapThm31

theorem vang_rot (R : RTri) (k : Fin 3) : vang R.rot.Δ k = vang R.Δ (finRotate 3 k) :=
  Erdos634.Laczkovich.L1990Z3.angleAt_relabel R.Δ (finRotate 3) k

theorem vang_rot2 (R : RTri) (k : Fin 3) : vang R.rot.rot.Δ k = vang R.Δ (k + 2) := by
  rw [vang_rot, vang_rot]
  congr 1
  revert k; decide

/-- **DM 140, Theorem 3.1 (printed form).** -/
theorem thm31 (R : RTri) (hβ : vang R.Δ 1 = Real.pi / 3 ∨ vang R.Δ 1 = 2 * Real.pi / 3) :
    Thm33If (vang R.Δ 0) (vang R.Δ 1) (vang R.Δ 2) := by
  rcases hβ with h | h
  · exact thm33_if_rtri_pi3 R h
  · have hz : vang R.rot.rot.Δ 2 = 2 * Real.pi / 3 := by
      rw [vang_rot2]
      have e : (2 : Fin 3) + 2 = 1 := by decide
      rw [e]; exact h
    have h' := thm33_if_rtri_2pi3 R.rot.rot hz
    rw [vang_rot2, vang_rot2, vang_rot2] at h'
    have e0 : (0 : Fin 3) + 2 = 2 := by decide
    have e1 : (1 : Fin 3) + 2 = 0 := by decide
    have e2 : (2 : Fin 3) + 2 = 1 := by decide
    rw [e0, e1, e2] at h'
    exact h'.swap.swap23

/-- non-vacuity: a rational triangle (the tile `(3,5,7)`, relabelled) with the angle `2 pi/3` at vertex 1. -/
theorem thm31_witness : ∃ R : RTri, vang R.Δ 1 = 2 * Real.pi / 3 ∧
    Thm33If (vang R.Δ 0) (vang R.Δ 1) (vang R.Δ 2) := by
  obtain ⟨R0, ra, rb, rc⟩ := exists_RTri_rat 3 5 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hk : Real.cos (vang R0.Δ 2) = -1 / 2 := by
    rw [cos_vang2 R0, ra, rb, rc]; norm_num
  have hcos2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  have hpi := Real.pi_pos
  have hz : vang R0.Δ 2 = 2 * Real.pi / 3 :=
    angle_eq_of_cos (angle_nonneg _ _ _) (angle_le_pi _ _ _) (by positivity) (by linarith) (by rw [hk, hcos2])
  have h1 : vang R0.rot.Δ 1 = 2 * Real.pi / 3 := by
    rw [vang_rot]
    have e : finRotate 3 (1 : Fin 3) = 2 := by decide
    rw [e]; exact hz
  exact ⟨R0.rot, h1, thm31 R0.rot (Or.inr h1)⟩

end Erdos634.Draft.LaczWrapThm31

#print axioms Erdos634.Draft.LaczWrapThm31.vang_rot
#print axioms Erdos634.Draft.LaczWrapThm31.thm31
#print axioms Erdos634.Draft.LaczWrapThm31.thm31_witness
