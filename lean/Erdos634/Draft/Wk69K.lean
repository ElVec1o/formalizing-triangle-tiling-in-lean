import Mathlib
import Erdos634.Draft.Wk69J
import Erdos634.Draft.LaczFormal9y

/-!
# Wk69K: witnesses for `exist_ii_noreg`, `exist_iii_noreg` (item 15c, atom R11b)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1 (ii), (iii)).

Every hypothesis of `exist_ii_noreg` is exhibited on the 120/60 rhombus `Laczkovich9y.rhomb.P` (all four sides equal, angles `2 pi/3, pi/3, 2 pi/3, pi/3`) with the equilateral angles
`alpha = beta = gamma = pi/3` (sines all equal, hence commensurable; `gamma != pi/2`; `M - 2 = 2` angles `gamma`, the two others `1 (alpha + beta)`), and of `exist_iii_noreg` on the regular hexagon
`Wk53.hexC` (all angles `2 pi/3 = alpha + beta`, `M - 2 = 4`, the two others `2 gamma`).  The conclusion (a tiling with the angles `{pi/3, pi/3, pi/3}`) is obtained in both.
-/

namespace Erdos634.Draft.Wk69

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Laczkovich9z6 Erdos634.Laczkovich9y Erdos634.CertCoord

theorem rhomb_angle_exact : rhomb.P.angle 0 = 2 * Real.pi / 3 ∧ rhomb.P.angle 1 = Real.pi / 3 ∧ rhomb.P.angle 2 = 2 * Real.pi / 3 ∧
    rhomb.P.angle 3 = Real.pi / 3 := by
  have h3 := Erdos634.Draft.LaczFormal.RG.sqrt3_sq
  have hp := Real.pi_pos
  have c3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have c23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, c3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold ConvPoly.angle cornerAngle
    show EuclideanGeometry.angle (mkPt (-(1 / 2)) (Real.sqrt 3 / 2)) (mkPt 0 0) (mkPt 1 0) = _
    exact angle_mk _ _ _ _ _ _ 1 1 _ one_pos one_pos (by positivity) (by linarith) (by nlinarith) (by norm_num)
      (by rw [c23]; norm_num)
  · unfold ConvPoly.angle cornerAngle
    show EuclideanGeometry.angle (mkPt 0 0) (mkPt 1 0) (mkPt (1 + -(1 / 2)) (Real.sqrt 3 / 2)) = _
    exact angle_mk _ _ _ _ _ _ 1 1 _ one_pos one_pos (by positivity) (by linarith) (by norm_num) (by nlinarith)
      (by rw [c3]; norm_num)
  · unfold ConvPoly.angle cornerAngle
    show EuclideanGeometry.angle (mkPt 1 0) (mkPt (1 + -(1 / 2)) (Real.sqrt 3 / 2)) (mkPt (-(1 / 2)) (Real.sqrt 3 / 2)) = _
    exact angle_mk _ _ _ _ _ _ 1 1 _ one_pos one_pos (by positivity) (by linarith) (by nlinarith) (by norm_num)
      (by rw [c23]; nlinarith)
  · unfold ConvPoly.angle cornerAngle
    show EuclideanGeometry.angle (mkPt (1 + -(1 / 2)) (Real.sqrt 3 / 2)) (mkPt (-(1 / 2)) (Real.sqrt 3 / 2)) (mkPt 0 0) = _
    exact angle_mk _ _ _ _ _ _ 1 1 _ one_pos one_pos (by positivity) (by linarith) (by norm_num) (by nlinarith)
      (by rw [c3]; nlinarith)

theorem comm_self (x : ℝ) : Comm x x := ⟨1, 1, by norm_num, by norm_num, by ring⟩

/-- witness for (ii): the 120/60 rhombus -/
theorem exist_ii_witness : ∃ (N : ℕ) (T : PolyTiling N 4), T.P = rhomb.P ∧
    shape T.C = ({Real.pi / 3, Real.pi / 3, Real.pi / 3} : Multiset ℝ) := by
  obtain ⟨a0, a1, a2, a3⟩ := rhomb_angle_exact
  have hp := Real.pi_pos
  refine exist_ii_noreg rhomb.P (α := Real.pi / 3) (β := Real.pi / 3) (γ := Real.pi / 3) (by positivity) (by positivity) (by positivity)
    (by ring) (comm_self _) (comm_self _) (by intro h; linarith) rhomb_rational 0 2 (by decide) ?_ 1 1 ?_ ?_
  · intro k hk0 hk2
    fin_cases k
    · exact absurd rfl hk0
    · exact a1
    · exact absurd rfl hk2
    · exact a3
  · rw [a0]; push_cast; ring
  · rw [a2]; push_cast; ring

/-- witness for (iii): the regular hexagon -/
theorem exist_iii_witness : ∃ (N : ℕ) (T : PolyTiling N 6), T.P = Erdos634.Draft.Wk53.hexC ∧
    shape T.C = ({Real.pi / 3, Real.pi / 3, Real.pi / 3} : Multiset ℝ) := by
  have hp := Real.pi_pos
  refine exist_iii_noreg Erdos634.Draft.Wk53.hexC (α := Real.pi / 3) (β := Real.pi / 3) (γ := Real.pi / 3) (by positivity) (by positivity)
    (by positivity) (by ring) (comm_self _) (comm_self _) (by intro h; linarith) Erdos634.Draft.Wk68.hexC_rational 0 1 (by decide)
    (fun k _ _ => by rw [Erdos634.Draft.Wk68.hexC_angle]; ring) 2 2 ?_ ?_
  · rw [Erdos634.Draft.Wk68.hexC_angle]; push_cast; ring
  · rw [Erdos634.Draft.Wk68.hexC_angle]; push_cast; ring

/-- negative control: with `gamma = pi/2` the angle hypothesis `gamma != pi/2` fails (that is the open rectangle atom R11c) -/
theorem halfpi_excluded : ¬ (Real.pi / 2 ≠ Real.pi / 2) := fun h => h rfl

#print axioms Erdos634.Draft.Wk69.exist_ii_witness
#print axioms Erdos634.Draft.Wk69.exist_iii_witness

end Erdos634.Draft.Wk69
