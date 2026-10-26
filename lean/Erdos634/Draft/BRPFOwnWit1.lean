import Mathlib
import Erdos634.Draft.BRPFF
import Erdos634.Draft.FluxGridWitness

/-!
# BRPFOwnWit1: hypothesis witness for the leaf `iso6` (isosceles-beta, `T = (beta, beta, 3 alpha)`), on the REAL 44-tiling

NOTE, UNAUDITED.  Credit: Beeson and Rosu (arXiv 2607.23453, Table 3 and Theorem 37), Laczkovich, Bonfioli, Paliy.
Formalization debt (non-vacuity of the own-route leaf hypotheses), not progress on the /goal outcomes.

The tiling is the certified 44-tiling (`Tiling44Bridge.dissection`, tile `8*(2,3,4)`, target `(128,128,176)`).  All four
hypotheses of the leaf `Leaves.iso6` hold for it jointly: `IrrPi alpha`, `3 alpha + 2 beta = pi`, `TileAngles D alpha beta (2 alpha + beta)`,
`TgtAngles D beta beta (3 alpha)`.  The conclusion `Excl 44` is trivial (44 is not prime), so this is a non-vacuity witness, not an exclusion.
-/

open scoped Classical

namespace Erdos634.Draft.BRPFOwnWit1

open Erdos634.Geometry Erdos634.Tiling44Bridge Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal
open Erdos634.Draft.FluxGridWitness

theorem model_gamma : M44.angleAt 1 = 2 * α44 + β44 := by
  have hsum := M44.angleAt_sum
  have h := three_α_two_β
  have ha : M44.angleAt 2 = α44 := rfl
  have hb : M44.angleAt 0 = β44 := rfl
  linarith

theorem tileAngles : TileAngles dissection α44 β44 (2 * α44 + β44) := by
  refine ⟨⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩, ?_, ?_, ?_⟩
  · exact (rfl : M44.angleAt 2 = α44)
  · exact (rfl : M44.angleAt 0 = β44)
  · exact model_gamma

theorem tgtAngles : TgtAngles dissection β44 β44 (3 * α44) :=
  ⟨1, t_angle0, t_angle1, t_angle2⟩

/-- all hypotheses of `Leaves.iso6` hold on the real 44-tiling -/
theorem iso6_hyps_witness : ∃ (D : CongruentDissection 44) (α β : ℝ), IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧
    TileAngles D α β (2 * α + β) ∧ TgtAngles D β β (3 * α) :=
  ⟨dissection, α44, β44, α44_irr, three_α_two_β, tileAngles, tgtAngles⟩

end Erdos634.Draft.BRPFOwnWit1
