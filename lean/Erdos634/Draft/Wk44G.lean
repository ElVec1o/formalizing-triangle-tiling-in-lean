import Mathlib
import Erdos634.Draft.Wk44F
import Erdos634.Draft.L1990NC3K
import Erdos634.Draft.Wk27L12Wit

/-!
# Wk44G: Theorem 14: witness for every hypothesis, and the literal reading of the print typo D3 (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 14), Beeson-Zhang.

Print typo D3.  The second half of the proof of Theorem 14 begins "Suppose now that `cot alpha, cot beta, cot gamma` are all algebraic over `F`" and ends "which is impossible".  Read literally this is a refutation of
"all three cotangents are algebraic over `F`", i.e. of the theorem's own conclusion; the intended hypothesis is "all transcendental".
* `thm14_all_algebraic_witness`: the literal reading is FALSE: for the L-shaped hexagon `hexLoop` tiled by the three right isosceles triangles `DL` (angles `pi/2, pi/4, pi/4`) every hypothesis of Theorem 14 holds and all three cotangents
  (`0, 1, 1`) ARE algebraic over `F0`.
* `thm14_literal_false`: hence there is no theorem of the form "for every tiling, all three cotangents algebraic over `F0` is contradictory".
* `thm14_part1_witness`: Wk44F.thm14_part1_all is not vacuous: every hypothesis (`SimpleLoop`, positive shoelace sum, proper corners, `SimRD` tiling of `loopRegion`, an algebraic cotangent) is satisfied by the same tiling.
-/

namespace Erdos634.Draft.Wk44G

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord
open Erdos634.Laczkovich.L1990A (lcot)
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk44F (F0)

theorem lcot_half_pi : lcot (Real.pi / 2) = 0 := by
  unfold Erdos634.Laczkovich.L1990A.lcot
  simp [Real.cos_pi_div_two]

theorem lcot_quarter_pi : lcot (Real.pi / 4) = 1 := by
  unfold Erdos634.Laczkovich.L1990A.lcot
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  exact div_self (by positivity)

/-- the three cotangents of the model of `DL` (a right isosceles triangle) are algebraic over `F0 hexLoop` -/
theorem thm14_all_algebraic_witness : ∀ l : Fin 3, IsAlgebraic (F0 hexLoop) (lcot (DL.model.angleAt l)) := by
  intro l
  have hm : DL.model = Erdos634.Draft.LaczFormal4.T0 := rfl
  rw [hm]
  fin_cases l
  · show IsAlgebraic _ (lcot (Erdos634.Draft.LaczFormal4.T0.angleAt 0))
    rw [Erdos634.Draft.LaczFormal4.T0_ang0, lcot_half_pi]; exact isAlgebraic_zero
  · show IsAlgebraic _ (lcot (Erdos634.Draft.LaczFormal4.T0.angleAt 1))
    rw [Erdos634.Draft.LaczFormal4.T0_ang1, lcot_quarter_pi]; exact isAlgebraic_one
  · show IsAlgebraic _ (lcot (Erdos634.Draft.LaczFormal4.T0.angleAt 2))
    rw [Erdos634.Draft.LaczFormal4.T0_ang2, lcot_quarter_pi]; exact isAlgebraic_one

/-- the literal reading of the typo ("all three algebraic is contradictory") is refuted by a concrete tiling -/
theorem thm14_literal_false :
    ¬ (∀ {m N : ℕ} (P : SimpleLoop (m + 3)) (_ : 0 < shoe P.v)
        (_ : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
        (D : Erdos634.Draft.LaczFormal.RG.SimRD N) (_ : D.region = loopRegion P),
        (∀ l : Fin 3, IsAlgebraic (F0 P) (lcot (D.model.angleAt l))) → False) := by
  intro h
  exact h hexLoop Erdos634.Draft.Wk27L12Wit.hex_shoe Erdos634.Laczkovich.L1990NC3.hexLoop_corner DL
    DL_region_eq_loopRegion thm14_all_algebraic_witness

/-- non-vacuity of `thm14_part1_all`: it applies to the L-hexagon tiling, with an algebraic cotangent -/
theorem thm14_part1_witness : ∀ b : Fin 3, IsAlgebraic (F0 hexLoop) (lcot (DL.model.angleAt b)) :=
  Erdos634.Draft.Wk44F.thm14_part1_all hexLoop Erdos634.Draft.Wk27L12Wit.hex_shoe Erdos634.Laczkovich.L1990NC3.hexLoop_corner DL
    DL_region_eq_loopRegion 0 (thm14_all_algebraic_witness 0)

end Erdos634.Draft.Wk44G

#print axioms Erdos634.Draft.Wk44G.thm14_all_algebraic_witness
#print axioms Erdos634.Draft.Wk44G.thm14_literal_false
#print axioms Erdos634.Draft.Wk44G.thm14_part1_witness
