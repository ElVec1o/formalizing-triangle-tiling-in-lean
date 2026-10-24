import Mathlib
import Erdos634.Draft.LaczFormal2B7F
import Erdos634.Draft.LaczFormal2B6N

/-!
# DCG 48 (2012), Lemma 3.8, part G: witnesses (non-vacuity of the hypotheses of `L2B7F.lemma38`)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.8), Beeson-Zhang.
`lemma38_witness`: the rectangle `1 x sqrt 3` cut along its diagonal into two `30-60-90` tiles satisfies every hypothesis of `lemma38`
(`u = (1,0)`, `w = (0,sqrt 3)` nonzero and perpendicular, region `pgramSet 0 u w`, model right angle at `1`), and the conclusion is obtained.
`lemma38_witness_square`: the same for the unit square cut along its diagonal (isosceles right triangle).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.TilePlacement Erdos634.RegionDissection Erdos634.Laczkovich.L1990Z
  Erdos634.Laczkovich.L2B7A Erdos634.Draft.LaczFormal.Thm21

namespace Erdos634.Laczkovich.L2B7G

theorem lemma38_witness :
    ∃ (C : CongruentRegionDissection 2) (O u w : Plane), u ≠ 0 ∧ w ≠ 0 ∧ u 0 * w 0 + u 1 * w 1 = 0 ∧
      C.region = pgramSet O u w ∧ angleAt C.model 1 = Real.pi / 2 ∧ angleAt C.model 0 = Real.pi / 3 ∧
      LegRat (sideOpp C.model 0 / sideOpp C.model 2) (‖w‖ / ‖u‖) := by
  obtain ⟨C, hreg, h1, h0⟩ := Erdos634.Laczkovich.L2B6N.witness_30_60_90
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hu : mkPt 1 0 ≠ 0 := by
    intro h
    have := congrArg (fun x : Plane => x 0) h
    simp at this
  have hw : mkPt 0 (Real.sqrt 3) ≠ 0 := by
    intro h
    have := congrArg (fun x : Plane => x 1) h
    simp at this
  have hperp : (mkPt 1 0) 0 * (mkPt 0 (Real.sqrt 3)) 0 + (mkPt 1 0) 1 * (mkPt 0 (Real.sqrt 3)) 1 = 0 := by simp
  have hr : C.region = pgramSet 0 (mkPt 1 0) (mkPt 0 (Real.sqrt 3)) := by
    rw [hreg, Rect_eq_pgram 1 _ one_pos h3]
  exact ⟨C, 0, _, _, hu, hw, hperp, hr, h1, h0,
    Erdos634.Laczkovich.L2B7F.lemma38 C 0 _ _ hu hw hperp hr 0 2 1 (by decide) (by decide) (by decide) h1⟩

theorem lemma38_witness_square :
    ∃ (C : CongruentRegionDissection 2) (O u w : Plane), u ≠ 0 ∧ w ≠ 0 ∧ u 0 * w 0 + u 1 * w 1 = 0 ∧
      C.region = pgramSet O u w ∧ angleAt C.model 1 = Real.pi / 2 ∧ angleAt C.model 0 = Real.pi / 4 ∧
      LegRat (sideOpp C.model 0 / sideOpp C.model 2) (‖w‖ / ‖u‖) := by
  obtain ⟨C, hreg, h1, h0⟩ := Erdos634.Laczkovich.L2B6N.witness_square
  have hu : mkPt 1 0 ≠ 0 := by
    intro h
    have := congrArg (fun x : Plane => x 0) h
    simp at this
  have hw : mkPt 0 1 ≠ 0 := by
    intro h
    have := congrArg (fun x : Plane => x 1) h
    simp at this
  have hperp : (mkPt 1 0) 0 * (mkPt 0 1) 0 + (mkPt 1 0) 1 * (mkPt 0 1) 1 = 0 := by simp
  have hr : C.region = pgramSet 0 (mkPt 1 0) (mkPt 0 1) := by
    rw [hreg, Rect_eq_pgram 1 1 one_pos one_pos]
  exact ⟨C, 0, _, _, hu, hw, hperp, hr, h1, h0,
    Erdos634.Laczkovich.L2B7F.lemma38 C 0 _ _ hu hw hperp hr 0 2 1 (by decide) (by decide) (by decide) h1⟩

end Erdos634.Laczkovich.L2B7G

#print axioms Erdos634.Laczkovich.L2B7F.lemma38
#print axioms Erdos634.Laczkovich.L2B7E.lem38_poly
#print axioms Erdos634.Laczkovich.L2B7G.lemma38_witness
#print axioms Erdos634.Laczkovich.L2B7G.lemma38_witness_square
