import Mathlib
-- HYGIENE NOTE (2026-10-24): the irregular-branch witness for the actual Lemma 3.8 chain (`L2B7C.lem38_irr`, `L2B7F.lemma38`) is THIS file (commit 8e6dd177); commit 5c0dd684 witnesses only the parallel `Combi4.lem38_irregular`. See internal working notes.
import Erdos634.Draft.LaczFormalCombi5a
import Erdos634.Draft.LaczFormal2B7G

/-!
# Hyg2a: an IRREGULAR-branch witness for the final statements `L2B7C.lem38_irr` and `L2B7F.lemma38` (Laczkovich DCG 48 (2012), Lemma 3.8)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.8), Beeson-Zhang.  Resolves reconciliation item C2 / A5-G1.

The 6-tile tiling `Combi5.PT` of `[0,3] x [0,sqrt 3]` by 30-60-90 triangles (three 60-degree corners at (1,0), three 30-degree corners at (3,0))
is proved `IrregularIdx` for `Combi5.sg` (all three inequalities cnt0 /= cnt1 at (1,0), cnt0 /= cnt2 at (1,0), cnt1 /= cnt2 at (3,0)).
`lem38_irr_witness` applies `L2B7C.lem38_irr` to it (irregular branch of the paper-map chain).  `lemma38_irregular_witness` applies the
final theorem `L2B7F.lemma38` to `PT.C` with the parallelogram data `(O,u,w) = (v0, v1-v0, v3-v0)` (u perp w, `PT.C.region = pgramSet O u w`).

Which branch each existing witness exercises (regular = `RegularPQ`; irregular = `IrregularIdx` for some angle-preserving idx):
* `L2B7G.lemma38_witness`, `lemma38_witness_square` (2 tiles, a diagonal cut of a rectangle): REGULAR (at every point cnt0 = cnt1 for the diagonal cut).
* `Combi5a.lem38_irregular_fires` (Combi4.lem38_irregular, polygon form): IRREGULAR, but about `Combi4`, not `L2B7C.lem38_irr`.
* `Hyg2a.lem38_irr_witness`, `Hyg2a.lemma38_irregular_witness` (this file): IRREGULAR, for `L2B7C.lem38_irr` and `L2B7F.lemma38`.
* Note: `lemma38` itself does not take `idx`; it splits internally (Thm 2.1, `RegularPQ`), so "the irregular branch of lemma38" means the
  witness `PT.C` has a vertex-correspondence for which `IrregularIdx` holds, so `lem38_irr` (not the regular route) is the applicable one.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.CertCoord
  Erdos634.Draft.LaczFormal.RG Erdos634.Laczkovich.Combi5

namespace Erdos634.Laczkovich.Hyg2

open Erdos634.Laczkovich.L2B7A

theorem irregularIdx_PT : IrregularIdx PT.C sg := by
  have h01 : ∃ X, cntR PT.C sg X 0 ≠ cntR PT.C sg X 1 := by
    obtain ⟨X, hX⟩ := hirr
    exact ⟨X, by rwa [cnt_eq_cntR', cnt_eq_cntR'] at hX⟩
  refine ⟨h01, ⟨mkPt 1 0, ?_⟩, ⟨mkPt 3 0, ?_⟩⟩
  · rw [← cnt_eq_cntR', ← cnt_eq_cntR']
    refine cnt_ne_aux PT.C sg _ 0 2 ⟨0, 0, rfl, rfl⟩ ?_
    intro i v hv
    fin_cases i <;> fin_cases v <;>
      first
      | (intro h; revert h; decide)
      | (exfalso; have := mkPt_inj hv; norm_num at this)
      | (exfalso; have := mkPt_inj hv; norm_num [s3] at this)
  · rw [← cnt_eq_cntR', ← cnt_eq_cntR']
    refine cnt_ne_aux PT.C sg _ 1 2 ⟨0, 1, rfl, rfl⟩ ?_
    intro i v hv
    fin_cases i <;> fin_cases v <;>
      first
      | (intro h; revert h; decide)
      | (exfalso; have := mkPt_inj hv; norm_num at this)
      | (exfalso; have := mkPt_inj hv; norm_num [s3] at this)

theorem cos_coords (p q r : Plane) :
    Real.cos (EuclideanGeometry.angle p q r) =
      ((p 0 - q 0) * (r 0 - q 0) + (p 1 - q 1) * (r 1 - q 1)) /
        (Real.sqrt ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * Real.sqrt ((r 0 - q 0) ^ 2 + (r 1 - q 1) ^ 2)) :=
  Erdos634.Laczkovich.L2B6N.cos_angle_coords p q r

theorem model_angle0 : angleAt PT.C.model 0 = Real.pi / 3 := by
  show EuclideanGeometry.angle (mkPt 3 0) (mkPt 1 0) (mkPt (3 / 2) (s3 / 2)) = Real.pi / 3
  apply Erdos634.Laczkovich.L2B6N.angle_eq_of_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [cos_coords, Real.cos_pi_div_three]
  simp [mkPt]
  have : (3 / 2 - 1 : ℝ) ^ 2 + (s3 / 2) ^ 2 = 1 := by nlinarith [s3sq]
  rw [this]
  norm_num

theorem rectP_hpg : rectP.v 0 + rectP.v 2 = rectP.v 1 + rectP.v 3 := by
  ext i
  fin_cases i <;> simp [rectP, rectPoly, mkPt]

/-- **`L2B7C.lem38_irr` fires on an irregular tiling.** -/
theorem lem38_irr_witness :
    LegRat (Real.sin (angleAt PT.C.model 0) / Real.sin (angleAt PT.C.model 1)) (PT.P.side 3 / PT.P.side 0) := by
  have hpair := angle_pair_sum PT.C.model 0 1 2 (by decide) (by decide) (by decide) hγ
  have h0 := model_angle0
  have hlt : angleAt PT.C.model 1 < angleAt PT.C.model 0 := by
    have := Real.pi_pos
    linarith
  exact Erdos634.Laczkovich.L2B7C.lem38_irr PT rectP_hpg (hang 0) sg hidxA irregularIdx_PT 0 1 2 (by decide) (by decide) (by decide) hγ hlt

/-- **`L2B7F.lemma38` on the irregular 30-60-90 tiling of `[0,3] x [0,sqrt 3]`** (a `pgramSet` with `u ⟂ w`), with its conclusion computed. -/
theorem lemma38_irregular_witness :
    ∃ (C : CongruentRegionDissection 6) (O u w : Plane), u ≠ 0 ∧ w ≠ 0 ∧ u 0 * w 0 + u 1 * w 1 = 0 ∧
      C.region = pgramSet O u w ∧ IrregularIdx C sg ∧ angleAt C.model 2 = Real.pi / 2 ∧
      angleAt C.model 0 = Real.pi / 3 ∧
      LegRat (sideOpp C.model 0 / sideOpp C.model 1) (‖w‖ / ‖u‖) := by
  obtain ⟨hu, hw⟩ := Erdos634.Draft.LaczFormal.RG.l2b7_ne PT
  have hperp := Erdos634.Draft.LaczFormal.RG.l2b7_perp PT (hang 0)
  have hreg : PT.C.region = pgramSet (rectP.v 0) (rectP.v 1 - rectP.v 0) (rectP.v 3 - rectP.v 0) := by
    rw [PT.region_eq]; exact poly4_carrier PT.P rectP_hpg
  exact ⟨PT.C, _, _, _, hu, hw, hperp, hreg, irregularIdx_PT, hγ, model_angle0,
    Erdos634.Laczkovich.L2B7F.lemma38 PT.C _ _ _ hu hw hperp hreg 0 1 2 (by decide) (by decide) (by decide) hγ⟩

end Erdos634.Laczkovich.Hyg2

#print axioms Erdos634.Laczkovich.Hyg2.irregularIdx_PT
#print axioms Erdos634.Laczkovich.Hyg2.lem38_irr_witness
#print axioms Erdos634.Laczkovich.Hyg2.lemma38_irregular_witness
