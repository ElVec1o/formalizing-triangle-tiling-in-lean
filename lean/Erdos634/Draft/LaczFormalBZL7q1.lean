-- Draft/LaczFormalBZL7q1.lean -- Non-vacuity audit of `caseO_impossible_unc` (LaczFormalBZL7p2) against the hexagon tiling `sT7`.
-- The M = 6 hexagon (regular hexagon of side 2, 12 tiles (1,2,sqrt 7)) satisfies: alpha irrational, `TwoPiThreeData`, `¬ Comm a c`,
-- and FAILS `NoGammaCorner` (corner (2,0) of the hexagon is a gamma = 2pi/3 corner of a tile).  So it is NOT a witness of the block.
--
-- STATEMENT-LEVEL REMARK.  A witness of ALL hypotheses of `caseO_impossible_unc` (alpha irrational, `TwoPiThreeData`, `NoGammaCorner`,
-- `¬ Comm a c`) would be a polygon tiling with no gamma corner at a polygon vertex and a/c incommensurable; the conclusion of the lemma
-- (all defects `d_i` even) is the Case-E alternative of the Laczkovich/Beeson-Zhang trichotomy.  Hence a witness is a tiling in Case E
-- (all defects even, not all zero) or a counterexample to the trichotomy: the non-vacuity of the block IS the open Case E question,
-- and no witness is claimed here.  Nothing below shows the block is non-vacuous.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Thm 2.1), Beeson-Zhang (arXiv 2604.01314).
import Erdos634.Draft.LaczFormalBZL7m1
import Erdos634.Draft.LaczFormalBZL7p2

set_option maxHeartbeats 800000

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.CertCoord
open Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.CaseO

namespace Erdos634.Draft.LaczFormal.RG

theorem sT7_model : sT7.C.model = sT.C.model := rfl

/-- The hexagon satisfies `TwoPiThreeData` with (alpha, a, b, c) = (angle 0, slen 0, slen 1, slen 2). -/
theorem sT7_data : sT7.C.model.TwoPiThreeData (sT.C.model.angleAt 0) (slen sT.C 0) (slen sT.C 1) (slen sT.C 2) := by
  have hs := Erdos634.Draft.LaczFormal.angleAt_sum sT.C.model
  have hg : sT.C.model.angleAt 2 = 2 * Real.pi / 3 := sT_gamma
  exact ⟨1, rfl, rfl, by show sT.C.model.angleAt 1 = _; linarith, rfl, hg, rfl⟩

/-- The tile 5 of the hexagon tiling has its gamma vertex (index 2) at the hexagon corner (2,0), and the angle there is 2pi/3. -/
theorem sT7_gamma_corner : (shexC.tile 5).pts 2 = sT7.P.v 1 ∧ (shexC.tile 5).angleAt 2 = 2 * Real.pi / 3 := by
  have hh := iT_sq
  have h5 : shexC.tile 5 = sA1.tile 1 := rfl
  rw [h5]
  have p2 : (sA1.tile 1).pts 2 = mkPt 2 0 := by
    show mkPt _ _ = mkPt 2 0
    congr 1 <;> ring
  have p0 : (sA1.tile 1).pts 0 = mkPt 0 0 := by
    show mkPt _ _ = mkPt 0 0
    congr 1 <;> ring
  have p1 : (sA1.tile 1).pts 1 = mkPt (5 / 2) iT := by
    show mkPt _ _ = mkPt (5 / 2) iT
    congr 1 <;> ring
  refine ⟨?_, ?_⟩
  · rw [p2]; show mkPt 2 0 = Phi 2 0
    unfold Phi; congr 1 <;> simp
  · have hang : (sA1.tile 1).angleAt 2 = EuclideanGeometry.angle (mkPt 0 0) (mkPt 2 0) (mkPt (5 / 2) iT) := by
      show EuclideanGeometry.angle ((sA1.tile 1).pts 0) ((sA1.tile 1).pts 2) ((sA1.tile 1).pts 1) = _
      rw [p0, p1, p2]
    rw [hang]
    unfold EuclideanGeometry.angle
    simp only [vsub_eq_sub]
    have hh := iT_sq
    have hn : ‖mkPt (5 / 2) iT - mkPt 2 0‖ = 1 := by
      have h2 : ‖mkPt (5 / 2) iT - mkPt 2 0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
        simp [Fin.sum_univ_two, mkPt]
        nlinarith
      have := norm_nonneg (mkPt (5 / 2) iT - mkPt 2 0)
      nlinarith
    have hn1 : ‖mkPt 0 0 - mkPt 2 0‖ = 2 := by
      have h2 : ‖mkPt 0 0 - mkPt 2 0‖ ^ 2 = 4 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
        simp [Fin.sum_univ_two, mkPt]
        norm_num
      have := norm_nonneg (mkPt 0 0 - mkPt 2 0)
      nlinarith
    have hin : inner ℝ (mkPt 0 0 - mkPt 2 0) (mkPt (5 / 2) iT - mkPt 2 0) = -1 := by
      simp [PiLp.inner_apply, Fin.sum_univ_two, mkPt]
      norm_num
    unfold InnerProductGeometry.angle
    rw [hin, hn, hn1]
    have : (-1 : ℝ) / (2 * 1) = Real.cos (2 * Real.pi / 3) := by
      have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
    rw [this, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

theorem sT7_not_noGamma : ¬ NoGammaCorner sT7.C sT7.P := fun h =>
  h 1 5 2 sT7_gamma_corner.1 sT7_gamma_corner.2

/-- **Audit verdict.**  The hexagon tiling satisfies every hypothesis of `caseO_impossible_unc` except `NoGammaCorner`, which it fails. -/
theorem hex_hypotheses_verdict :
    (¬ ∃ r : ℚ, sT7.C.model.angleAt 0 = (r : ℝ) * Real.pi) ∧
    sT7.C.model.TwoPiThreeData (sT.C.model.angleAt 0) (slen sT.C 0) (slen sT.C 1) (slen sT.C 2) ∧
    ¬ Comm (slen sT.C 0) (slen sT.C 2) ∧ ¬ NoGammaCorner sT7.C sT7.P :=
  ⟨sT_alpha_irr, sT7_data, sT_notComm, sT7_not_noGamma⟩

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.hex_hypotheses_verdict
