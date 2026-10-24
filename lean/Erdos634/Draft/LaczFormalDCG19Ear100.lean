-- Draft/LaczFormalDCG19Ear100.lean -- CLOSES audit gap G1 (internal working notes, deep pass): the L-hexagon dissection `DL` (PolyC, three right isosceles tiles TA,TB,TC)
--   has region exactly `hexSet` (Ear99Hex), hence `DL.toRegionDissection.region = loopRegion hexLoop`, and
--   `(TriplesR (loopRegion hexLoop)).Nonempty`, witnessed by the angle triple (1/2,1/4,1/4) of the right isosceles model T0.
--   So the bound `thm4_Lhexagon` is about a set that really contains an irregular dissection triple.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
--
-- STATUS NOTES (audit gaps G2, G3, G4, G6, recorded here instead of editing Ear35/55/91, which would rebuild ~65 dependent modules):
--  G2: Ear55 header "CONDITIONAL FORM, unfinished B5b" is a STALE status: `thm4_simple_polygon` there stays conditional (hypotheses E, hsum), but B5b is done.
--      Ear91 `thm4_simple_polygon_unconditional` has a free existential n (equivalent to finiteness); Ear76 `thm4_simple_polygon_of_anglesum` is superseded and carries H2.
--      The REAL final statements are Ear95 `thm4_simple_polygon_final` and Ear98 `thm4_simple_polygon_print`; the headline instances are Ear96/97/99/99Hex/100.
--  G3: the parity layer (Ear1-14, 22-23, 29, 34 `ear_cut_theorem`, 41-46 parity parts, 52) is OFF the final path; nothing downstream uses `ear_cut_theorem`, `ear_caseL`,
--      `parF_split`, `exists_ear_or_diagonal(_lex)`.  True and kernel-checked, but their audit has no bearing on the headline.
--  G4: Ear35 `subU_ne` has statement `False ∨ True` (unused hypotheses, free `w`): content-free and UNUSED by any module; it asserts nothing and must not be cited.
--  G6: heavy maxHeartbeats remain (Ear5 8e6, Ear78 1.6e6, PolyA-F/WitF 6.4e6); lowering needs edits to those files.  Not done; they build as is.  Hygiene lints
--      (unused simp args, `done` no-ops in Ear97, Ear99Hex) are warnings only.
import Erdos634.Draft.LaczFormalDCG19Ear99Hex
import Erdos634.Draft.LaczFormalDCG19WitF

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord
open Erdos634.Draft.LaczFormal4
open Erdos634.Draft.LaczFormal4E

namespace Erdos634.Draft.LaczFormal4E

/-- A tile whose vertex range equals that of `triOf u v w` has carrier `closedTri u v w`. -/
theorem carrier_of_range (T : Tri) (u v w : Plane) (hA : 0 < oriP u v w)
    (h : Set.range T.pts = Set.range (triOf u v w hA).pts) : T.carrier = closedTri u v w := by
  rw [← carrier_triOf u v w hA]
  unfold Tri.carrier
  rw [h]

theorem TA_carrier : TA.carrier = closedTri (mkPt 0 0) (mkPt 2 0) (mkPt 0 2) := by
  refine carrier_of_range _ _ _ _ (by unfold oriP; norm_num [mkPt_zero, mkPt_one]) ?_
  simp only [TA, mkTri_pts, triOf]

theorem TB_carrier : TB.carrier = closedTri (mkPt 2 1) (mkPt 1 1) (mkPt 2 0) := by
  refine carrier_of_range _ _ _ _ (by unfold oriP; norm_num [mkPt_zero, mkPt_one]) ?_
  simp only [TB, mkTri_pts, triOf]
  ext p
  simp only [Set.mem_range, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, exists_false, or_false, exists_eq_left]
  tauto

theorem TC_carrier : TC.carrier = closedTri (mkPt 1 2) (mkPt 0 2) (mkPt 1 1) := by
  refine carrier_of_range _ _ _ _ (by unfold oriP; norm_num [mkPt_zero, mkPt_one]) ?_
  simp only [TC, mkTri_pts, triOf]
  ext p
  simp only [Set.mem_range, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, exists_false, or_false, exists_eq_left]
  tauto

/-- **The region of the dissection `DL` is the L-shaped set `hexSet`.** -/
theorem DL_region_eq_hexSet : DL.toRegionDissection.region = hexSet := by
  show (⋃ i, (tiles3 i).carrier) = hexSet
  have : (⋃ i : Fin 3, (tiles3 i).carrier) = TA.carrier ∪ TB.carrier ∪ TC.carrier := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
    simp [tiles3]
    tauto
  rw [this, TA_carrier, TB_carrier, TC_carrier]
  ext x
  simp only [Set.mem_union, closedTri, hexSet, Set.mem_setOf_eq, oriP, mkPt_zero, mkPt_one]
  constructor
  · rintro ((⟨a, b, c⟩ | ⟨a, b, c⟩) | ⟨a, b, c⟩)
    all_goals
      rcases le_or_gt (x 1) 1 with hy | hy
      · left; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
      · right; refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · intro h
    rcases le_total (x 0 + x 1) 2 with h2 | h2
    · rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
      · exact Or.inl (Or.inl ⟨by linarith, by linarith, by linarith⟩)
      · exact Or.inl (Or.inl ⟨by linarith, by linarith, by linarith⟩)
    · rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
      · exact Or.inl (Or.inr ⟨by linarith, by linarith, by linarith⟩)
      · exact Or.inr ⟨by linarith, by linarith, by linarith⟩

theorem DL_region_eq_loopRegion : DL.toRegionDissection.region = loopRegion hexLoop := by
  rw [DL_region_eq_hexSet, loopRegion_hexLoop]

/-- **Witness (gap G1):** `TriplesR (loopRegion hexLoop)` is nonempty. -/
theorem triplesR_hexLoop_nonempty : (TriplesR (loopRegion hexLoop)).Nonempty := by
  rw [← DL_region_eq_loopRegion]; exact triplesR_L_nonempty

/-- The witness triple is (1/2, 1/4, 1/4). -/
theorem triplesR_hexLoop_mem_half_quarter :
    (fun l : Fin 3 => T0.angleAt l / Real.pi) = ![1/2, 1/4, 1/4] := by
  have hpi := Real.pi_pos
  funext l
  fin_cases l
  · show T0.angleAt 0 / Real.pi = 1/2
    rw [T0_ang0]; field_simp
  · show T0.angleAt 1 / Real.pi = 1/4
    rw [T0_ang1]; field_simp
  · show T0.angleAt 2 / Real.pi = 1/4
    rw [T0_ang2]; field_simp

/-- Finite, nonempty, and bounded: the full statement for the L-hexagon. -/
theorem thm4_Lhexagon_nonempty :
    (TriplesR (loopRegion hexLoop)).Finite ∧ (TriplesR (loopRegion hexLoop)).Nonempty ∧
      (TriplesR (loopRegion hexLoop)).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * 6 ^ 6 :=
  ⟨thm4_Lhexagon.1, triplesR_hexLoop_nonempty, thm4_Lhexagon.2⟩

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.DL_region_eq_hexSet
#print axioms Erdos634.Draft.LaczFormal4E.triplesR_hexLoop_nonempty
#print axioms Erdos634.Draft.LaczFormal4E.triplesR_hexLoop_mem_half_quarter
#print axioms Erdos634.Draft.LaczFormal4E.thm4_Lhexagon_nonempty
