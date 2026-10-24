-- Draft/LaczFormalDCG19Ear97.lean -- NON-VACUITY (part 2): the L-HEXAGON (0,0),(2,0),(2,1),(1,1),(1,2),(0,2) (a NON-CONVEX polygon with a reflex corner at (1,1)) as a SimpleLoop with injective vertices,
--   and `thm4_Lhexagon`, the numeric consequence of `thm4_simple_polygon_final` for k = 6.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear96

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.CertCoord (mkPt mkPt_zero mkPt_one)

namespace Erdos634.Draft.LaczFormal4E

noncomputable def hexV : Fin 6 → Plane := ![mkPt 0 0, mkPt 2 0, mkPt 2 1, mkPt 1 1, mkPt 1 2, mkPt 0 2]

theorem hexV0 : hexV 0 = mkPt 0 0 := rfl
theorem hexV1 : hexV 1 = mkPt 2 0 := rfl
theorem hexV2 : hexV 2 = mkPt 2 1 := rfl
theorem hexV3 : hexV 3 = mkPt 1 1 := rfl
theorem hexV4 : hexV 4 = mkPt 1 2 := rfl
theorem hexV5 : hexV 5 = mkPt 0 2 := rfl

theorem hexV_inj : Function.Injective hexV := by
  intro a b h
  fin_cases a <;> fin_cases b <;> (try simp only [Fin.reduceFinMk, Fin.isValue] at h) <;> first | rfl | (exfalso; have h0 := congrArg (fun p : Plane => p 0) h; have h1 := congrArg (fun p : Plane => p 1) h; revert h0 h1; norm_num [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5, mkPt_zero, mkPt_one])

noncomputable def hexLoop : SimpleLoop 6 where
  v := hexV
  three_le := by norm_num
  nonadj := by
    intro i j h1 h2 h3
    fin_cases i <;> fin_cases j <;> (try simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd] at h1 h2 h3 ⊢) <;> first
      | (exfalso; revert h1 h2 h3; decide)
      | (refine disj_of_sep _ _ _ _ (0 : ℝ) 1 (1 / 2) ?_ ?_ ?_ ?_; all_goals (norm_num [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5, mkPt_zero, mkPt_one]; done))
      | (refine disj_of_sep _ _ _ _ (0 : ℝ) 1 1 ?_ ?_ ?_ ?_; all_goals (norm_num [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5, mkPt_zero, mkPt_one]; done))
      | (refine disj_of_sep _ _ _ _ (0 : ℝ) 1 (3 / 2) ?_ ?_ ?_ ?_; all_goals (norm_num [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5, mkPt_zero, mkPt_one]; done))
      | (refine disj_of_sep _ _ _ _ (-1 : ℝ) 0 (-3 / 2) ?_ ?_ ?_ ?_; all_goals (norm_num [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5, mkPt_zero, mkPt_one]; done))
      | (refine disj_of_sep _ _ _ _ (-1 : ℝ) 0 (-1 / 2) ?_ ?_ ?_ ?_; all_goals (norm_num [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5, mkPt_zero, mkPt_one]; done))
      | (refine Disjoint.symm (disj_of_sep _ _ _ _ (0 : ℝ) 1 (1 / 2) ?_ ?_ ?_ ?_); all_goals (norm_num [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5, mkPt_zero, mkPt_one]; done))
      | (refine Disjoint.symm (disj_of_sep _ _ _ _ (0 : ℝ) 1 1 ?_ ?_ ?_ ?_); all_goals (norm_num [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5, mkPt_zero, mkPt_one]; done))
      | (refine Disjoint.symm (disj_of_sep _ _ _ _ (0 : ℝ) 1 (3 / 2) ?_ ?_ ?_ ?_); all_goals (norm_num [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5, mkPt_zero, mkPt_one]; done))
      | (refine Disjoint.symm (disj_of_sep _ _ _ _ (-1 : ℝ) 0 (-3 / 2) ?_ ?_ ?_ ?_); all_goals (norm_num [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5, mkPt_zero, mkPt_one]; done))
      | (refine Disjoint.symm (disj_of_sep _ _ _ _ (-1 : ℝ) 0 (-1 / 2) ?_ ?_ ?_ ?_); all_goals (norm_num [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5, mkPt_zero, mkPt_one]; done))
  adj := by
    intro i
    fin_cases i
    all_goals
      (try simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd])
    all_goals
      first
      | (have := corner_inter (hexV 0) (hexV 1) (hexV 2) (by unfold oriP; norm_num [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5, mkPt_zero, mkPt_one]); simpa [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5] using this)
      | (have := corner_inter (hexV 1) (hexV 2) (hexV 3) (by unfold oriP; norm_num [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5, mkPt_zero, mkPt_one]); simpa [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5] using this)
      | (have := corner_inter (hexV 2) (hexV 3) (hexV 4) (by unfold oriP; norm_num [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5, mkPt_zero, mkPt_one]); simpa [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5] using this)
      | (have := corner_inter (hexV 3) (hexV 4) (hexV 5) (by unfold oriP; norm_num [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5, mkPt_zero, mkPt_one]); simpa [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5] using this)
      | (have := corner_inter (hexV 4) (hexV 5) (hexV 0) (by unfold oriP; norm_num [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5, mkPt_zero, mkPt_one]); simpa [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5] using this)
      | (have := corner_inter (hexV 5) (hexV 0) (hexV 1) (by unfold oriP; norm_num [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5, mkPt_zero, mkPt_one]); simpa [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5] using this)

theorem thm4_Lhexagon : (TriplesR (loopRegion hexLoop)).Finite ∧ (TriplesR (loopRegion hexLoop)).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * 6 ^ 6 :=
  thm4_simple_polygon_final (by norm_num) hexLoop hexV_inj

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.thm4_Lhexagon
