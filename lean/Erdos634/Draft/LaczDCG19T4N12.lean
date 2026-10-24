-- Draft/LaczDCG19T4N12.lean -- DCG 19 Thm 4, true-vertex form (step 12): the square-with-a-midpoint witness: k = 5 vertices, n_true = 4, region equal to that of the 4-vertex square,
--   and the improved bound  ncard <= c * 4^6  (the k-form `thm4_simple_polygon_final` only gives c * 5^6 here).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczDCG19T4N11

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.CertCoord (mkPt mkPt_zero mkPt_one)

namespace Erdos634.Draft.LaczFormal4E

theorem sq_isTrue (i : Fin 5) : isTrue sqLoop5 i ↔ i ≠ 4 := by
  unfold isTrue
  fin_cases i <;> (simp only [sqLoop5, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, Fin.reduceSub]) <;>
    (unfold oriP; norm_num [sqV0, sqV1, sqV2, sqV3, sqV4, mkPt_zero, mkPt_one]) <;> decide

theorem nTrue_sqLoop5 : nTrue sqLoop5 = 4 := by
  unfold nTrue
  have : (Finset.univ.filter (fun i : Fin 5 => isTrue sqLoop5 i)) = Finset.univ.erase 4 := by
    ext i; simp [sq_isTrue]
  rw [this]; simp

theorem sq_hB : sqLoop5.v (Fin.last (1 + 3)) ∈ segment ℝ (sqLoop5.v (Fin.last (1 + 2)).castSucc) (sqLoop5.v 0) :=
  straight_between_last (j := 1) sqLoop5 sqV_inj (by rw [sq_isTrue]; decide)

/-- the 4-vertex loop obtained by deleting the straight vertex: the unit square. -/
noncomputable def sqLoop4 : SimpleLoop 4 := delLast (j := 1) sqLoop5 sq_hB

theorem sqLoop4_v (i : Fin 4) : sqLoop4.v i = sqV i.castSucc := rfl

theorem loopRegion_sq5_eq_sq4 : loopRegion sqLoop5 = loopRegion sqLoop4 := (loopRegion_delLast (j := 1) sqLoop5 sq_hB).symm

theorem nTrue_sqLoop4 : nTrue sqLoop4 = 4 := by
  rw [sqLoop4, nTrue_delLast (j := 1) sqLoop5 sqV_inj sq_hB (by rw [sq_isTrue]; decide), nTrue_sqLoop5]

/-- k = 5 loop vertices, n_true = 4: the true-vertex bound is `c * 4^6`. -/
theorem thm4_true_vertices_square_midpoint :
    (TriplesR (loopRegion sqLoop5)).Finite ∧ (TriplesR (loopRegion sqLoop5)).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * 4 ^ 6 := by
  obtain ⟨_, h1, h2⟩ := thm4_true_vertices sqLoop5 sqV_inj
  rw [nTrue_sqLoop5] at h2
  exact ⟨h1, h2⟩

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.thm4_true_vertices
#print axioms Erdos634.Draft.LaczFormal4E.thm4_true_vertices_Lhexagon
#print axioms Erdos634.Draft.LaczFormal4E.thm4_true_vertices_square_midpoint
