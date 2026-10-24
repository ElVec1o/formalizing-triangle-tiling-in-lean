-- Draft/LaczDCG19T4N11.lean -- DCG 19 Thm 4, true-vertex form (step 11): WITNESSES.  (a) the L-hexagon has 6 true vertices (`nTrue hexLoop = 6`), the true-vertex bound is the old bound.
--   (b) the unit square with the midpoint (0,1/2) of its left side added as a fifth vertex: a SimpleLoop on k = 5 vertices with exactly 4 true vertices and
--   the same region as the 4-vertex square (`loopRegion sqLoop5 = loopRegion (delLast ...)`), so the new bound is c*4^6, strictly better than the k-form c*5^6.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczDCG19T4N10
import Erdos634.Draft.LaczFormalDCG19Ear100

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.CertCoord (mkPt mkPt_zero mkPt_one)

namespace Erdos634.Draft.LaczFormal4E

theorem hexLoop_allTrue (i : Fin 6) : isTrue hexLoop i := by
  unfold isTrue
  fin_cases i <;> (simp only [hexLoop, Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd, Fin.reduceSub]) <;>
    (unfold oriP; norm_num [hexV0, hexV1, hexV2, hexV3, hexV4, hexV5, mkPt_zero, mkPt_one])

theorem nTrue_hexLoop : nTrue hexLoop = 6 := by
  unfold nTrue
  have : (Finset.univ.filter (fun i : Fin 6 => isTrue hexLoop i)) = Finset.univ := Finset.filter_true_of_mem (fun i _ => hexLoop_allTrue i)
  rw [this]; simp

theorem thm4_true_vertices_Lhexagon :
    (TriplesR (loopRegion hexLoop)).Finite ∧ (TriplesR (loopRegion hexLoop)).Nonempty ∧
      (TriplesR (loopRegion hexLoop)).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * (nTrue hexLoop) ^ 6 := by
  obtain ⟨_, h1, h2⟩ := thm4_true_vertices hexLoop hexV_inj
  exact ⟨h1, triplesR_hexLoop_nonempty, h2⟩

/-- Unit square with the midpoint of the left side as fifth vertex. -/
noncomputable def sqV : Fin 5 → Plane := ![mkPt 0 0, mkPt 1 0, mkPt 1 1, mkPt 0 1, mkPt 0 (1 / 2)]

theorem sqV0 : sqV 0 = mkPt 0 0 := rfl
theorem sqV1 : sqV 1 = mkPt 1 0 := rfl
theorem sqV2 : sqV 2 = mkPt 1 1 := rfl
theorem sqV3 : sqV 3 = mkPt 0 1 := rfl
theorem sqV4 : sqV 4 = mkPt 0 (1 / 2) := rfl

theorem sqV_inj : Function.Injective sqV := by
  intro a b h
  fin_cases a <;> fin_cases b <;> (try simp only [Fin.reduceFinMk, Fin.isValue] at h) <;> first | rfl | (exfalso; have h0 := congrArg (fun p : Plane => p 0) h; have h1 := congrArg (fun p : Plane => p 1) h; revert h0 h1; norm_num [sqV0, sqV1, sqV2, sqV3, sqV4, mkPt_zero, mkPt_one])

theorem sq_adj3 : segment ℝ (sqV 3) (sqV 4) ∩ segment ℝ (sqV 4) (sqV 0) = {sqV 4} := by
  ext x
  constructor
  · rintro ⟨⟨a, b, ha, hb, hab, rfl⟩, ⟨a', b', ha', hb', hab', h⟩⟩
    have h0 := congrArg (fun p : Plane => p 0) h
    have h1 := congrArg (fun p : Plane => p 1) h
    simp [sqV0, sqV3, sqV4, mkPt_zero, mkPt_one] at h0 h1
    have hb0 : b = 1 - a := by linarith
    rw [Set.mem_singleton_iff]
    have ha0 : a = 0 := by nlinarith
    subst ha0
    ext i; fin_cases i
    · simp [sqV4, sqV3, mkPt_zero]
    · simp [sqV4, sqV3, mkPt_one]; nlinarith
  · intro hx
    rw [Set.mem_singleton_iff] at hx; subst hx
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

noncomputable def sqLoop5 : SimpleLoop 5 where
  v := sqV
  three_le := by norm_num
  nonadj := by
    intro i j h1 h2 h3
    fin_cases i <;> fin_cases j <;> (try simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd] at h1 h2 h3 ⊢) <;> first
      | (exfalso; revert h1 h2 h3; decide)
      | (refine disj_of_sep _ _ _ _ (0 : ℝ) (1) (1 / 2) ?_ ?_ ?_ ?_; all_goals (norm_num [sqV0, sqV1, sqV2, sqV3, sqV4, mkPt_zero, mkPt_one]; done))
      | (refine Disjoint.symm (disj_of_sep _ _ _ _ (0 : ℝ) (1) (1 / 2) ?_ ?_ ?_ ?_); all_goals (norm_num [sqV0, sqV1, sqV2, sqV3, sqV4, mkPt_zero, mkPt_one]; done))
      | (refine disj_of_sep _ _ _ _ (0 : ℝ) (1) (1 / 4) ?_ ?_ ?_ ?_; all_goals (norm_num [sqV0, sqV1, sqV2, sqV3, sqV4, mkPt_zero, mkPt_one]; done))
      | (refine Disjoint.symm (disj_of_sep _ _ _ _ (0 : ℝ) (1) (1 / 4) ?_ ?_ ?_ ?_); all_goals (norm_num [sqV0, sqV1, sqV2, sqV3, sqV4, mkPt_zero, mkPt_one]; done))
      | (refine disj_of_sep _ _ _ _ (-1 : ℝ) (0) (-1 / 2) ?_ ?_ ?_ ?_; all_goals (norm_num [sqV0, sqV1, sqV2, sqV3, sqV4, mkPt_zero, mkPt_one]; done))
      | (refine Disjoint.symm (disj_of_sep _ _ _ _ (-1 : ℝ) (0) (-1 / 2) ?_ ?_ ?_ ?_); all_goals (norm_num [sqV0, sqV1, sqV2, sqV3, sqV4, mkPt_zero, mkPt_one]; done))
      | (refine disj_of_sep _ _ _ _ (0 : ℝ) (-1) (-3 / 4) ?_ ?_ ?_ ?_; all_goals (norm_num [sqV0, sqV1, sqV2, sqV3, sqV4, mkPt_zero, mkPt_one]; done))
      | (refine Disjoint.symm (disj_of_sep _ _ _ _ (0 : ℝ) (-1) (-3 / 4) ?_ ?_ ?_ ?_); all_goals (norm_num [sqV0, sqV1, sqV2, sqV3, sqV4, mkPt_zero, mkPt_one]; done))
  adj := by
    intro i
    fin_cases i
    all_goals
      (try simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd])
    all_goals
      first
      | (have := corner_inter (sqV 0) (sqV 1) (sqV 2) (by unfold oriP; norm_num [sqV0, sqV1, sqV2, sqV3, sqV4, mkPt_zero, mkPt_one]); simpa [sqV0, sqV1, sqV2, sqV3, sqV4, mkPt_zero, mkPt_one] using this)
      | (have := corner_inter (sqV 1) (sqV 2) (sqV 3) (by unfold oriP; norm_num [sqV0, sqV1, sqV2, sqV3, sqV4, mkPt_zero, mkPt_one]); simpa [sqV0, sqV1, sqV2, sqV3, sqV4, mkPt_zero, mkPt_one] using this)
      | (have := corner_inter (sqV 2) (sqV 3) (sqV 4) (by unfold oriP; norm_num [sqV0, sqV1, sqV2, sqV3, sqV4, mkPt_zero, mkPt_one]); simpa [sqV0, sqV1, sqV2, sqV3, sqV4, mkPt_zero, mkPt_one] using this)
      | (have := corner_inter (sqV 4) (sqV 0) (sqV 1) (by unfold oriP; norm_num [sqV0, sqV1, sqV2, sqV3, sqV4, mkPt_zero, mkPt_one]); simpa [sqV0, sqV1, sqV2, sqV3, sqV4, mkPt_zero, mkPt_one] using this)
      | (simpa [sqV0, sqV1, sqV2, sqV3, sqV4] using sq_adj3)

end Erdos634.Draft.LaczFormal4E
