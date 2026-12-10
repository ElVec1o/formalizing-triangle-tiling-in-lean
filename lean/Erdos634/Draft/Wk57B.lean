import Mathlib
import Erdos634.Draft.Wk57A
import Erdos634.Draft.Wk47G

/-!
# Wk57B: witness and negative control for `Wk57A.thm14_straight` (2026-11-26)

NOTE, UNAUDITED beyond the build.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 14), Beeson-Zhang (`hexLoop`, `DL`).

The L-hexagon `hexLoop` = (0,0),(2,0),(2,1),(1,1),(1,2),(0,2) with the extra vertex (0,1) (midpoint of its last side, a straight angle)
appended: `hex7`, a `SimpleLoop 7` with injective vertices, tiled by the three right isosceles triangles `DL`.
* `hex7_region`: `loopRegion hex7 = DL.region` (via `loopRegion_delLast`).
* `hex7_not_corner`: vertex 6 has `oriP = 0`, so `Wk47I.thm14_simple` does NOT apply (the class is strictly larger).
* `thm14_hex7`: `thm14_straight` applied (all hypotheses exhibited).
-/

namespace Erdos634.Draft.Wk57B

open scoped Classical Fin.NatCast
open Erdos634.Geometry
open Erdos634.Laczkovich.L1990A (lcot)
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.CertCoord (mkPt mkPt_zero mkPt_one)

noncomputable def hV : Fin 7 → Plane := ![mkPt 0 0, mkPt 2 0, mkPt 2 1, mkPt 1 1, mkPt 1 2, mkPt 0 2, mkPt 0 1]

theorem hV0 : hV 0 = mkPt 0 0 := rfl
theorem hV1 : hV 1 = mkPt 2 0 := rfl
theorem hV2 : hV 2 = mkPt 2 1 := rfl
theorem hV3 : hV 3 = mkPt 1 1 := rfl
theorem hV4 : hV 4 = mkPt 1 2 := rfl
theorem hV5 : hV 5 = mkPt 0 2 := rfl
theorem hV6 : hV 6 = mkPt 0 1 := rfl

theorem hV_inj : Function.Injective hV := by
  intro a b h
  fin_cases a <;> fin_cases b <;> (try simp only [Fin.reduceFinMk, Fin.isValue] at h) <;> first | rfl | (exfalso; have h0 := congrArg (fun p : Plane => p 0) h; have h1 := congrArg (fun p : Plane => p 1) h; revert h0 h1; norm_num [hV0, hV1, hV2, hV3, hV4, hV5, hV6, mkPt_zero, mkPt_one])

theorem hV_adj5 : segment ℝ (hV 5) (hV 6) ∩ segment ℝ (hV 6) (hV 0) = {hV 6} := by
  ext x
  constructor
  · rintro ⟨⟨a, b, ha, hb, hab, rfl⟩, ⟨a', b', ha', hb', hab', h⟩⟩
    have h0 := congrArg (fun p : Plane => p 0) h
    have h1 := congrArg (fun p : Plane => p 1) h
    simp [hV0, hV5, hV6, mkPt_zero, mkPt_one] at h0 h1
    rw [Set.mem_singleton_iff]
    have hb0 : b = 1 - a := by linarith
    have ha0 : a = 0 := by nlinarith
    subst ha0
    ext i; fin_cases i
    · simp [hV6, hV5, mkPt_zero]
    · simp [hV6, hV5, mkPt_one]; nlinarith
  · intro hx
    rw [Set.mem_singleton_iff] at hx; subst hx
    exact ⟨right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩

noncomputable def hex7 : SimpleLoop 7 where
  v := hV
  three_le := by norm_num
  nonadj := by
    intro i j h1 h2 h3
    fin_cases i <;> fin_cases j <;> (try simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd] at h1 h2 h3 ⊢) <;> first
      | (exfalso; revert h1 h2 h3; decide)
      | (refine disj_of_sep _ _ _ _ (0 : ℝ) 1 (1 / 2) ?_ ?_ ?_ ?_; all_goals (norm_num [hV0, hV1, hV2, hV3, hV4, hV5, hV6, mkPt_zero, mkPt_one]; done))
      | (refine disj_of_sep _ _ _ _ (0 : ℝ) 1 1 ?_ ?_ ?_ ?_; all_goals (norm_num [hV0, hV1, hV2, hV3, hV4, hV5, hV6, mkPt_zero, mkPt_one]; done))
      | (refine disj_of_sep _ _ _ _ (0 : ℝ) 1 (3 / 2) ?_ ?_ ?_ ?_; all_goals (norm_num [hV0, hV1, hV2, hV3, hV4, hV5, hV6, mkPt_zero, mkPt_one]; done))
      | (refine disj_of_sep _ _ _ _ (-1 : ℝ) 0 (-3 / 2) ?_ ?_ ?_ ?_; all_goals (norm_num [hV0, hV1, hV2, hV3, hV4, hV5, hV6, mkPt_zero, mkPt_one]; done))
      | (refine disj_of_sep _ _ _ _ (-1 : ℝ) 0 (-1 / 2) ?_ ?_ ?_ ?_; all_goals (norm_num [hV0, hV1, hV2, hV3, hV4, hV5, hV6, mkPt_zero, mkPt_one]; done))
      | (refine Disjoint.symm (disj_of_sep _ _ _ _ (0 : ℝ) 1 (1 / 2) ?_ ?_ ?_ ?_); all_goals (norm_num [hV0, hV1, hV2, hV3, hV4, hV5, hV6, mkPt_zero, mkPt_one]; done))
      | (refine Disjoint.symm (disj_of_sep _ _ _ _ (0 : ℝ) 1 1 ?_ ?_ ?_ ?_); all_goals (norm_num [hV0, hV1, hV2, hV3, hV4, hV5, hV6, mkPt_zero, mkPt_one]; done))
      | (refine Disjoint.symm (disj_of_sep _ _ _ _ (0 : ℝ) 1 (3 / 2) ?_ ?_ ?_ ?_); all_goals (norm_num [hV0, hV1, hV2, hV3, hV4, hV5, hV6, mkPt_zero, mkPt_one]; done))
      | (refine Disjoint.symm (disj_of_sep _ _ _ _ (-1 : ℝ) 0 (-3 / 2) ?_ ?_ ?_ ?_); all_goals (norm_num [hV0, hV1, hV2, hV3, hV4, hV5, hV6, mkPt_zero, mkPt_one]; done))
      | (refine Disjoint.symm (disj_of_sep _ _ _ _ (-1 : ℝ) 0 (-1 / 2) ?_ ?_ ?_ ?_); all_goals (norm_num [hV0, hV1, hV2, hV3, hV4, hV5, hV6, mkPt_zero, mkPt_one]; done))
  adj := by
    intro i
    fin_cases i
    all_goals
      (try simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceAdd])
    all_goals
      first
      | (have := corner_inter (hV 0) (hV 1) (hV 2) (by unfold oriP; norm_num [hV0, hV1, hV2, hV3, hV4, hV5, hV6, mkPt_zero, mkPt_one]); simpa [hV0, hV1, hV2, hV3, hV4, hV5, hV6] using this)
      | (have := corner_inter (hV 1) (hV 2) (hV 3) (by unfold oriP; norm_num [hV0, hV1, hV2, hV3, hV4, hV5, hV6, mkPt_zero, mkPt_one]); simpa [hV0, hV1, hV2, hV3, hV4, hV5, hV6] using this)
      | (have := corner_inter (hV 2) (hV 3) (hV 4) (by unfold oriP; norm_num [hV0, hV1, hV2, hV3, hV4, hV5, hV6, mkPt_zero, mkPt_one]); simpa [hV0, hV1, hV2, hV3, hV4, hV5, hV6] using this)
      | (have := corner_inter (hV 3) (hV 4) (hV 5) (by unfold oriP; norm_num [hV0, hV1, hV2, hV3, hV4, hV5, hV6, mkPt_zero, mkPt_one]); simpa [hV0, hV1, hV2, hV3, hV4, hV5, hV6] using this)
      | (have := corner_inter (hV 4) (hV 5) (hV 6) (by unfold oriP; norm_num [hV0, hV1, hV2, hV3, hV4, hV5, hV6, mkPt_zero, mkPt_one]); simpa [hV0, hV1, hV2, hV3, hV4, hV5, hV6] using this)
      | (have := corner_inter (hV 6) (hV 0) (hV 1) (by unfold oriP; norm_num [hV0, hV1, hV2, hV3, hV4, hV5, hV6, mkPt_zero, mkPt_one]); simpa [hV0, hV1, hV2, hV3, hV4, hV5, hV6] using this)
      | (simpa [hV0, hV1, hV2, hV3, hV4, hV5, hV6] using hV_adj5)

theorem hex7_v (i : Fin 7) : hex7.v i = hV i := rfl

theorem hV6_between : hex7.v (Fin.last (3 + 3)) ∈ segment ℝ (hex7.v (Fin.last (3 + 2)).castSucc) (hex7.v 0) := by
  refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  ext i; fin_cases i
  · simp [hex7_v, hV0, hV5, hV6, mkPt_zero]
  · simp [hex7_v, hV0, hV5, hV6, mkPt_one]

theorem hex7_delLast_v : (delLast (j := 3) hex7 hV6_between).v = Erdos634.Draft.LaczFormal4E.hexLoop.v := by
  funext i
  fin_cases i <;> rfl

theorem hex7_region : loopRegion hex7 = loopRegion Erdos634.Draft.LaczFormal4E.hexLoop := by
  rw [← loopRegion_delLast (j := 3) hex7 hV6_between]
  unfold loopRegion
  rw [hex7_delLast_v]

/-- The region of the 7-vertex loop (with a straight vertex) is the one tiled by `DL`. -/
theorem DL_region_hex7 : Erdos634.Draft.LaczFormal4.DL.region = loopRegion hex7 := by
  rw [hex7_region]
  exact Erdos634.Draft.LaczFormal4E.DL_region_eq_loopRegion

/-- NEGATIVE CONTROL (strictness of the extension): vertex 6 of `hex7` is straight, so `hcorner` of `Wk47I.thm14_simple` FAILS. -/
theorem hex7_not_corner : ¬ (∀ i : Fin 7, oriP (hex7.v (i - 1)) (hex7.v i) (hex7.v (i + 1)) ≠ 0) := by
  intro h
  apply h 6
  have e1 : (6 : Fin 7) - 1 = 5 := by decide
  have e2 : (6 : Fin 7) + 1 = 0 := by decide
  rw [e1, e2]
  show oriP (hV 5) (hV 6) (hV 0) = 0
  unfold oriP
  norm_num [hV0, hV5, hV6, mkPt_zero, mkPt_one]

/-- WITNESS: Theorem 14 for a polygon WITH a straight vertex, tiled by `DL`. -/
theorem thm14_hex7 : ∀ l : Fin 3, IsAlgebraic (Erdos634.Draft.Wk57A.Fall hex7)
    (lcot (Erdos634.Draft.LaczFormal4.DL.model.angleAt l)) :=
  Erdos634.Draft.Wk57A.thm14_straight hex7 hV_inj Erdos634.Draft.LaczFormal4.DL DL_region_hex7

end Erdos634.Draft.Wk57B

#print axioms Erdos634.Draft.Wk57B.hex7
#print axioms Erdos634.Draft.Wk57B.hex7_region
#print axioms Erdos634.Draft.Wk57B.DL_region_hex7
#print axioms Erdos634.Draft.Wk57B.hex7_not_corner
#print axioms Erdos634.Draft.Wk57B.thm14_hex7
