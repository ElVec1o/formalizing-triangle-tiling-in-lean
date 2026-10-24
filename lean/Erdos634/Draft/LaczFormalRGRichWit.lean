import Mathlib
-- Draft/LaczFormalRGRichWit.lean -- RICHER WITNESS (audit closing task C1/C2, 2026-10-24).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Sect. 9), Beeson-Zhang, Beeson, Rosu, Paliy.
-- The 6-tile tiling `Combi5.PT` of [0,3] x sqrt3 by 30-60-90 triangles has the vertices (1,0) and (2,sqrt3) in the INTERIOR of a side of the boundary rectangle
-- (a vertex inside an edge, three 60-degree corners).  We instantiate `bdy_step_status` (RGBdy4) on it, at U = (1,0), t = 1/3, with real walk tiles
-- C = ((1,0),(0,s),(0,0)) (arriving along the bottom edge from (0,0)) and A = ((1,0),(3,0),(3/2,s/2)) (leaving to (3,0)).
-- Hypotheses discharged (all genuinely): HasFansC, hidx, hidxA, NotComb(a,b,c)=(sqrt3,1,2), a<>b, a<>c, HalfPar (PROVED for the irregular sg), both TriSteps.
-- The conclusion is the iff  (dist U1 U = sqrt3) <-> (dist U U2 = sqrt3)  with dist U1 U = 1, dist U U2 = 2: BOTH sides false (so this exercises the lemma but its conclusion is not discriminating here).
import Erdos634.Draft.LaczFormalHyg2a
import Erdos634.Draft.LaczFormalRGBdy4

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.CertCoord
  Erdos634.Draft.LaczFormal.RG Erdos634.Laczkovich.Combi5

namespace Erdos634.Laczkovich.RichWit

theorem mkPt_eq_iff {a b c d : ℝ} : mkPt a b = mkPt c d ↔ a = c ∧ b = d :=
  ⟨mkPt_inj, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩

theorem s3ne : s3 ≠ 0 := s3pos.ne'
theorem s3h1 : (0:ℝ) ≠ s3 / 2 := by have := s3pos; intro h; linarith
theorem s3h2 : s3 ≠ s3 / 2 := by have := s3pos; intro h; linarith
theorem s3h3 : s3 / 2 ≠ s3 := fun h => s3h2 h.symm

noncomputable def Pt : Fin 6 → Fin 3 → Plane := ![![mkPt 1 0, mkPt 3 0, mkPt (3 / 2) (s3 / 2)], ![mkPt 1 0, mkPt (3 / 2) (s3 / 2), mkPt 0 s3],
  ![mkPt 1 0, mkPt 0 s3, mkPt 0 0], ![mkPt 2 s3, mkPt 0 s3, mkPt (3 / 2) (s3 / 2)], ![mkPt 2 s3, mkPt (3 / 2) (s3 / 2), mkPt 3 0],
  ![mkPt 2 s3, mkPt 3 0, mkPt 3 s3]]

def S : Fin 6 → Fin 3 → Fin 3 := ![![0, 1, 2], ![0, 2, 1], ![0, 1, 2], ![0, 1, 2], ![0, 2, 1], ![0, 1, 2]]

theorem tl_pts (i : Fin 6) (v : Fin 3) : (tl i).pts v = Pt i v := by
  fin_cases i <;> fin_cases v <;> rfl

theorem sg_tab (i : Fin 6) (v : Fin 3) : sg i v = S i v := by
  fin_cases i <;> fin_cases v <;> decide

theorem cnt_eq (X : Plane) (l : Fin 3) :
    cnt PT.C sg X l = ∑ i : Fin 6, ∑ v : Fin 3, if (Pt i v = X ∧ S i v = l) then 1 else 0 := by
  simp only [cnt, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => ?_
  rw [show (PT.C.tile i).pts v = Pt i v from tl_pts i v, sg_tab]

/-- the corner counts at the vertex (1,0) -/
theorem cnt_10 (l : Fin 3) : cnt PT.C sg (mkPt 1 0) l = if l = 0 then 3 else 0 := by
  rw [cnt_eq]
  fin_cases l <;> simp [Fin.sum_univ_succ, Pt, S, mkPt_eq_iff, s3ne, s3ne.symm, -Finset.sum_boole] <;> norm_num [s3h1, s3h2, s3h3]

theorem cnt_30 (l : Fin 3) : cnt PT.C sg (mkPt 3 0) l = if l = 1 then 3 else 0 := by
  rw [cnt_eq]
  fin_cases l <;> simp [Fin.sum_univ_succ, Pt, S, mkPt_eq_iff, s3ne, s3ne.symm, -Finset.sum_boole] <;> norm_num [s3h1, s3h2, s3h3]

theorem cnt_mid (l : Fin 3) : cnt PT.C sg (mkPt (3 / 2) (s3 / 2)) l = if l = 2 then 4 else 0 := by
  rw [cnt_eq]
  fin_cases l <;> simp [Fin.sum_univ_succ, Pt, S, mkPt_eq_iff, s3ne, s3ne.symm, -Finset.sum_boole] <;> norm_num [s3h1, s3h2, s3h3]

theorem cnt_0s (l : Fin 3) : cnt PT.C sg (mkPt 0 s3) l = if l = 1 then 3 else 0 := by
  rw [cnt_eq]
  fin_cases l <;> simp [Fin.sum_univ_succ, Pt, S, mkPt_eq_iff, s3ne, s3ne.symm, -Finset.sum_boole] <;> norm_num [s3h1, s3h2, s3h3]

theorem cnt_00 (l : Fin 3) : cnt PT.C sg (mkPt 0 0) l = if l = 2 then 1 else 0 := by
  rw [cnt_eq]
  fin_cases l <;> simp [Fin.sum_univ_succ, Pt, S, mkPt_eq_iff, s3ne, s3ne.symm, -Finset.sum_boole] <;> norm_num [s3h1, s3h2, s3h3]

theorem cnt_2s (l : Fin 3) : cnt PT.C sg (mkPt 2 s3) l = if l = 0 then 3 else 0 := by
  rw [cnt_eq]
  fin_cases l <;> simp [Fin.sum_univ_succ, Pt, S, mkPt_eq_iff, s3ne, s3ne.symm, -Finset.sum_boole] <;> norm_num [s3h1, s3h2, s3h3]

theorem cnt_3s (l : Fin 3) : cnt PT.C sg (mkPt 3 s3) l = if l = 2 then 1 else 0 := by
  rw [cnt_eq]
  fin_cases l <;> simp [Fin.sum_univ_succ, Pt, S, mkPt_eq_iff, s3ne, s3ne.symm, -Finset.sum_boole] <;> norm_num [s3h1, s3h2, s3h3]

theorem Pt_cases (i : Fin 6) (v : Fin 3) : Pt i v = mkPt 1 0 ∨ Pt i v = mkPt 3 0 ∨ Pt i v = mkPt (3 / 2) (s3 / 2) ∨ Pt i v = mkPt 0 s3 ∨
    Pt i v = mkPt 0 0 ∨ Pt i v = mkPt 2 s3 ∨ Pt i v = mkPt 3 s3 := by
  fin_cases i <;> fin_cases v <;> simp [Pt]

theorem ha0 : PT.C.model.angleAt 0 = Real.pi / 3 := Erdos634.Laczkovich.Hyg2.model_angle0
theorem ha2 : PT.C.model.angleAt 2 = Real.pi / 2 := hγ
theorem ha1 : PT.C.model.angleAt 1 = Real.pi / 6 := by
  have h := Erdos634.Draft.LaczFormal.angleAt_sum PT.C.model
  rw [ha0, ha2] at h
  linarith

/-- **`HalfPar` holds for the IRREGULAR index `sg` of the 6-tile tiling `PT`** (the parity hypothesis of `bdy_step_status` is satisfiable on an irregular dissection). -/
theorem halfPar_PT : HalfPar PT.C sg := by
  intro X hX
  by_cases hv : ∃ i v, Pt i v = X
  · obtain ⟨i, v, h⟩ := hv
    rcases Pt_cases i v with h' | h' | h' | h' | h' | h' | h' <;> rw [h'] at h <;> subst h <;>
      simp [Fin.sum_univ_three, cnt_10, cnt_30, cnt_mid, cnt_0s, cnt_00, cnt_2s, cnt_3s, ha0, ha1, ha2] at hX ⊢ <;>
      first | done | (exfalso; linarith [Real.pi_pos])
  · exfalso
    have h0 : ∀ l, cnt PT.C sg X l = 0 := fun l => by
      rw [cnt_eq]
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun v _ => if_neg (fun h => hv ⟨i, v, h.1⟩)
    simp [Fin.sum_univ_three, h0] at hX
    linarith [Real.pi_pos]

theorem slen0 : slen PT.C 0 = s3 := by
  show dist (tA.pts 1) (tA.pts 2) = s3
  have h := dA12
  rw [← Real.sqrt_sq dist_nonneg, h]
theorem slen1 : slen PT.C 1 = 1 := by
  show dist (tA.pts 2) (tA.pts 0) = 1
  have h := dA20
  rw [← Real.sqrt_sq dist_nonneg, h]; simp
theorem slen2 : slen PT.C 2 = 2 := by
  show dist (tA.pts 0) (tA.pts 1) = 2
  have h := dA01
  rw [← Real.sqrt_sq dist_nonneg, h]
  rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem PT_notComb : NotComb (slen PT.C 0) (slen PT.C 1) (slen PT.C 2) := by
  rw [slen0, slen1, slen2]; exact notComb_sqrt3

theorem s3_ne_one : s3 ≠ 1 := by
  intro h; have := s3pos; have h2 : s3 * s3 = 3 := s3sq; rw [h] at h2; norm_num at h2
theorem s3_ne_two : s3 ≠ 2 := by
  intro h; have h2 : s3 * s3 = 3 := s3sq; rw [h] at h2; norm_num at h2

theorem hU : ((1 - (1 / 3 : ℝ)) • PT.P.v 0 + (1 / 3 : ℝ) • PT.P.v (0 + 1)) = mkPt 1 0 := by
  ext j; fin_cases j <;> simp [PT, rectP, rectPoly, mkPt] <;> norm_num

theorem hd : toV2 (PT.P.e 0) = (3, 0) := by
  simp [Erdos634.Draft.LaczFormal.Thm21.ConvPoly.e, toV2, PT, rectP, rectPoly, mkPt]

/-- **`bdy_step_status` on a tiling with a vertex INSIDE a boundary edge**: `U = (1,0)` is interior to the bottom side `[(0,0),(3,0)]`, walk tiles `C` (arriving from `(0,0)`) and `A` (leaving to `(3,0)`). -/
theorem bdy_step_status_PT :
    (dist (mkPt 0 0) (mkPt 1 0) = slen PT.C 0 ↔ dist (mkPt 1 0) (mkPt 3 0) = slen PT.C 0) := by
  haveI : HasFansC PT.C.toRegionDissection := hasFansC_poly _ PT.P PT.region_eq
  have h1 : TriStep (PT.C.tile 2) (toV2 (PT.P.e 0)) (mkPt 0 0) (mkPt 1 0) := by
    refine ⟨2, 0, 1, rfl, rfl, by decide, by decide, by decide, ?_, ?_⟩
    · rw [hd]; show Erdos634.Draft.LaczFormal.Graph.Par (toV2 (mkPt 1 0 - mkPt 0 0)) (3, 0); simp [Erdos634.Draft.LaczFormal.Graph.Par, Erdos634.Draft.LaczFormal.Graph.crs, Erdos634.Draft.LaczFormal.Graph.dt, toV2, mkPt]
    · rw [hd]; show 0 < crs (3, 0) (toV2 (mkPt 0 s3 - mkPt 0 0)); simp [Erdos634.Draft.LaczFormal.Graph.crs, toV2, mkPt, s3pos]
  have h2 : TriStep (PT.C.tile 0) (toV2 (PT.P.e 0)) (mkPt 1 0) (mkPt 3 0) := by
    refine ⟨0, 1, 2, rfl, rfl, by decide, by decide, by decide, ?_, ?_⟩
    · rw [hd]; show Erdos634.Draft.LaczFormal.Graph.Par (toV2 (mkPt 3 0 - mkPt 1 0)) (3, 0); simp [Erdos634.Draft.LaczFormal.Graph.Par, Erdos634.Draft.LaczFormal.Graph.crs, Erdos634.Draft.LaczFormal.Graph.dt, toV2, mkPt]
    · rw [hd]; show 0 < crs (3, 0) (toV2 (mkPt (3 / 2) (s3 / 2) - mkPt 1 0)); simp [Erdos634.Draft.LaczFormal.Graph.crs, toV2, mkPt, s3pos]
  have key := bdy_step_status PT.C PT.P PT.region_eq sg hd_all hidxA PT_notComb
    (by rw [slen0, slen1]; exact s3_ne_one) (by rw [slen0, slen2]; exact s3_ne_two) halfPar_PT (0 : Fin 4) (t := 1 / 3) (by norm_num) (by norm_num)
    (U1 := mkPt 0 0) (U2 := mkPt 3 0) (j1 := 2) (j2 := 0) (by rw [hU]; exact h1) (by rw [hU]; exact h2)
  rw [hU] at key
  exact key

/-- Both sides of the conclusion are FALSE here (`1 ≠ √3`, `2 ≠ √3`): the lemma is exercised, but its conclusion is not discriminating on this witness. -/
theorem bdy_step_PT_both_false : ¬ dist (mkPt 0 0) (mkPt 1 0) = slen PT.C 0 ∧ ¬ dist (mkPt 1 0) (mkPt 3 0) = slen PT.C 0 := by
  rw [slen0]
  constructor
  · rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, mkPt]
    intro h; exact s3_ne_one h.symm
  · have h : dist (mkPt 1 0) (mkPt 3 0) = 2 := slen2
    rw [h]; exact fun h' => s3_ne_two h'.symm

#print axioms bdy_step_status_PT
#print axioms halfPar_PT

end Erdos634.Laczkovich.RichWit
