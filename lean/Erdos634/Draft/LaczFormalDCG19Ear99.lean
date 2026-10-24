-- Draft/LaczFormalDCG19Ear99.lean -- REGION IDENTIFICATION (part 1): for a SimpleLoop on 3 vertices with positive orientation, `loopRegion P = closedTri`;
--   the explicit closed triangle {x,y >= 0, x+y <= 1} equals `loopRegion triLoop`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear98

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP wind turnSum angStep edgeSetP)
open Erdos634.CertCoord (mkPt mkPt_zero mkPt_one)

namespace Erdos634.Draft.LaczFormal4E

theorem tri_region (P : SimpleLoop 3) (u v w : Plane) (e0 : P.v 0 = v) (e1 : P.v 1 = w) (e2 : P.v 2 = u)
    (hA : 0 < oriP u v w) : loopRegion P = closedTri u v w := by
  have hwind : ∀ z, windP P.v z = twP u v w z := by
    intro z
    unfold windP wind turnSum angStep twP
    rw [Fin.sum_univ_three]
    have a1 : (0 : Fin 3) + 1 = 1 := rfl
    have a2 : (1 : Fin 3) + 1 = 2 := rfl
    have a3 : (2 : Fin 3) + 1 = 0 := rfl
    simp only [a1, a2, a3, e0, e1, e2]
    ring
  have hedge : ∀ z ∈ edgeSetP P.v, oriP u v z = 0 ∨ oriP v w z = 0 ∨ oriP w u z = 0 := by
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    fin_cases i
    · right; left
      have a1 : (0 : Fin 3) + 1 = 1 := rfl
      simp only [Fin.zero_eta, a1, e0, e1] at hi
      exact oriP_seg_zero _ _ _ hi
    · right; right
      have a2 : (1 : Fin 3) + 1 = 2 := rfl
      simp only [Fin.mk_one, a2, e1, e2] at hi
      exact oriP_seg_zero _ _ _ hi
    · left
      have a3 : (2 : Fin 3) + 1 = 0 := rfl
      have h2 : ((⟨2, by omega⟩ : Fin 3)) = 2 := rfl
      simp only [h2, a3, e2, e0] at hi
      exact oriP_seg_zero _ _ _ hi
  have hA' : {z | z ∉ edgeSetP P.v ∧ windP P.v z ≠ 0} = openTri u v w := by
    ext z
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨hzE, hzW⟩
      rw [hwind] at hzW
      by_cases hz : z ∈ closedTri u v w
      · obtain ⟨g1, g2, g3⟩ := hz
        refine ⟨lt_of_le_of_ne g1 (fun h => hzE ?_), lt_of_le_of_ne g2 (fun h => hzE ?_), lt_of_le_of_ne g3 (fun h => hzE ?_)⟩
        · have hs := side_uv u v w z hA h.symm g2 g3
          exact Set.mem_iUnion.mpr ⟨2, by
            have a3 : (2 : Fin 3) + 1 = 0 := rfl
            show z ∈ segment ℝ (P.v 2) (P.v (2 + 1)); rw [a3, e2, e0]; exact hs⟩
        · have hs := side_vw u v w z hA g1 h.symm g3
          exact Set.mem_iUnion.mpr ⟨0, by
            have a1 : (0 : Fin 3) + 1 = 1 := rfl
            show z ∈ segment ℝ (P.v 0) (P.v (0 + 1)); rw [a1, e0, e1]; exact hs⟩
        · have hs := side_wu u v w z hA g1 g2 h.symm
          exact Set.mem_iUnion.mpr ⟨1, by
            have a2 : (1 : Fin 3) + 1 = 2 := rfl
            show z ∈ segment ℝ (P.v 1) (P.v (1 + 1)); rw [a2, e1, e2]; exact hs⟩
      · exact absurd (twP_out u v w z hA ((notClosed_iff_out _ _ _ _).mp hz)) hzW
    · intro hz
      refine ⟨fun hzE => ?_, by rw [hwind, twP_in _ _ _ _ hz.1 hz.2.1 hz.2.2]; norm_num⟩
      rcases hedge z hzE with h | h | h
      · exact hz.1.ne' h
      · exact hz.2.1.ne' h
      · exact hz.2.2.ne' h
  unfold loopRegion
  rw [hA']
  apply Set.Subset.antisymm
  · exact closure_minimal (fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩) (isClosed_closedTri u v w)
  · exact closedTri_sub_closure' u v w hA _ subset_rfl

/-- The explicit closed triangle with vertices (0,0), (1,0), (0,1). -/
def triSet : Set Plane := {x | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1}

theorem loopRegion_triLoop : loopRegion triLoop = triSet := by
  have h0 : triLoop.v 0 = mkPt 0 0 := rfl
  have h1 : triLoop.v 1 = mkPt 1 0 := rfl
  have h2 : triLoop.v 2 = mkPt 0 1 := rfl
  rw [tri_region triLoop (mkPt 0 1) (mkPt 0 0) (mkPt 1 0) h0 h1 h2 (by unfold oriP; norm_num [mkPt_zero, mkPt_one])]
  ext x
  simp only [closedTri, triSet, Set.mem_setOf_eq, oriP, mkPt_zero, mkPt_one]
  constructor
  · rintro ⟨a, b, c⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨a, b, c⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem thm4_triangle' : (TriplesR triSet).Finite ∧ (TriplesR triSet).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * 3 ^ 6 := by
  rw [← loopRegion_triLoop]; exact thm4_triangle

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.loopRegion_triLoop
#print axioms Erdos634.Draft.LaczFormal4E.thm4_triangle'
