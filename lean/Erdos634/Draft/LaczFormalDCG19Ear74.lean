-- Draft/LaczFormalDCG19Ear74.lean -- BASE CASE of the induction: a SimpleLoop with 3 injective vertices has loopRegion = a closed triangle, hence a RegionDissection by ONE tile (`tri_dissection`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear73

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP wind turnSum angStep edgeSetP)
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC

namespace Erdos634.Draft.LaczFormal4E

theorem closedTri_sub_closure' (u v w : Plane) (hA : 0 < oriP u v w) (S : Set Plane) (hS : openTri u v w ⊆ S) :
    closedTri u v w ⊆ closure S := by
  have hint : (interior (closedTri u v w)).Nonempty := by
    rw [interior_closedTri u v w hA]
    obtain ⟨z, hz, _⟩ := openTri_near u v w hA 1 one_pos
    exact ⟨z, hz⟩
  have := (closedTri_convex u v w).closure_interior_eq_closure_of_nonempty_interior hint
  rw [(isClosed_closedTri u v w).closure_eq] at this
  rw [← this, interior_closedTri u v w hA]
  exact closure_mono hS

theorem tri_dissection (P : SimpleLoop 3) (hinj : Function.Injective P.v) :
    ∃ (N : ℕ) (E : RegionDissection N), N + 2 = 3 ∧ E.region = loopRegion P := by
  obtain ⟨P', hreg, -, -, hA, -, -⟩ := normalize_ccw (m := 0) P hinj
  set u := VNL P' (0 + 2) with hu
  set v := VNL P' 0 with hv
  set w := VNL P' 1 with hw
  have e0 : P'.v 0 = v := (VN_zeroL P').symm
  have e1 : P'.v 1 = w := (VN_oneL P').symm
  have e2 : P'.v 2 = u := by rw [hu]; unfold VNL; rfl
  have hwind : ∀ z, windP P'.v z = twP u v w z := by
    intro z
    unfold windP wind turnSum angStep twP
    rw [Fin.sum_univ_three]
    have a1 : (0 : Fin 3) + 1 = 1 := rfl
    have a2 : (1 : Fin 3) + 1 = 2 := rfl
    have a3 : (2 : Fin 3) + 1 = 0 := rfl
    simp only [a1, a2, a3, e0, e1, e2]
    ring
  have hedge : ∀ z ∈ edgeSetP P'.v, oriP u v z = 0 ∨ oriP v w z = 0 ∨ oriP w u z = 0 := by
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
  have hA' : {z | z ∉ edgeSetP P'.v ∧ windP P'.v z ≠ 0} = openTri u v w := by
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
            show z ∈ segment ℝ (P'.v 2) (P'.v (2 + 1)); rw [a3, e2, e0]; exact hs⟩
        · have hs := side_vw u v w z hA g1 h.symm g3
          exact Set.mem_iUnion.mpr ⟨0, by
            have a1 : (0 : Fin 3) + 1 = 1 := rfl
            show z ∈ segment ℝ (P'.v 0) (P'.v (0 + 1)); rw [a1, e0, e1]; exact hs⟩
        · have hs := side_wu u v w z hA g1 g2 h.symm
          exact Set.mem_iUnion.mpr ⟨1, by
            have a2 : (1 : Fin 3) + 1 = 2 := rfl
            show z ∈ segment ℝ (P'.v 1) (P'.v (1 + 1)); rw [a2, e1, e2]; exact hs⟩
      · exact absurd (twP_out u v w z hA ((notClosed_iff_out _ _ _ _).mp hz)) hzW
    · intro hz
      refine ⟨fun hzE => ?_, by rw [hwind, twP_in _ _ _ _ hz.1 hz.2.1 hz.2.2]; norm_num⟩
      rcases hedge z hzE with h | h | h
      · exact hz.1.ne' h
      · exact hz.2.1.ne' h
      · exact hz.2.2.ne' h
  have hreg' : loopRegion P' = closedTri u v w := by
    unfold loopRegion
    rw [hA']
    apply Set.Subset.antisymm
    · exact closure_minimal (fun x hx => ⟨hx.1.le, hx.2.1.le, hx.2.2.le⟩) (isClosed_closedTri u v w)
    · exact closedTri_sub_closure' u v w hA _ subset_rfl
  refine ⟨1, oneTile u v w hA, rfl, ?_⟩
  show closedTri u v w = loopRegion P
  rw [← hreg, hreg']

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.tri_dissection
