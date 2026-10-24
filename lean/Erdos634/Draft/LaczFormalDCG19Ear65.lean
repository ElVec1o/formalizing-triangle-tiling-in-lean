-- Draft/LaczFormalDCG19Ear65.lean -- STEP E6c: THE EAR STEP OF THE REGION DISSECTION.  For a SimpleLoop P on Fin (m+3) in the empty-ear situation, loopRegion P = loopRegion Q ∪ closedTri (Q = cutLoop),
--   the interiors are disjoint, hence a RegionDissection of loopRegion Q by N1 triangles yields one of loopRegion P by N1+1 triangles (`ear_dissection`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear64
import Erdos634.Draft.LaczFormalDCG19Ear55

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

namespace Erdos634.Draft.LaczFormal4E

theorem notClosed_iff_out (u v w z : Plane) : z ∉ closedTri u v w ↔ OutTri u v w z := by
  unfold closedTri OutTri; simp only [Set.mem_setOf_eq]; push Not
  constructor
  · intro h
    by_cases h1 : 0 ≤ oriP u v z
    · by_cases h2 : 0 ≤ oriP v w z
      · right; right; exact h h1 h2
      · right; left; exact lt_of_not_ge h2
    · left; exact lt_of_not_ge h1
  · rintro (h | h | h) h1 h2 <;> linarith

theorem closedTri_sub_closure {m : ℕ} (P : SimpleLoop (m + 3)) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (S : Set Plane) (hS : openTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) ⊆ S) :
    closedTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) ⊆ closure S := by
  set u := VNL P (m + 2)
  set v := VNL P 0
  set w := VNL P 1
  have hint : (interior (closedTri u v w)).Nonempty := by
    rw [interior_closedTri u v w hA]
    obtain ⟨z, hz, _⟩ := openTri_near u v w hA 1 one_pos
    exact ⟨z, hz⟩
  have := (closedTri_convex u v w).closure_interior_eq_closure_of_nonempty_interior hint
  rw [(isClosed_closedTri u v w).closure_eq] at this
  rw [← this, interior_closedTri u v w hA]
  exact closure_mono hS

theorem ear_region_eq {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (hleft : ∀ i : Fin (m + 3), (VNL P 0) 0 ≤ (P.v i) 0)
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t)) :
    loopRegion P = loopRegion (cutLoop P hm hA hempty) ∪ closedTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) ∧
    Disjoint (interior (loopRegion (cutLoop P hm hA hempty))) (interior (closedTri (VNL P (m + 2)) (VNL P 0) (VNL P 1))) := by
  set Q := cutLoop P hm hA hempty with hQ
  have hQv : Q.v = fun j : Fin (m + 2) => P.v j.succ := rfl
  obtain ⟨hW1, hW2⟩ := ear_wind P hA hleft hempty
  obtain ⟨_, _, hdis⟩ := ear_hypsL P hA hleft hempty
  have hdisQ : ∀ q ∈ edgeSetP Q.v, q ∉ openTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) := hdis
  have hPsub := edgeP_sub P hA
  have hPsub' := edgeP_sub' P
  have hQsub := edgeQ_sub P hA
  have hopenA : openTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) ⊆ {z | z ∉ edgeSetP P.v ∧ windP P.v z ≠ 0} := by
    intro x hx
    refine ⟨fun hxe => ?_, by rw [(hW1 x hx).2]; norm_num⟩
    rcases hPsub' x hxe with h | h | h
    · exact hdisQ x h hx
    · exact absurd h hx.1.ne'
    · exact absurd h hx.2.1.ne'
  refine ⟨?_, ?_⟩
  · unfold loopRegion
    apply Set.Subset.antisymm
    · apply closure_minimal _ ((isClosed_closure).union (isClosed_closedTri _ _ _))
      intro z ⟨hzE, hzW⟩
      by_cases hz : z ∈ closedTri (VNL P (m + 2)) (VNL P 0) (VNL P 1)
      · exact Or.inr hz
      · left
        have hout := (notClosed_iff_out _ _ _ _).mp hz
        apply subset_closure
        refine ⟨fun hq => ?_, by intro h0; apply hzW; rw [hW2 z hout]; exact h0⟩
        rcases hQsub hq with h | h
        · exact hzE h
        · exact hz h
    · rintro z (hz | hz)
      · refine closure_minimal ?_ isClosed_closure hz
        intro y ⟨hyE, hyW⟩
        by_cases hy : y ∈ closedTri (VNL P (m + 2)) (VNL P 0) (VNL P 1)
        · exact closedTri_sub_closure P hA _ hopenA hy
        · apply subset_closure
          have hout := (notClosed_iff_out _ _ _ _).mp hy
          refine ⟨fun hp => ?_, by rw [hW2 y hout]; exact hyW⟩
          rcases hPsub hp with h | h
          · exact hyE h
          · exact hy h
      · exact closedTri_sub_closure P hA _ hopenA hz
  · rw [interior_closedTri _ _ _ hA]
    rw [Set.disjoint_left]
    intro x hxi hxT
    have hnh : openTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) ∈ nhds x := by
      have : openTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) = interior (closedTri _ _ _) := (interior_closedTri _ _ _ hA).symm
      rw [this]; exact isOpen_interior.mem_nhds (by rw [← this]; exact hxT)
    have hcl : x ∈ closure {z | z ∉ edgeSetP Q.v ∧ windP Q.v z ≠ 0} := interior_subset hxi
    obtain ⟨y, hyT, hyA⟩ := mem_closure_iff_nhds.mp hcl _ hnh
    exact hyA.2 (hW1 y hyT).1

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.ear_region_eq
