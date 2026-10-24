-- Draft/LaczFormalDCG19Ear70.lean -- STEP D-b: THE DIAGONAL STEP OF THE REGION DISSECTION.  loopRegion P = loopRegion P1 ∪ loopRegion P2 with disjoint interiors, hence RegionDissections of the
--   pieces (by (t-1) and (r-1) triangles) glue to one of loopRegion P by m+1 = (m+3)-2 triangles (`diag_dissection`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear69

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

namespace Erdos634.Draft.LaczFormal4E

theorem diag_region_eq {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) (r : ℕ) (hr : t + r = m + 3)
    (hlex : ∀ j : ℕ, j < m + 3 → (VNL P 0) 0 < (VNL P j) 0 ∨ ((VNL P 0) 0 = (VNL P j) 0 ∧ (VNL P 0) 1 ≤ (VNL P j) 1)) :
    loopRegion P = loopRegion (P1 H) ∪ loopRegion (P2 H r hr) ∧
    Disjoint (interior (loopRegion (P1 H))) (interior (loopRegion (P2 H r hr))) := by
  have ht1 := H.ht1
  have ht2 := H.ht2
  set d := segment ℝ (VNL P 0) (VNL P t) with hd
  set N0 := edgeSetP P.v ∪ d with hN0
  have hN0int : interior N0 = ∅ := by
    rw [hN0, interior_union_isClosed_of_interior_empty (isClosed_edgeSetP P.v) (interior_segment_empty _ _), interior_edgeSetP_empty]
  -- edge set relations
  have e1 : ∀ z, z ∈ edgeSetP (P1 H).v → z ∈ N0 := by
    intro z hz
    rcases (edgeP1_mem H z).mp hz with ⟨i, hi, h⟩ | h
    · left; exact (edgeP_mem P z).mpr ⟨i, by omega, h⟩
    · right; exact h
  have e2 : ∀ z, z ∈ edgeSetP (P2 H r hr).v → z ∈ N0 := by
    intro z hz
    rcases (edgeP2_mem H r hr z).mp hz with ⟨i, _, hi, h⟩ | h
    · left; exact (edgeP_mem P z).mpr ⟨i, hi, h⟩
    · right; exact h
  have e3 : ∀ z, z ∈ edgeSetP P.v → z ∈ edgeSetP (P1 H).v ∨ z ∈ edgeSetP (P2 H r hr).v := by
    intro z hz
    obtain ⟨i, hi, h⟩ := (edgeP_mem P z).mp hz
    by_cases hit : i < t
    · left; exact (edgeP1_mem H z).mpr (Or.inl ⟨i, hit, h⟩)
    · right; exact (edgeP2_mem H r hr z).mpr (Or.inl ⟨i, by omega, hi, h⟩)
  have W1 := windP1_01 H hlex
  have W2 := windP2_01 H r hr hlex
  have WP := windP_P_01 P H.hm H.hA hlex
  have hsum : ∀ z, z ∉ N0 → windP P.v z = windP (P1 H).v z + windP (P2 H r hr).v z := fun z hz =>
    windP_split H r hr z (fun h => hz (Or.inr h))
  have hdisj1 : ∀ z, z ∉ N0 → ¬ (windP (P1 H).v z = 1 ∧ windP (P2 H r hr).v z = 1) := fun z hz =>
    split_disjoint_wind H r hr hlex z (fun h => hz (Or.inl h)) (fun h => hz (Or.inr h))
  set AP := {z | z ∉ edgeSetP P.v ∧ windP P.v z ≠ 0} with hAP
  set A1 := {z | z ∉ edgeSetP (P1 H).v ∧ windP (P1 H).v z ≠ 0} with hA1
  set A2 := {z | z ∉ edgeSetP (P2 H r hr).v ∧ windP (P2 H r hr).v z ≠ 0} with hA2
  have hAPo : IsOpen AP := isOpen_wregion _
  have hA1o : IsOpen A1 := isOpen_wregion _
  have hA2o : IsOpen A2 := isOpen_wregion _
  have sub1 : A1 \ N0 ⊆ AP := by
    intro z ⟨⟨hz1, hw1⟩, hz0⟩
    have hzP : z ∉ edgeSetP P.v := fun h => hz0 (Or.inl h)
    have hz2 : z ∉ edgeSetP (P2 H r hr).v := fun h => hz0 (e2 z h)
    have hw := hsum z hz0
    refine ⟨hzP, ?_⟩
    rcases W1 z hz1 with h1 | h1
    · exact absurd h1 hw1
    · rcases W2 z hz2 with h2 | h2
      · rw [hw, h1, h2]; norm_num
      · exact absurd ⟨h1, h2⟩ (hdisj1 z hz0)
  have sub2 : A2 \ N0 ⊆ AP := by
    intro z ⟨⟨hz2, hw2⟩, hz0⟩
    have hzP : z ∉ edgeSetP P.v := fun h => hz0 (Or.inl h)
    have hz1 : z ∉ edgeSetP (P1 H).v := fun h => hz0 (e1 z h)
    have hw := hsum z hz0
    refine ⟨hzP, ?_⟩
    rcases W2 z hz2 with h2 | h2
    · exact absurd h2 hw2
    · rcases W1 z hz1 with h1 | h1
      · rw [hw, h1, h2]; norm_num
      · exact absurd ⟨h1, h2⟩ (hdisj1 z hz0)
  have subP : AP \ N0 ⊆ A1 ∪ A2 := by
    intro z ⟨⟨hzP, hwP⟩, hz0⟩
    have hz1 : z ∉ edgeSetP (P1 H).v := fun h => hz0 (e1 z h)
    have hz2 : z ∉ edgeSetP (P2 H r hr).v := fun h => hz0 (e2 z h)
    have hw := hsum z hz0
    by_cases h1 : windP (P1 H).v z = 0
    · right; refine ⟨hz2, fun h2 => hwP ?_⟩; rw [hw, h1, h2]; norm_num
    · left; exact ⟨hz1, h1⟩
  refine ⟨?_, ?_⟩
  · unfold loopRegion
    apply Set.Subset.antisymm
    · calc closure AP ⊆ closure (closure (AP \ N0)) := closure_mono (open_sub_closure_diff AP N0 hAPo hN0int)
        _ = closure (AP \ N0) := closure_closure
        _ ⊆ closure (A1 ∪ A2) := closure_mono subP
        _ = closure A1 ∪ closure A2 := closure_union
    · have h1 : A1 ⊆ closure AP := fun y hy => closure_mono sub1 (open_sub_closure_diff A1 N0 hA1o hN0int hy)
      have h2 : A2 ⊆ closure AP := fun y hy => closure_mono sub2 (open_sub_closure_diff A2 N0 hA2o hN0int hy)
      rintro z (hz | hz)
      · exact closure_minimal h1 isClosed_closure hz
      · exact closure_minimal h2 isClosed_closure hz
  · unfold loopRegion
    rw [Set.disjoint_left]
    intro x hx1 hx2
    set V := interior (closure A1) ∩ interior (closure A2) with hV
    have hVo : IsOpen V := isOpen_interior.inter isOpen_interior
    have hxV : x ∈ V := ⟨hx1, hx2⟩
    -- V ∩ A1 nonempty
    have hne1 : (V ∩ A1).Nonempty := by
      have := mem_closure_iff.mp (interior_subset hx1) V hVo hxV
      obtain ⟨y, hyV, hyA⟩ := this
      exact ⟨y, hyV, hyA⟩
    obtain ⟨y1, hy1V, hy1A⟩ := hne1
    -- V ∩ A1 ∩ A2 nonempty
    have hne2 : ((V ∩ A1) ∩ A2).Nonempty := by
      have hy1cl : y1 ∈ closure A2 := interior_subset hy1V.2
      obtain ⟨y, hy, hyA2⟩ := mem_closure_iff.mp hy1cl (V ∩ A1) (hVo.inter hA1o) ⟨hy1V, hy1A⟩
      exact ⟨y, hy, hyA2⟩
    obtain ⟨y2, hy2, hy2A⟩ := hne2
    -- remove N0
    have hW : IsOpen ((V ∩ A1) ∩ A2) := (hVo.inter hA1o).inter hA2o
    obtain ⟨z, hzW, hzN⟩ : ∃ z ∈ (V ∩ A1) ∩ A2, z ∉ N0 := by
      by_contra h
      push Not at h
      have := interior_maximal (fun z hz => h z hz) hW ⟨hy2, hy2A⟩
      rw [hN0int] at this
      exact this
    have h1 : windP (P1 H).v z = 1 := by
      rcases W1 z hzW.1.2.1 with h | h
      · exact absurd h hzW.1.2.2
      · exact h
    have h2 : windP (P2 H r hr).v z = 1 := by
      rcases W2 z hzW.2.1 with h | h
      · exact absurd h hzW.2.2
      · exact h
    exact hdisj1 z hzN ⟨h1, h2⟩

theorem diag_dissection {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) (r : ℕ) (hr : t + r = m + 3)
    (hlex : ∀ j : ℕ, j < m + 3 → (VNL P 0) 0 < (VNL P j) 0 ∨ ((VNL P 0) 0 = (VNL P j) 0 ∧ (VNL P 0) 1 ≤ (VNL P j) 1))
    (ih1 : ∃ (N1 : ℕ) (E1 : RegionDissection N1), N1 + 2 = t + 1 ∧ E1.region = loopRegion (P1 H))
    (ih2 : ∃ (N2 : ℕ) (E2 : RegionDissection N2), N2 + 2 = r + 1 ∧ E2.region = loopRegion (P2 H r hr)) :
    ∃ (N : ℕ) (E : RegionDissection N), N + 2 = m + 3 ∧ E.region = loopRegion P := by
  obtain ⟨N1, E1, hN1, hr1⟩ := ih1
  obtain ⟨N2, E2, hN2, hr2⟩ := ih2
  obtain ⟨heq, hdisj⟩ := diag_region_eq H r hr hlex
  refine ⟨N1 + N2, unionRegion E1 E2 (by rw [hr1, hr2]; exact hdisj), by omega, ?_⟩
  rw [unionRegion_region, hr1, hr2, heq]

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.diag_dissection
