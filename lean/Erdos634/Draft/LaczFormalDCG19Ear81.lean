-- Draft/LaczFormalDCG19Ear81.lean -- H2 (ear geometry, part 2): `ear_G1` (loopRegion Q ∩ closedTri ⊆ chord) and `ear_G3` (every point of the open chord has a ball inside loopRegion P).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear80

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

namespace Erdos634.Draft.LaczFormal4E

theorem ear_G1 {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (hleft : ∀ i : Fin (m + 3), (VNL P 0) 0 ≤ (P.v i) 0)
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t)) :
    ∀ X, X ∈ loopRegion (cutLoop P hm hA hempty) → X ∈ closedTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) →
      X ∈ segment ℝ (VNL P (m + 2)) (VNL P 1) := by
  intro X hXQ hXT
  by_contra hXc
  obtain ⟨hW1, _⟩ := ear_wind P hA hleft hempty
  have hXE : X ∉ edgeSetP (cutLoop P hm hA hempty).v := fun h => hXc (edgeQ_inter_closedTri P hm hA hleft hempty X h hXT)
  obtain ⟨ε, hε, hlc⟩ := windP_locConst (cutLoop P hm hA hempty).v X hXE
  have hcl := closedTri_sub_closure' _ _ _ hA _ (subset_refl _) hXT
  obtain ⟨y, hyT, hyb⟩ := Metric.mem_closure_iff.mp hcl ε hε
  have h0 : windP (cutLoop P hm hA hempty).v X = 0 := by
    have := (hlc y (by rwa [dist_comm])).2
    rw [← this]; exact (hW1 y hyT).1
  unfold loopRegion at hXQ
  rw [Metric.mem_closure_iff] at hXQ
  obtain ⟨z, ⟨hzE, hzW⟩, hzd⟩ := hXQ ε hε
  exact hzW (by rw [(hlc z (by rwa [dist_comm])).2, h0])

theorem ear_G3 {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (hleft : ∀ i : Fin (m + 3), (VNL P 0) 0 ≤ (P.v i) 0)
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t)) :
    ∀ X ∈ segment ℝ (VNL P (m + 2)) (VNL P 1), X ≠ VNL P (m + 2) → X ≠ VNL P 1 →
      ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball X ρ ⊆ loopRegion P := by
  intro X hXc h1 h2
  obtain ⟨hW1, _⟩ := ear_wind P hA hleft hempty
  have hXE : X ∉ edgeSetP P.v := fun h => by
    rcases chord_inter_edgeP P hm hA hempty X hXc h with h' | h'
    · exact h1 h'
    · exact h2 h'
  have hXT : X ∈ closedTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) := by
    by_contra h
    exact chord_not_out _ _ _ _ hA hXc ((notClosed_iff_out _ _ _ _).mp h)
  obtain ⟨ε, hε, hlc⟩ := windP_locConst P.v X hXE
  have hcl := closedTri_sub_closure' _ _ _ hA _ (subset_refl _) hXT
  obtain ⟨y, hyT, hyb⟩ := Metric.mem_closure_iff.mp hcl ε hε
  have h1' : windP P.v X = 1 := by
    have := (hlc y (by rwa [dist_comm])).2
    rw [← this]; exact (hW1 y hyT).2
  refine ⟨ε, hε, fun z hz => ?_⟩
  unfold loopRegion
  apply subset_closure
  obtain ⟨hzE, hzW⟩ := hlc z hz
  exact ⟨hzE, by rw [hzW, h1']; norm_num⟩

end Erdos634.Draft.LaczFormal4E
