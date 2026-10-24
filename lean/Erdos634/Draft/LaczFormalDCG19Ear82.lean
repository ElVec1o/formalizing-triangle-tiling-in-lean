-- Draft/LaczFormalDCG19Ear82.lean -- H2, EAR STEP: `PHI E = PHIV E (vtxSet E)`; `PHI_oneTile = 2π`; `ear_dissection_phi`: the ear gluing keeps `2π ≤ PHI` (overlap set ⊆ {u,w}, so the union law loses at most 2π).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear81

open scoped Classical
open MeasureTheory Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

noncomputable def PHI {N : ℕ} (E : RegionDissection N) : ℝ := PHIV E (vtxSet E)

theorem PHI_oneTile (u v w : Plane) (hA : 0 < oriP u v w) : PHI (oneTile u v w hA) = 2 * Real.pi := by
  unfold PHI PHIV
  have hv : vtxSet (oneTile u v w hA) = Finset.univ.image (triOf u v w hA).pts := by
    ext X
    rw [Erdos634.Draft.LaczFormal.RG.mem_vtxSet]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, k, h⟩; exact ⟨k, h⟩
    · rintro ⟨k, h⟩; exact ⟨0, k, h⟩
  rw [hv]
  have hd : ∀ X, dens (oneTile u v w hA) X = (triOf u v w hA).localAngle X := fun X => by
    unfold dens; simp [oneTile]
  simp only [hd]
  exact PHIV_tile _

theorem ear_dissection_phi {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (hleft : ∀ i : Fin (m + 3), (VNL P 0) 0 ≤ (P.v i) 0)
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t))
    (ih : ∃ (N1 : ℕ) (E1 : RegionDissection N1), N1 + 2 = m + 2 ∧ E1.region = loopRegion (cutLoop P hm hA hempty) ∧ 2 * Real.pi ≤ PHI E1) :
    ∃ (N : ℕ) (E : RegionDissection N), N + 2 = m + 3 ∧ E.region = loopRegion P ∧ 2 * Real.pi ≤ PHI E := by
  obtain ⟨N1, E1, hN, hreg, hphi⟩ := ih
  obtain ⟨heq, hdisj⟩ := ear_region_eq P hm hA hleft hempty
  have hN1 : 0 < N1 := by omega
  have hdisj' : Disjoint (interior E1.region) (interior (oneTile _ _ _ hA).region) := by rw [hreg]; exact hdisj
  refine ⟨N1 + 1, unionRegion E1 (oneTile _ _ _ hA) hdisj', by omega, ?_, ?_⟩
  · rw [unionRegion_region, hreg, heq]; rfl
  · set T0 := oneTile (VNL P (m + 2)) (VNL P 0) (VNL P 1) hA with hT0
    set E := unionRegion E1 T0 hdisj' with hE
    have hEreg : E.region = loopRegion P := by rw [hE, unionRegion_region, hreg, heq]; rfl
    set V := vtxSet E1 ∪ vtxSet T0 with hV
    have hNE : 0 < N1 + 1 := by omega
    have h1 : PHI E = PHIV E V := (PHIV_eq_of_sub E hNE V (vtxSet_union_sub E1 T0 hdisj')).symm
    have h2 : PHIV E1 V = PHI E1 := PHIV_eq_of_sub E1 hN1 V Finset.subset_union_left
    have h3 : PHIV T0 V = 2 * Real.pi := by
      rw [PHIV_eq_of_sub T0 one_pos V Finset.subset_union_right]; exact PHI_oneTile _ _ _ hA
    have h4 := PHIV_union E1 T0 hN1 one_pos hdisj' V
    have hC : (V.filter (fun X => 0 < dens E1 X ∧ 0 < dens T0 X ∧ dens E1 X + dens T0 X < 2 * Real.pi)).card ≤ 2 := by
      have hsub : V.filter (fun X => 0 < dens E1 X ∧ 0 < dens T0 X ∧ dens E1 X + dens T0 X < 2 * Real.pi) ⊆
          {VNL P (m + 2), VNL P 1} := by
        intro X hX
        rw [Finset.mem_filter] at hX
        obtain ⟨_, d1, d2, d3⟩ := hX
        have hX1 : X ∈ loopRegion (cutLoop P hm hA hempty) := by rw [← hreg]; exact dens_pos_mem E1 hN1 X d1
        have hX2 : X ∈ closedTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) := dens_pos_mem T0 one_pos X d2
        have hXc := ear_G1 P hm hA hleft hempty X hX1 hX2
        by_contra hne
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
        obtain ⟨ρ, hρ, hball⟩ := ear_G3 P hm hA hleft hempty X hXc hne.1 hne.2
        have : dens E X = 2 * Real.pi := dens_eq_two_pi_of_ball E hNE X ρ hρ (by rw [hEreg]; exact hball)
        rw [hE, dens_union] at this
        linarith
      calc _ ≤ ({VNL P (m + 2), VNL P 1} : Finset Plane).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    rw [h1, h4, h2, h3]
    have hpi := Real.pi_pos
    have : ((V.filter (fun X => 0 < dens E1 X ∧ 0 < dens T0 X ∧ dens E1 X + dens T0 X < 2 * Real.pi)).card : ℝ) ≤ 2 := by exact_mod_cast hC
    nlinarith

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.ear_dissection_phi
