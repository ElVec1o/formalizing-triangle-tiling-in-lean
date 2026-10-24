-- Draft/LaczFormalDCG19Ear89.lean -- H2, DIAGONAL STEP: `diag_dissection_phi`: gluing dissections of the two pieces along the diagonal keeps 2π ≤ PHI (overlap set ⊆ {v, x}).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear88

open scoped Classical
open MeasureTheory Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

theorem diag_dissection_phi {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) (r : ℕ) (hr : t + r = m + 3)
    (hlex : ∀ j : ℕ, j < m + 3 → (VNL P 0) 0 < (VNL P j) 0 ∨ ((VNL P 0) 0 = (VNL P j) 0 ∧ (VNL P 0) 1 ≤ (VNL P j) 1))
    (ih1 : ∃ (N1 : ℕ) (E1 : RegionDissection N1), N1 + 2 = t + 1 ∧ E1.region = loopRegion (P1 H) ∧ 2 * Real.pi ≤ PHI E1)
    (ih2 : ∃ (N2 : ℕ) (E2 : RegionDissection N2), N2 + 2 = r + 1 ∧ E2.region = loopRegion (P2 H r hr) ∧ 2 * Real.pi ≤ PHI E2) :
    ∃ (N : ℕ) (E : RegionDissection N), N + 2 = m + 3 ∧ E.region = loopRegion P ∧ 2 * Real.pi ≤ PHI E := by
  have ht1 := H.ht1
  have ht2 := H.ht2
  obtain ⟨N1, E1, hN1, hreg1, hphi1⟩ := ih1
  obtain ⟨N2, E2, hN2, hreg2, hphi2⟩ := ih2
  obtain ⟨heq, hdisj⟩ := diag_region_eq H r hr hlex
  have hdisj' : Disjoint (interior E1.region) (interior E2.region) := by rw [hreg1, hreg2]; exact hdisj
  have hN1p : 0 < N1 := by omega
  have hN2p : 0 < N2 := by omega
  have hNE : 0 < N1 + N2 := by omega
  refine ⟨N1 + N2, unionRegion E1 E2 hdisj', by omega, ?_, ?_⟩
  · rw [unionRegion_region, hreg1, hreg2, heq]
  · set E := unionRegion E1 E2 hdisj' with hE
    have hEreg : E.region = loopRegion P := by rw [hE, unionRegion_region, hreg1, hreg2, heq]
    set V := vtxSet E1 ∪ vtxSet E2 with hV
    have h1 : PHI E = PHIV E V := (PHIV_eq_of_sub E hNE V (vtxSet_union_sub E1 E2 hdisj')).symm
    have h2 : PHIV E1 V = PHI E1 := PHIV_eq_of_sub E1 hN1p V Finset.subset_union_left
    have h3 : PHIV E2 V = PHI E2 := PHIV_eq_of_sub E2 hN2p V Finset.subset_union_right
    have h4 := PHIV_union E1 E2 hN1p hN2p hdisj' V
    have hC : (V.filter (fun X => 0 < dens E1 X ∧ 0 < dens E2 X ∧ dens E1 X + dens E2 X < 2 * Real.pi)).card ≤ 2 := by
      have hsub : V.filter (fun X => 0 < dens E1 X ∧ 0 < dens E2 X ∧ dens E1 X + dens E2 X < 2 * Real.pi) ⊆
          {VNL P 0, VNL P t} := by
        intro X hX
        rw [Finset.mem_filter] at hX
        obtain ⟨_, d1, d2, d3⟩ := hX
        have hX1 : X ∈ loopRegion (P1 H) := by rw [← hreg1]; exact dens_pos_mem E1 hN1p X d1
        have hX2 : X ∈ loopRegion (P2 H r hr) := by rw [← hreg2]; exact dens_pos_mem E2 hN2p X d2
        have hXd := diag_G1 H r hr hlex X hX1 hX2
        by_contra hne
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hne
        obtain ⟨ρ, hρ, hball⟩ := diag_G3 H r hr hlex X hXd hne.1 hne.2
        have : dens E X = 2 * Real.pi := dens_eq_two_pi_of_ball E hNE X ρ hρ (by rw [hEreg]; exact hball)
        rw [hE, dens_union] at this
        linarith
      calc _ ≤ ({VNL P 0, VNL P t} : Finset Plane).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    rw [h1, h4, h2, h3]
    have hpi := Real.pi_pos
    have : ((V.filter (fun X => 0 < dens E1 X ∧ 0 < dens E2 X ∧ dens E1 X + dens E2 X < 2 * Real.pi)).card : ℝ) ≤ 2 := by exact_mod_cast hC
    nlinarith

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.diag_dissection_phi
