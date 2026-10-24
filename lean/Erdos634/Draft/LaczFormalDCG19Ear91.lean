-- Draft/LaczFormalDCG19Ear91.lean -- `exists_dissection_phi`: the dissection of `exists_dissection` can be chosen with total exterior-angle defect PHI E ≥ 2π.  Then
--   `anglesum_of_phi`: PHI E ≥ 2π gives a nonempty cornerSet with  ∑_{corners} dens < #corners · π  (for the constructed dissection), and the UNCONDITIONAL
--   `thm4_simple_polygon_unconditional` (Laczkovich DCG 19 (1998), Thm 4 for the region of a simple polygon with k ≥ 3 injective vertices; injectivity is automatic for k ≥ 4).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear90

open scoped Classical
open MeasureTheory Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem exists_dissection_phi : ∀ (k : ℕ) [NeZero k], 3 ≤ k → ∀ P : SimpleLoop k, Function.Injective P.v →
    ∃ (N : ℕ) (E : RegionDissection N), N + 2 = k ∧ E.region = loopRegion P ∧ 2 * Real.pi ≤ PHI E := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro _ hk P hinj
    rcases (show k = 3 ∨ 4 ≤ k by omega) with h3 | h4
    · subst h3; exact tri_dissection_phi P hinj
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      have hm : 1 ≤ m := by omega
      obtain ⟨P', hreg, hinj', -, hA, hleft, hlex, hcase⟩ := exists_ear_or_diagonal_reg P hm
      have hinj'' := hinj' hinj
      rcases hcase with hempty | ⟨t, H⟩
      · have hQinj : Function.Injective (cutLoop P' hm hA hempty).v := fun a b h => Fin.succ_injective _ (hinj'' h)
        obtain ⟨N1, E1, hN1, hreg1, hphi1⟩ := ih (m + 2) (by omega) (by omega) (cutLoop P' hm hA hempty) hQinj
        obtain ⟨N, E, hN, hE, hphi⟩ := ear_dissection_phi P' hm hA hleft hempty ⟨N1, E1, hN1, hreg1, hphi1⟩
        exact ⟨N, E, hN, by rw [hE, hreg], hphi⟩
      · have ht1 := H.ht1
        have ht2 := H.ht2
        obtain ⟨r, hr⟩ : ∃ r, t + r = m + 3 := ⟨m + 3 - t, by omega⟩
        obtain ⟨N1, E1, hN1, hreg1, hphi1⟩ := ih (t + 1) (by omega) (by omega) (P1 H) (P1_inj H)
        obtain ⟨N2, E2, hN2, hreg2, hphi2⟩ := ih (r + 1) (by omega) (by omega) (P2 H r hr) (P2_inj H r hr)
        obtain ⟨N, E, hN, hE, hphi⟩ := diag_dissection_phi H r hr hlex ⟨N1, E1, hN1, hreg1, hphi1⟩ ⟨N2, E2, hN2, hreg2, hphi2⟩
        exact ⟨N, E, hN, by rw [hE, hreg], hphi⟩

/-- Total defect ≥ 2π gives a nonempty corner set and the corner-angle-sum hypothesis of `thm4_region`. -/
theorem anglesum_of_phi {N : ℕ} (E : RegionDissection N) (hN : 0 < N) (hphi : 2 * Real.pi ≤ PHI E) :
    0 < (cornerSet E).card ∧ ∑ X ∈ cornerSet E, dens E X < ((cornerSet E).card : ℝ) * Real.pi := by
  have hpi := Real.pi_pos
  -- PHI E = ∑_{corners} (π - dens)
  have key : PHI E = ∑ X ∈ cornerSet E, (Real.pi - dens E X) := by
    unfold PHI PHIV
    have hsub : cornerSet E ⊆ vtxSet E := by
      intro X hX
      by_contra hn
      have h0 := (mem_cornerSet E X).mp hX
      obtain ⟨n, hn'⟩ := dens_mul_pi E X hn
      have h2 := dens_le E hN X
      obtain ⟨hlo, hhi, hne⟩ := h0
      rw [hn'] at hlo hhi hne
      have h3 : (n : ℝ) < 2 := by nlinarith
      have h4 : (0 : ℝ) < n := by nlinarith
      have h5 : n < 2 := by exact_mod_cast h3
      have h6 : 0 < n := by exact_mod_cast h4
      have : n = 1 := by omega
      subst this; simp at hne
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl (fun X hX => ?_)
      obtain ⟨hlo, hhi, _⟩ := (mem_cornerSet E X).mp hX
      unfold phi; rw [if_pos ⟨hlo, hhi⟩]
    · intro X _ hX
      unfold phi
      by_cases hc : 0 < dens E X ∧ dens E X < 2 * Real.pi
      · rw [if_pos hc]
        by_contra hne
        apply hX
        rw [mem_cornerSet]
        refine ⟨hc.1, hc.2, fun h => hne (by rw [h]; ring)⟩
      · rw [if_neg hc]
  have hpos : 0 < ∑ X ∈ cornerSet E, (Real.pi - dens E X) := by rw [← key]; linarith
  constructor
  · by_contra h
    have : (cornerSet E) = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [this] at hpos; simp at hpos
  · rw [Finset.sum_sub_distrib] at hpos
    simp only [Finset.sum_const, nsmul_eq_mul] at hpos
    linarith

theorem thm4_simple_polygon_unconditional {k : ℕ} [NeZero k] (hk : 3 ≤ k) (P : SimpleLoop k) (hinj : Function.Injective P.v) :
    ∃ n : ℕ, 0 < n ∧ (TriplesR (loopRegion P)).Finite ∧ (TriplesR (loopRegion P)).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * n ^ 6 := by
  obtain ⟨N, E, hN, hE, hphi⟩ := exists_dissection_phi k hk P hinj
  have hN0 : 0 < N := by omega
  obtain ⟨hM, hsum⟩ := anglesum_of_phi E hN0 hphi
  exact ⟨(cornerSet E).card, hM, thm4_simple_polygon P E hE hN0 hM hsum⟩

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.thm4_simple_polygon_unconditional
