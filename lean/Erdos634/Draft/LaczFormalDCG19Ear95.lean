-- Draft/LaczFormalDCG19Ear95.lean -- AUDIT FIX: the dissection of `exists_dissection_phi` can be chosen with every tile vertex a polygon vertex (`exists_dissection_phi_vtx`);
--   hence #cornerSet ≤ k, and `thm4_simple_polygon_final`: for every SimpleLoop P on k ≥ 3 vertices (injective vertex map),
--   TriplesR (loopRegion P) is Finite with ncard ≤ (144·121⁴ + 2101⁴)·k⁶.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear94

open scoped Classical
open MeasureTheory Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem range_P1_sub {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) : Set.range (P1 H).v ⊆ Set.range P.v := by
  have ht2 := H.ht2
  rintro X ⟨j, rfl⟩
  have : (P1 H).v j = VNL P j.val := by
    show f1 P t j.val = _; exact f1_lt P t j.val (by have := j.isLt; omega)
  rw [this]; exact ⟨((j.val : ℕ) : Fin (m + 3)), rfl⟩

theorem range_P2_sub {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) (r : ℕ) (hr : t + r = m + 3) :
    Set.range (P2 H r hr).v ⊆ Set.range P.v := by
  have ht2 := H.ht2
  rintro X ⟨j, rfl⟩
  have : (P2 H r hr).v j = VNL P (t + j.val) := by
    show f2 P t r j.val = _; exact f2_lt P t r j.val (by have := j.isLt; omega)
  rw [this]; exact ⟨((t + j.val : ℕ) : Fin (m + 3)), rfl⟩

theorem exists_dissection_phi_vtx : ∀ (k : ℕ) [NeZero k], 3 ≤ k → ∀ P : SimpleLoop k, Function.Injective P.v →
    ∃ (N : ℕ) (E : RegionDissection N), N + 2 = k ∧ E.region = loopRegion P ∧ 2 * Real.pi ≤ PHI E ∧
      (∀ X ∈ vtxSet E, X ∈ Set.range P.v) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro _ hk P hinj
    rcases (show k = 3 ∨ 4 ≤ k by omega) with h3 | h4
    · subst h3; exact tri_dissection_vtx P hinj
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      have hm : 1 ≤ m := by omega
      obtain ⟨P', hrg, hreg, hinj', -, hA, hleft, hlex, hcase⟩ := exists_ear_or_diagonal_reg2 P hm
      have hinj'' := hinj' hinj
      have hmem : ∀ Y : Plane, Y ∈ Set.range P'.v → Y ∈ Set.range P.v := fun Y hY => by rw [← hrg]; exact hY
      rcases hcase with hempty | ⟨t, H⟩
      · have hQinj : Function.Injective (cutLoop P' hm hA hempty).v := fun a b h => Fin.succ_injective _ (hinj'' h)
        obtain ⟨N1, E1, hN1, hreg1, hphi1, hvt1⟩ := ih (m + 2) (by omega) (by omega) (cutLoop P' hm hA hempty) hQinj
        have hQsub : Set.range (cutLoop P' hm hA hempty).v ⊆ Set.range P'.v := by
          rintro X ⟨j, rfl⟩; exact ⟨j.succ, rfl⟩
        obtain ⟨N, E, hN, hE, hphi, hvt⟩ := ear_dissection_phi_vtx P' hm hA hleft hempty (Set.range P'.v)
          ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨_, rfl⟩ ⟨N1, E1, hN1, hreg1, hphi1, fun X hX => hQsub (hvt1 X hX)⟩
        exact ⟨N, E, hN, by rw [hE, hreg], hphi, fun X hX => hmem X (hvt X hX)⟩
      · have ht1 := H.ht1
        have ht2 := H.ht2
        obtain ⟨r, hr⟩ : ∃ r, t + r = m + 3 := ⟨m + 3 - t, by omega⟩
        obtain ⟨N1, E1, hN1, hreg1, hphi1, hvt1⟩ := ih (t + 1) (by omega) (by omega) (P1 H) (P1_inj H)
        obtain ⟨N2, E2, hN2, hreg2, hphi2, hvt2⟩ := ih (r + 1) (by omega) (by omega) (P2 H r hr) (P2_inj H r hr)
        obtain ⟨N, E, hN, hE, hphi, hvt⟩ := diag_dissection_phi_vtx H r hr hlex (Set.range P'.v)
          ⟨N1, E1, hN1, hreg1, hphi1, fun X hX => range_P1_sub H (hvt1 X hX)⟩
          ⟨N2, E2, hN2, hreg2, hphi2, fun X hX => range_P2_sub H r hr (hvt2 X hX)⟩
        exact ⟨N, E, hN, by rw [hE, hreg], hphi, fun X hX => hmem X (hvt X hX)⟩

theorem cornerSet_sub_vtxSet {N : ℕ} (E : RegionDissection N) (hN : 0 < N) : cornerSet E ⊆ vtxSet E := by
  intro X hX
  by_contra hn
  have h0 := (mem_cornerSet E X).mp hX
  obtain ⟨n, hn'⟩ := dens_mul_pi E X hn
  have h2 := dens_le E hN X
  have hpi := Real.pi_pos
  obtain ⟨hlo, hhi, hne⟩ := h0
  rw [hn'] at hlo hhi hne
  have h3 : (n : ℝ) < 2 := by nlinarith
  have h4 : (0 : ℝ) < n := by nlinarith
  have h5 : n < 2 := by exact_mod_cast h3
  have h6 : 0 < n := by exact_mod_cast h4
  have : n = 1 := by omega
  subst this; simp at hne

theorem thm4_simple_polygon_final {k : ℕ} [NeZero k] (hk : 3 ≤ k) (P : SimpleLoop k) (hinj : Function.Injective P.v) :
    (TriplesR (loopRegion P)).Finite ∧ (TriplesR (loopRegion P)).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * k ^ 6 := by
  obtain ⟨N, E, hN, hE, hphi, hvt⟩ := exists_dissection_phi_vtx k hk P hinj
  have hN0 : 0 < N := by omega
  obtain ⟨hM, hsum⟩ := anglesum_of_phi E hN0 hphi
  obtain ⟨hfin, hcard⟩ := thm4_simple_polygon P E hE hN0 hM hsum
  refine ⟨hfin, le_trans hcard ?_⟩
  have hsub : cornerSet E ⊆ Finset.univ.image P.v := fun X hX => by
    obtain ⟨i, hi⟩ := hvt X (cornerSet_sub_vtxSet E hN0 hX)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  have hc : (cornerSet E).card ≤ k := by
    calc (cornerSet E).card ≤ (Finset.univ.image P.v).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
      _ = k := by simp
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc 6)

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.thm4_simple_polygon_final
