-- Draft/LaczFormal4z.lean -- NON-VACUITY of `thm4_convex` / `tiling_to_msys` (LaczFormal4y): an IRREGULAR dissection exists.
--   `irregular_witness`: a dissection of an equilateral triangle (as `ConvPoly 3`) into triangles with all angles pi/3 can be labelled (corner types) so that it is irregular:
--      each corner of the target carries exactly one tile corner (angle pi/3 = one tile angle), and the three target corners are given the three different types; then every pair of types is separated at a target corner.
--   `thm4_witness`: for the scale-2 ladder `D_i` of an equilateral tile (4 tiles) the set `TilingTriples P` is non-empty (it contains (1/3,1/3,1/3)).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Rosu (ladder), Beeson-Zhang.
import Erdos634.Draft.LaczFormal4y
import Erdos634.Draft.LaczFormal4e
import Erdos634.Draft.LaczFormalL6Wit1

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 6400000

theorem exists_perm_extend : ∀ g : Fin 3 → Option (Fin 3), (∀ k k' a, g k = some a → g k' = some a → k = k') →
    ∃ σ : Equiv.Perm (Fin 3), ∀ k a, g k = some a → σ k = a := by decide

theorem sum_scnt_eq_card {N : ℕ} (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3)) (X : Plane) :
    ∑ l, scnt D idx X l = (Finset.univ.filter (fun p : Fin N × Fin 3 => (D.tile p.1).pts p.2 = X)).card := by
  have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter (fun p : Fin N × Fin 3 => (D.tile p.1).pts p.2 = X))
    (t := (Finset.univ : Finset (Fin 3))) (f := fun p : Fin N × Fin 3 => idx p.1 p.2) (fun _ _ => Finset.mem_univ _)
  rw [this]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  unfold scnt
  congr 1
  ext p
  simp [and_comm]

theorem irregular_witness {N : ℕ} (D : SimRD N) (P : ConvPoly 3) (hreg : D.region = P.carrier)
    (H1 : ∀ k, D.model.angleAt k = Real.pi / 3) (H2 : ∀ i k, (D.tile i).angleAt k = Real.pi / 3)
    (H3 : ∀ k, P.angle k = Real.pi / 3) :
    ∃ idx : Fin N → Equiv.Perm (Fin 3), (∀ i k, D.model.angleAt (idx i k) = (D.tile i).angleAt k) ∧ Irregular D idx := by
  have hpi := Real.pi_pos
  haveI : HasFansC D.toRegionDissection := hasFansC_poly _ P hreg
  have hvalid : ∀ idx : Fin N → Equiv.Perm (Fin 3), ∀ i k, D.model.angleAt (idx i k) = (D.tile i).angleAt k :=
    fun idx i k => by rw [H1, H2]
  -- exactly one tile corner at each target corner
  have hone : ∀ k : Fin 3, ∃ p : Fin N × Fin 3, ∀ q : Fin N × Fin 3, (D.tile q.1).pts q.2 = P.v (k + 1) ↔ q = p := by
    intro k
    have hvert : ∃ j k', (D.tile j).pts k' = P.v (k + 1) := poly_vertex_is_tile_vertex D.toRegionDissection P hreg (k + 1)
    have hA := scorner_A D P hreg (fun _ => 1) (hvalid _) k hvert
    have hsum : sAsum D (fun _ => 1) (P.v (k + 1)) = (∑ l, (scnt D (fun _ => 1) (P.v (k + 1)) l : ℝ)) * (Real.pi / 3) := by
      unfold sAsum
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun l _ => by rw [H1])
    rw [hsum, H3] at hA
    have h1 : (∑ l, (scnt D (fun _ => 1) (P.v (k + 1)) l : ℝ)) = 1 := by
      have := hA
      field_simp at this
      linarith
    have h2 : ∑ l, scnt D (fun _ => 1) (P.v (k + 1)) l = 1 := by exact_mod_cast h1
    rw [sum_scnt_eq_card] at h2
    obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h2
    refine ⟨p, fun q => ?_⟩
    have := Finset.ext_iff.1 hp q
    simpa using this
  choose pc hpc using hone
  have hpts : ∀ k, (D.tile (pc k).1).pts (pc k).2 = P.v (k + 1) := fun k => (hpc k (pc k)).2 rfl
  have hne : ∀ k k', k ≠ k' → pc k ≠ pc k' := by
    intro k k' hkk' h
    apply hkk'
    have := (hpts k).symm.trans (h ▸ hpts k')
    exact add_right_cancel (polyV_injective P this)
  -- partial assignment of types
  let g : Fin N → Fin 3 → Option (Fin 3) := fun i k' =>
    if (i, k') = pc 0 then some 0 else if (i, k') = pc 1 then some 1 else if (i, k') = pc 2 then some 2 else none
  have hginj : ∀ i k k' a, g i k = some a → g i k' = some a → k = k' := by
    intro i k k' a h h'
    have key : ∀ k, g i k = some a → (i, k) = pc a := by
      intro k hk
      unfold g at hk
      by_cases h0 : (i, k) = pc 0
      · rw [if_pos h0] at hk
        have : (0 : Fin 3) = a := Option.some.inj hk
        rw [← this]; exact h0
      · rw [if_neg h0] at hk
        by_cases h1 : (i, k) = pc 1
        · rw [if_pos h1] at hk
          have : (1 : Fin 3) = a := Option.some.inj hk
          rw [← this]; exact h1
        · rw [if_neg h1] at hk
          by_cases h2 : (i, k) = pc 2
          · rw [if_pos h2] at hk
            have : (2 : Fin 3) = a := Option.some.inj hk
            rw [← this]; exact h2
          · rw [if_neg h2] at hk; exact absurd hk (by simp)
    have e1 := key k h
    have e2 := key k' h'
    have := e1.trans e2.symm
    exact (Prod.mk.inj this).2
  choose σ hσ using fun i => exists_perm_extend (g i) (hginj i)
  have hidx : ∀ j : Fin 3, σ (pc j).1 (pc j).2 = j := by
    intro j
    apply hσ (pc j).1 (pc j).2 j
    unfold g
    fin_cases j
    · simp
    · have := hne 0 1 (by decide)
      simp [this.symm]
    · have h02 := hne 0 2 (by decide)
      have h12 := hne 1 2 (by decide)
      simp [h02.symm, h12.symm]
  refine ⟨σ, hvalid σ, ?_⟩
  intro l l' hll
  refine ⟨P.v (l + 1), mem_vtxSet.2 (poly_vertex_is_tile_vertex D.toRegionDissection P hreg (l + 1)), ?_⟩
  have hc : ∀ j m : Fin 3, scnt D σ (P.v (j + 1)) m = if m = j then 1 else 0 := by
    intro j m
    unfold scnt
    have hfil : (Finset.univ.filter (fun p : Fin N × Fin 3 => (D.tile p.1).pts p.2 = P.v (j + 1) ∧ σ p.1 p.2 = m)) =
        if σ (pc j).1 (pc j).2 = m then {pc j} else ∅ := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hm : σ (pc j).1 (pc j).2 = m
      · rw [if_pos hm]
        simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; exact (hpc j q).1 h1
        · rintro rfl; exact ⟨hpts j, hm⟩
      · rw [if_neg hm]
        simp only [Finset.notMem_empty, iff_false]
        rintro ⟨h1, h2⟩
        have := (hpc j q).1 h1
        subst this
        exact hm h2
    rw [hfil, hidx j]
    by_cases hmj : m = j
    · simp [hmj]
    · simp [hmj, Ne.symm hmj]
  rw [hc l l, hc l l']
  simp [Ne.symm hll]

/-- **Non-vacuity of Thm 4 (convex)**: the scale-2 ladder of an equilateral tile is an irregular dissection of an equilateral triangle. -/
theorem thm4_witness : ∃ P : ConvPoly 3, (TilingTriples P).Nonempty := by
  obtain ⟨P, hPc, τ, hτ, -⟩ := exists_convpoly_of_tri' Erdos634.Draft.LaczFormal.D_i.target
  have H3 : ∀ k, P.angle k = Real.pi / 3 := fun k => by rw [hτ]; exact Erdos634.Draft.LaczFormal.D_i_equilateral _
  have H1 : ∀ k, Erdos634.Draft.LaczFormal.D_i.model.angleAt k = Real.pi / 3 := fun k =>
    Erdos634.Draft.LaczFormal.angles_third_of_sides Erdos634.Draft.LaczFormal.TE 2 (by norm_num) Erdos634.Draft.LaczFormal.TE_opp k
  have H2 : ∀ i k, (Erdos634.Draft.LaczFormal.D_i.tile i).angleAt k = Real.pi / 3 := by
    intro i k
    obtain ⟨idx0, -, hidxA⟩ := exists_idx_both Erdos634.Draft.LaczFormal.D_i.toRegion
    exact (hidxA i k).symm.trans (H1 _)
  have hreg : (toSimRD Erdos634.Draft.LaczFormal.D_i.toRegion).region = P.carrier := by
    rw [hPc]; rfl
  obtain ⟨idx, hvalid, hirr⟩ := irregular_witness (toSimRD Erdos634.Draft.LaczFormal.D_i.toRegion) P hreg H1 H2 H3
  refine ⟨P, fun _ => 1 / 3, _, toSimRD Erdos634.Draft.LaczFormal.D_i.toRegion, idx, hreg, hvalid, ?_, hirr⟩
  intro l
  show (1 : ℝ) / 3 = Erdos634.Draft.LaczFormal.D_i.model.angleAt l / Real.pi
  rw [H1]
  have := Real.pi_pos
  field_simp

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.irregular_witness
#print axioms Erdos634.Draft.LaczFormal4.thm4_witness
