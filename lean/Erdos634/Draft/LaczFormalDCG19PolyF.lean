-- Draft/LaczFormalDCG19PolyF.lean -- Laczkovich DCG 19 (1998), Thm 4 for EVERY polygonal region that is a finite union of triangles (convex or not), with the
--   corners DEFINED from the region (no polygon type): `cornerSet E` = tile vertices of a triangulation `E` where the summed local angle `dens E X` is in (0,2 pi) \ {pi}.
--   `thm4_region`: for a triangulated region with M = |cornerSet| > 0 and `sum of corner angles < M pi` (true for every simple polygon: it equals (M-2) pi), the set of
--   ordered angle triples of IRREGULAR similar-triangle dissections of the SAME region is finite with at most c M^6 elements.
--   NOT proved here: (i) a simple-polygon type and Jordan-region facts, (ii) existence of a triangulation (ear theorem), (iii) the angle sum (M-2) pi (Euler).  These are
--   exactly what separates `thm4_region` from "every polygon A" of the print.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19PolyE

open scoped Classical
open MeasureTheory Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 6400000

variable {N' M : ℕ}

/-- Summed tile local angle at `X`. -/
noncomputable def dens (E : RegionDissection N') (X : Plane) : ℝ := ∑ j, (E.tile j).localAngle X

theorem dens_nonneg (E : RegionDissection N') (X : Plane) : 0 ≤ dens E X :=
  Finset.sum_nonneg fun j _ => (E.tile j).localAngle_nonneg X

theorem dens_le (E : RegionDissection N') (hN' : 0 < N') (X : Plane) : dens E X ≤ 2 * Real.pi := by
  obtain ⟨ρ, hρ, hv⟩ := vol_coarse E hN' X
  have h1 := hv ρ hρ le_rfl
  have h2 : volume (E.region ∩ Metric.ball X ρ) ≤ volume (Metric.ball X ρ) := measure_mono Set.inter_subset_right
  rw [h1, Erdos634.Geometry.volume_ball_plane X hρ.le] at h2
  have hnn := dens_nonneg E X
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  have hρ2 : 0 < ρ ^ 2 := by positivity
  change dens E X / 2 * ρ ^ 2 ≤ Real.pi * ρ ^ 2 at h3
  nlinarith

/-- A point that is not a vertex of any tile has summed local angle a multiple of `π`. -/
theorem dens_mul_pi (E : RegionDissection N') (X : Plane) (hX : X ∉ vtxSet E) : ∃ n : ℕ, dens E X = n * Real.pi := by
  have hv : ∀ i j, (E.tile i).pts j ≠ X := fun i j h => hX (mem_vtxSet.mpr ⟨i, j, h⟩)
  have : ∀ i, ∃ m : ℕ, (E.tile i).localAngle X = m * Real.pi := by
    intro i
    obtain ⟨m, hm⟩ := tile_extra (E.tile i) X
    refine ⟨m, ?_⟩
    rw [hm]
    have : (∑ v : Fin 3, if (E.tile i).pts v = X then (E.tile i).angleAt v else 0) = 0 :=
      Finset.sum_eq_zero (fun v _ => by simp [hv i v])
    rw [this, zero_add]
  choose m hm using this
  refine ⟨∑ i, m i, ?_⟩
  unfold dens
  push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => hm i)

/-- The corners of a triangulated region: tile vertices whose summed local angle lies in `(0, 2π) \ {π}`. -/
noncomputable def cornerSet (E : RegionDissection N') : Finset Plane :=
  (vtxSet E).filter (fun X => 0 < dens E X ∧ dens E X < 2 * Real.pi ∧ dens E X ≠ Real.pi)

theorem mem_cornerSet (E : RegionDissection N') (X : Plane) :
    X ∈ cornerSet E ↔ 0 < dens E X ∧ dens E X < 2 * Real.pi ∧ dens E X ≠ Real.pi := by
  unfold cornerSet
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  by_contra hX
  obtain ⟨n, hn⟩ := dens_mul_pi E X hX
  have hpi := Real.pi_pos
  obtain ⟨h0, h2, h1⟩ := h
  rw [hn] at h0 h2 h1
  have a : (0 : ℝ) < n := by by_contra hh; push Not at hh; nlinarith
  have b : (n : ℝ) < 2 := by nlinarith
  have a' : 0 < n := by exact_mod_cast a
  have b' : n < 2 := by exact_mod_cast b
  have : n = 1 := by omega
  apply h1; rw [this]; simp

/-- `thm4_poly` with the weaker hypothesis `Σ θ_k < M π`. -/
theorem thm4_poly_lt (hM : 0 < M) (θ : Fin M → ℝ) (hθ : ∀ k, 0 < θ k ∧ θ k < 2 * Real.pi ∧ θ k ≠ Real.pi)
    (hsum : ∑ k, θ k < (M : ℝ) * Real.pi) :
    (GenTriples θ).Finite ∧ (GenTriples θ).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * M ^ 6 := by
  haveI : NeZero M := ⟨hM.ne'⟩
  have hpi := Real.pi_pos
  have haC : ∀ k : Fin M, 0 < θ k / Real.pi ∧ θ k / Real.pi < 2 ∧ θ k / Real.pi ≠ 1 := by
    intro k
    obtain ⟨h1, h2, h3⟩ := hθ k
    refine ⟨div_pos h1 hpi, ?_, ?_⟩
    · rw [div_lt_iff₀ hpi]; linarith
    · intro h
      rw [div_eq_one_iff_eq hpi.ne'] at h
      exact h3 h
  have hsumA : ∑ k : Fin M, θ k / Real.pi < M := by
    rw [← Finset.sum_div, div_lt_iff₀ hpi]; exact hsum
  obtain ⟨hfin, hcard⟩ := lemma9 hM (fun k : Fin M => θ k / Real.pi) haC hsumA
  have hsub : GenTriples θ ⊆ S9 M (fun k : Fin M => θ k / Real.pi) := by
    rintro v ⟨N, D, idx, ⟨cd⟩, hidxA, hv, hirr⟩
    have hvfun : v = fun l => D.model.angleAt l / Real.pi := funext hv
    subst hvfun
    refine ⟨fun l => div_pos (Erdos634.MarchFlank.cornerAngle_pos D.model l) hpi, ?_, tiling_to_msys_data θ D idx cd hirr⟩
    show D.model.angleAt 0 / Real.pi + D.model.angleAt 1 / Real.pi + D.model.angleAt 2 / Real.pi = 1
    rw [← add_div, ← add_div, Erdos634.Draft.LaczFormal.angleAt_sum D.model, div_self hpi.ne']
  exact ⟨hfin.subset hsub, le_trans (Set.ncard_le_ncard hsub hfin) hcard⟩

/-- Ordered angle triples of irregular similar-triangle dissections of the region `R`. -/
def TriplesR (R : Set Plane) : Set (Fin 3 → ℝ) :=
  {v | ∃ (N : ℕ) (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3)), D.region = R ∧
    (∀ i k, D.model.angleAt (idx i k) = (D.tile i).angleAt k) ∧ (∀ l, v l = D.model.angleAt l / Real.pi) ∧ Irregular D idx}

/-- **Laczkovich DCG 19 (1998), Theorem 4 for every triangulated region (convex or not): `s_2 <= c n^6`, `n` = number of corners.** -/
theorem thm4_region (E : RegionDissection N') (hN' : 0 < N') (hM : 0 < (cornerSet E).card)
    (hsum : ∑ X ∈ cornerSet E, dens E X < ((cornerSet E).card : ℝ) * Real.pi) :
    (TriplesR E.region).Finite ∧ (TriplesR E.region).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * (cornerSet E).card ^ 6 := by
  set C := cornerSet E with hC
  set M := C.card with hMdef
  let e : C ≃ Fin M := C.equivFin
  let corner : Fin M → Plane := fun k => (e.symm k).1
  let θ : Fin M → ℝ := fun k => dens E (corner k)
  have hcm : ∀ k, corner k ∈ C := fun k => (e.symm k).2
  have hθ : ∀ k, 0 < θ k ∧ θ k < 2 * Real.pi ∧ θ k ≠ Real.pi := fun k => (mem_cornerSet E _).mp (hcm k)
  have hinj : Function.Injective corner := fun k k' h => e.symm.injective (Subtype.ext h)
  have hsumθ : ∑ k, θ k = ∑ X ∈ C, dens E X := by
    rw [← Finset.sum_coe_sort C (dens E)]
    exact Fintype.sum_equiv e.symm _ _ (fun k => rfl)
  obtain ⟨hfin, hcard⟩ := thm4_poly_lt hM θ hθ (by rw [hsumθ]; exact hsum)
  have hsub : TriplesR E.region ⊆ GenTriples θ := by
    rintro v ⟨N, D, idx, hreg, hidxA, hv, hirr⟩
    have hN : 0 < N := by
      obtain ⟨X, hX, _⟩ := hirr 0 1 (by decide)
      obtain ⟨j, _, _⟩ := mem_vtxSet.mp hX
      exact Fin.pos j
    have cd : CornerData D idx θ :=
      cornerData_of_triangulation D E hN hN' hreg idx hidxA θ hθ corner hinj (fun k => rfl) (by
        intro X hX hne
        have hpos := sAsum_pos D idx (mem_vtxSet.mp hX)
        obtain ⟨n, hn⟩ := sum_la_eq D idx hidxA X
        have hdD : ∑ i, (D.tile i).localAngle X = dens E X := sum_la_coarse D.toRegionDissection E hN hN' hreg X
        have hpi := Real.pi_pos
        have hd0 : 0 < dens E X := by
          rw [← hdD, hn]; have : (0 : ℝ) ≤ n * Real.pi := by positivity
          linarith
        have hle := dens_le E hN' X
        show dens E X = Real.pi ∨ dens E X = 2 * Real.pi
        by_contra hcon
        push Not at hcon
        have hlt : dens E X < 2 * Real.pi := lt_of_le_of_ne hle hcon.2
        have hmem : X ∈ C := (mem_cornerSet E X).mpr ⟨hd0, hlt, hcon.1⟩
        exact hne (e ⟨X, hmem⟩) (by simp [corner]))
    exact ⟨N, D, idx, ⟨cd⟩, hidxA, hv, hirr⟩
  exact ⟨hfin.subset hsub, le_trans (Set.ncard_le_ncard hsub hfin) hcard⟩

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.dens_le
#print axioms Erdos634.Draft.LaczFormal4.thm4_poly_lt
#print axioms Erdos634.Draft.LaczFormal4.thm4_region
