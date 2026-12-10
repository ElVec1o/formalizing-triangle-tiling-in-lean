import Mathlib
import Erdos634.Draft.LaczFormal4a
import Erdos634.Draft.LaczFormalRGWalk2
import Erdos634.Draft.LaczFormalRGBdy3

/-!
# Wk47C: the corner-angle sum at a vertex where the region is locally a triangle (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 14, second half: "the triangles at V have angles adding up to delta"), Beeson-Zhang
(`LaczFormal4a.scorner_A`, `LaczFormalRGWalk2.poly_vertex_is_tile_vertex`, `LaczFormalRGBdy2.fan_vertex_poly`: the proofs below are those proofs, with
the ConvPoly local triangle `P.locTri` replaced by an arbitrary `Tri` `T` and the hypothesis `region ∩ ball = T.carrier ∩ ball` near `T.pts 1`).

Atoms (b3)-(b5) of SUBATOM.md.  The ConvPoly statements use convexity ONLY through `ConvPoly.vertex_local_T` (the polygon coincides near `v_{k+1}` with the local triangle).
* `tile_vertex_of_local`: if a `RegionDissection` `D` has `region ∩ ball(T.pts 1, rho) = T.carrier ∩ ball`, then `T.pts 1` is a corner of some tile of `D`.
* `scorner_local`: for such `D : SimRD N` (any labelling `idx` of the tile corners by the model's angles) the corner angles of the tiles at `T.pts 1` add up to `T.localAngle (T.pts 1)`.
-/

namespace Erdos634.Draft.Wk47C

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.KConj
open Erdos634.Draft.LaczFormal.RG

variable {N : ℕ}

theorem tile_vertex_of_local (D : RegionDissection N) (T : Tri) {ρ : ℝ} (hρ : 0 < ρ)
    (hiff : ∀ y, dist y (T.pts 1) < ρ → (y ∈ D.region ↔ y ∈ T.carrier)) :
    ∃ i k, (D.tile i).pts k = T.pts 1 := by
  classical
  have hV : T.pts 1 ∈ D.region := (hiff _ (by simpa using hρ)).mpr (subset_convexHull ℝ _ ⟨1, rfl⟩)
  have hcov : T.pts 1 ∈ ⋃ i, (D.tile i).carrier := by rw [D.covers]; exact hV
  obtain ⟨i0, hi0⟩ := Set.mem_iUnion.mp hcov
  have hN : 0 < N := Fin.pos i0
  have hsum := sum_localAngle_tri D hN T hρ hiff
  have hT1' : T.localAngle (T.pts 1) < Real.pi := by
    rw [Tri.localAngle_vertex]
    exact Erdos634.RouteOneVertexKill.cornerAngle_lt_pi _ 1
  have hle : (D.tile i0).localAngle (T.pts 1) ≤ ∑ i', (D.tile i').localAngle (T.pts 1) :=
    Finset.single_le_sum (f := fun i' => (D.tile i').localAngle (T.pts 1)) (fun i' _ => (D.tile i').localAngle_nonneg _) (Finset.mem_univ i0)
  rw [hsum] at hle
  rcases Erdos634.PinPlumbing.localAngle_cases (D.tile i0) (T.pts 1) with ⟨j, hj, -⟩ | h2 | h1 | h0
  · exact ⟨i0, j, hj.symm⟩
  · exfalso; have := Real.pi_pos; linarith
  · exfalso; linarith
  · exact absurd h0 (Erdos634.MarchFlank.localAngle_ne_zero_of_mem _ hi0)

theorem scorner_local (D : SimRD N) (T : Tri) {ρ : ℝ} (hρ : 0 < ρ)
    (hiff : ∀ y, dist y (T.pts 1) < ρ → (y ∈ D.region ↔ y ∈ T.carrier))
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) :
    sAsum D idx (T.pts 1) = T.localAngle (T.pts 1) := by
  classical
  have hpi := Real.pi_pos
  have hvert := tile_vertex_of_local D.toRegionDissection T hρ hiff
  set V := T.pts 1 with hVdef
  obtain ⟨pT, qT, F, hcr, h1, h2, h3, h4, h5, -⟩ := extFan_corner_shape D.toRegionDissection T 1 hρ hiff hvert
  have hqT : qT ≠ 0 := by intro h; rw [h] at hcr; unfold crs at hcr; simp at hcr
  obtain ⟨i0, k0, hk0⟩ := hvert
  have hN : 0 < N := Fin.pos i0
  have hmem0 : V ∈ (D.tile i0).carrier := hk0 ▸ subset_convexHull ℝ _ ⟨k0, rfl⟩
  have hsumT := corner_tile_sum D.toRegionDissection F hcr h1 h2 h3 h4
  have hwlt := wd_lt_pi_of_crs_pos hcr
  have hwpos := wd_pos (Or.inl hcr : SecOK pT qT)
  have hnostr : ∀ x : AtV D.toRegionDissection V, ∃ k, (D.tile x.1).pts k = V := by
    intro x
    rcases F.hspec x with ⟨k, hk, -⟩ | ⟨hnv, m', -, -, hq, -⟩
    · exact ⟨k, hk⟩
    · exfalso
      have hw : wd (F.p x) (F.q x) = Real.pi := by rw [hq]; exact wd_straight (F.hok x).ne_p
      have hle : wd (F.p x) (F.q x) ≤ ∑ y : AtV D.toRegionDissection V, wd (F.p y) (F.q y) :=
        Finset.single_le_sum (f := fun y => wd (F.p y) (F.q y)) (fun y _ => (wd_pos (F.hok y)).le) (Finset.mem_univ x)
      linarith
  have hErdos634.Draft.LaczFormal.RG.Strn : Erdos634.Draft.LaczFormal.RG.Strn D.toRegionDissection V = ∅ := by
    ext j
    simp only [Erdos634.Draft.LaczFormal.RG.Strn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and, not_forall, not_not]
    intro hj
    exact hnostr ⟨j, hj⟩
  have hang := shead_angle_sum_gen D idx hidxA F
  have hvirt : ∑ j : Bool, wd (F.pe j) (F.qe j) = Real.pi + (Real.pi - wd pT qT) := by
    rw [Fintype.sum_bool, h1, h2, h3, h4, wd_straight hqT, wd_neg_left hcr]; ring
  rw [hErdos634.Draft.LaczFormal.RG.Strn, hvirt] at hang
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hang
  have hAsum : sAsum D idx V = wd pT qT := by unfold sAsum; linarith
  have hs := sum_localAngle_tri D.toRegionDissection hN T hρ hiff
  have hwdt := tiles_angle_sum D.toRegionDissection V F.p F.q F.hwd
  have hwdT : wd pT qT = T.localAngle V := by
    rw [← hsumT, hwdt]; exact hs
  rw [hAsum, hwdT]

end Erdos634.Draft.Wk47C

#print axioms Erdos634.Draft.Wk47C.tile_vertex_of_local
#print axioms Erdos634.Draft.Wk47C.scorner_local
