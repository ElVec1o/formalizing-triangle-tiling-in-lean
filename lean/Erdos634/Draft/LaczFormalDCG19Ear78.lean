-- Draft/LaczFormalDCG19Ear78.lean -- H2 (accounting): total defect `PHIV E V = ∑_{X∈V} phi (dens E X)`; `PHIV_tile` (a triangle has total defect 2π), `PHIV_union` (union law with the overlap count C).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear77
import Erdos634.MarchFlank
import Erdos634.RouteOneVertexKill

open scoped Classical
open MeasureTheory Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

/-- total defect of `E` summed over the finite set `V` -/
noncomputable def PHIV {N : ℕ} (E : RegionDissection N) (V : Finset Plane) : ℝ := ∑ X ∈ V, phi (dens E X)

theorem PHIV_eq_of_sub {N : ℕ} (E : RegionDissection N) (hN : 0 < N) (V : Finset Plane) (hV : vtxSet E ⊆ V) :
    PHIV E V = PHIV E (vtxSet E) := by
  unfold PHIV
  symm
  apply Finset.sum_subset hV
  intro X _ hX
  exact phi_dens_zero E hN X hX

set_option maxHeartbeats 1600000 in
theorem vtxSet_union_sub {M N : ℕ} (R1 : RegionDissection M) (R2 : RegionDissection N)
    (hdisj : Disjoint (interior R1.region) (interior R2.region)) :
    vtxSet (unionRegion R1 R2 hdisj) ⊆ vtxSet R1 ∪ vtxSet R2 := by
  intro X hX
  obtain ⟨j, k, hjk⟩ := (mem_vtxSet (D := unionRegion R1 R2 hdisj)).mp hX
  revert hjk
  refine Fin.addCases (motive := fun j => ((unionRegion R1 R2 hdisj).tile j).pts k = X → X ∈ vtxSet R1 ∪ vtxSet R2)
    (fun i hjk => ?_) (fun i hjk => ?_) j
  · rw [unionRegion_tile_left] at hjk
    exact Finset.mem_union_left _ ((mem_vtxSet (D := R1)).mpr ⟨i, k, hjk⟩)
  · rw [unionRegion_tile_right] at hjk
    exact Finset.mem_union_right _ ((mem_vtxSet (D := R2)).mpr ⟨i, k, hjk⟩)

theorem PHIV_union {M N : ℕ} (R1 : RegionDissection M) (R2 : RegionDissection N) (hM : 0 < M) (hN : 0 < N)
    (hdisj : Disjoint (interior R1.region) (interior R2.region)) (V : Finset Plane) :
    PHIV (unionRegion R1 R2 hdisj) V = PHIV R1 V + PHIV R2 V -
      Real.pi * ((V.filter (fun X => 0 < dens R1 X ∧ 0 < dens R2 X ∧ dens R1 X + dens R2 X < 2 * Real.pi)).card : ℝ) := by
  unfold PHIV
  have hle : ∀ X, dens R1 X + dens R2 X ≤ 2 * Real.pi := fun X => by
    rw [← dens_union R1 R2 hdisj X]; exact dens_le _ (by omega) X
  have : ∀ X ∈ V, phi (dens (unionRegion R1 R2 hdisj) X) = phi (dens R1 X) + phi (dens R2 X) -
      Real.pi * (if 0 < dens R1 X ∧ 0 < dens R2 X ∧ dens R1 X + dens R2 X < 2 * Real.pi then 1 else 0) := by
    intro X _
    rw [dens_union]
    exact phi_add _ _ (dens_nonneg _ _) (dens_nonneg _ _) (hle X)
  rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole]

theorem PHIV_tile (T : Tri) : ∑ X ∈ Finset.univ.image T.pts, phi (T.localAngle X) = 2 * Real.pi := by
  rw [Finset.sum_image (fun a _ b _ h => T.indep.injective h)]
  have hpi := Real.pi_pos
  have : ∀ k : Fin 3, phi (T.localAngle (T.pts k)) = Real.pi - cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2)) := by
    intro k
    rw [Tri.localAngle_vertex]
    unfold phi
    have h0 := Erdos634.MarchFlank.cornerAngle_pos T k
    have h1 := Erdos634.RouteOneVertexKill.cornerAngle_lt_pi T k
    rw [if_pos ⟨h0, by linarith⟩]
  rw [Finset.sum_congr rfl (fun k _ => this k), Finset.sum_sub_distrib]
  have hs := cornerAngle_sum T
  simp only [Fin.sum_univ_three] at hs ⊢
  simp
  linarith

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.PHIV_tile
