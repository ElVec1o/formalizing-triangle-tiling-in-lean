-- Draft/LaczFormalDCG19PolyE.lean -- angle sums of a fine dissection from a COARSE triangulation of the same region (non-convex allowed).
--   `sum_la_coarse`: if `D` and `E` are `RegionDissection`s (nonempty) of the same region, the summed tile local angles at every point agree.
--   `cornerData_of_triangulation`: CornerData for a polygon given as a union of triangles (a triangulation `E`; every simple polygon has one, existence
--   NOT proved here): the corner sums and the pi/2pi sums are read off the coarse triangles.  Rectilinear polygons: angles in {pi/2, 3pi/2}.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19PolyD

open scoped Classical
open MeasureTheory Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 6400000

theorem vol_coarse {N' : ℕ} (E : RegionDissection N') (hN' : 0 < N') (V : Plane) :
    ∃ ρ > 0, ∀ r, 0 < r → r ≤ ρ → volume (E.region ∩ Metric.ball V r) =
      ENNReal.ofReal ((∑ j, (E.tile j).localAngle V) / 2 * r ^ 2) := by
  choose ri hri hcontrib using fun j => (E.tile j).volume_inter_ball_localAngle V
  obtain ⟨r0, hr0, hr0le⟩ := Erdos634.Geometry.exists_common_radius hN' ri hri
  refine ⟨r0, hr0, fun r hr hrle => ?_⟩
  rw [volume_inter_ball_eq_sum E V r]
  have htiles : ∀ j ∈ (Finset.univ : Finset (Fin N')), volume ((E.tile j).carrier ∩ Metric.ball V r)
      = ENNReal.ofReal ((E.tile j).localAngle V / 2 * r ^ 2) := fun j _ => hcontrib j r hr (hrle.trans (hr0le j))
  rw [Finset.sum_congr rfl htiles, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => by
    have := (E.tile j).localAngle_nonneg V
    positivity)]
  congr 1
  rw [Finset.sum_div, Finset.sum_mul]

theorem sum_la_coarse {N N' : ℕ} (D : RegionDissection N) (E : RegionDissection N') (hN : 0 < N) (hN' : 0 < N')
    (hreg : D.region = E.region) (V : Plane) :
    ∑ i, (D.tile i).localAngle V = ∑ j, (E.tile j).localAngle V := by
  obtain ⟨ρ, hρ, hv⟩ := vol_coarse E hN' V
  refine sum_localAngle_of_vol D hN V _ (Finset.sum_nonneg fun j _ => (E.tile j).localAngle_nonneg V) ρ hρ (fun r hr hrle => ?_)
  rw [hreg, hv r hr hrle]

/-- **`CornerData` for a polygon given by a triangulation `E`.** Hypotheses are read off the coarse triangles. -/
noncomputable def cornerData_of_triangulation {N N' M : ℕ} (D : SimRD N) (E : RegionDissection N') (hN : 0 < N) (hN' : 0 < N')
    (hreg : D.region = E.region) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (θ : Fin M → ℝ)
    (hθ : ∀ k, 0 < θ k ∧ θ k < 2 * Real.pi ∧ θ k ≠ Real.pi) (corner : Fin M → Plane) (hinj : Function.Injective corner)
    (hcorner : ∀ k, ∑ j, (E.tile j).localAngle (corner k) = θ k)
    (hother : ∀ X ∈ vtxSet D.toRegionDissection, (∀ k, X ≠ corner k) →
      ∑ j, (E.tile j).localAngle X = Real.pi ∨ ∑ j, (E.tile j).localAngle X = 2 * Real.pi) :
    CornerData D idx θ :=
  cornerData_of_density D idx hidxA θ hθ corner hinj (fun k => by rw [sum_la_coarse D.toRegionDissection E hN hN' hreg]; exact hcorner k)
    (fun X hX hne => by rw [sum_la_coarse D.toRegionDissection E hN hN' hreg]; exact hother X hX hne)

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.sum_la_coarse
#print axioms Erdos634.Draft.LaczFormal4.cornerData_of_triangulation
