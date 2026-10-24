-- Draft/LaczFormalDCG19Ear80.lean -- H2 (density lemmas): `isClosed_region` (the region of a RegionDissection is closed), `dens_pos_mem` (dens > 0 forces X ∈ region),
--   `dens_eq_two_pi_of_ball` (a ball inside the region has density 2π).  Both from `vol_coarse`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear79

open scoped Classical
open MeasureTheory Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

theorem isClosed_region {N : ℕ} (E : RegionDissection N) : IsClosed E.region := by
  rw [← E.covers]
  exact isClosed_iUnion_of_finite (fun i => ((Set.finite_range (E.tile i).pts).isCompact_convexHull ℝ).isClosed)

theorem dens_pos_mem {N : ℕ} (E : RegionDissection N) (hN : 0 < N) (X : Plane) (h : 0 < dens E X) : X ∈ E.region := by
  obtain ⟨ρ, hρ, hv⟩ := vol_coarse E hN X
  rw [← (isClosed_region E).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hr : 0 < min ρ ε := lt_min hρ hε
  have h1 := hv (min ρ ε) hr (min_le_left _ _)
  have hpos : volume (E.region ∩ Metric.ball X (min ρ ε)) ≠ 0 := by
    rw [h1]
    have : 0 < dens E X / 2 * min ρ ε ^ 2 := by positivity
    exact (ENNReal.ofReal_pos.mpr this).ne'
  obtain ⟨y, hy1, hy2⟩ := MeasureTheory.nonempty_of_measure_ne_zero hpos
  refine ⟨y, hy1, ?_⟩
  rw [dist_comm]
  exact lt_of_lt_of_le (Metric.mem_ball.mp hy2) (min_le_right _ _)

theorem dens_eq_two_pi_of_ball {N : ℕ} (E : RegionDissection N) (hN : 0 < N) (X : Plane) (ρ : ℝ) (hρ : 0 < ρ)
    (hb : Metric.ball X ρ ⊆ E.region) : dens E X = 2 * Real.pi := by
  obtain ⟨ρ0, hρ0, hv⟩ := vol_coarse E hN X
  have hr : 0 < min ρ0 ρ := lt_min hρ0 hρ
  have h1 := hv (min ρ0 ρ) hr (min_le_left _ _)
  have hsub : Metric.ball X (min ρ0 ρ) ⊆ E.region := fun y hy => hb (Metric.ball_subset_ball (min_le_right _ _) hy)
  rw [Set.inter_eq_right.mpr hsub, Erdos634.Geometry.volume_ball_plane X hr.le] at h1
  have hnn := dens_nonneg E X
  have h3 := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp h1
  have hr2 : 0 < min ρ0 ρ ^ 2 := by positivity
  change Real.pi * min ρ0 ρ ^ 2 = dens E X / 2 * min ρ0 ρ ^ 2 at h3
  nlinarith

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.dens_eq_two_pi_of_ball
