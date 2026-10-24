import Mathlib
import Erdos634.AngleSumDissection
import Erdos634.TilePlacement
import Erdos634.RegionDissection
import Erdos634.Draft.LaczFormal23D
import Erdos634.Draft.LaczFormal1990P

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part E: angle sums of a rectangle dissection

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), eqs (10)-(12), p.294), Beeson-Zhang.

`sum_localAngle_rect`: for a `RegionDissection` of `Rect W H` and any `p` of the rectangle, the tiles' local angles at `p` sum to
`theta in {pi/2, pi, 2 pi}`, and `theta = pi/2` at the origin.  (The analogue of `Dissection.sum_localAngle_eq`, whose target is a
triangle, for the rectangle: the right-hand side comes from the local area `rect_local` of part D.)
-/

open MeasureTheory Set Metric
open scoped ENNReal
open Erdos634.Geometry Erdos634.RegionDissection

namespace Erdos634.Laczkovich.L23E

open Erdos634.Laczkovich.L1990N (Rect)

/-- The tiles partition any trace of the region, a.e. -/
theorem region_volume_inter_ball_eq_sum {N : ℕ} (R : RegionDissection N) (x : Plane) (r : ℝ) :
    volume (R.region ∩ Metric.ball x r) = ∑ i, volume ((R.tile i).carrier ∩ Metric.ball x r) := by
  have h := measure_biUnion_finset₀ (μ := volume)
    (s := (Finset.univ : Finset (Fin N)))
    (f := fun i => (R.tile i).carrier ∩ Metric.ball x r)
    (fun i _ j _ hij => measure_mono_null
      (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left)
      (Erdos634.Laczkovich.L1990P.tile_aedisjoint R hij))
    (fun i _ => ((R.tile i).nullMeasurableSet).inter
      Metric.isOpen_ball.measurableSet.nullMeasurableSet)
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin N)), ((R.tile i).carrier ∩ Metric.ball x r))
          = R.region ∩ Metric.ball x r := by
    simp only [Finset.mem_univ, Set.iUnion_true]
    rw [← Set.iUnion_inter, R.covers]
  rw [hU] at h
  exact h

/-- **The angle sum at a point of a rectangle dissection.** -/
theorem sum_localAngle_rect {N : ℕ} (R : RegionDissection N) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hreg : R.region = Rect W H) (p : Plane) (hp : p ∈ Rect W H) :
    ∃ θ : ℝ, (θ = Real.pi / 2 ∨ θ = Real.pi ∨ θ = 2 * Real.pi) ∧
      (p 0 = 0 → p 1 = 0 → θ = Real.pi / 2) ∧ ∑ i, (R.tile i).localAngle p = θ := by
  classical
  obtain ⟨θ, hθ, hcor, r1, hr1, hvol1⟩ := Erdos634.Laczkovich.L23D.rect_local W H hW hH p hp
  have hmem : p ∈ ⋃ i, (R.tile i).carrier := by rw [R.covers, hreg]; exact hp
  obtain ⟨i0, _⟩ := Set.mem_iUnion.mp hmem
  have hN : 0 < N := Fin.pos i0
  choose ri hri hcontrib using fun i => (R.tile i).volume_inter_ball_localAngle p
  obtain ⟨r0, hr0, hr0le⟩ := exists_common_radius hN ri hri
  set r : ℝ := min r1 r0 with hrdef
  have hrpos : 0 < r := lt_min hr1 hr0
  have hsum := region_volume_inter_ball_eq_sum R p r
  rw [hreg, hvol1 r hrpos (min_le_left _ _)] at hsum
  have htiles : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      volume ((R.tile i).carrier ∩ Metric.ball p r)
        = ENNReal.ofReal ((R.tile i).localAngle p / 2 * r ^ 2) := fun i _ =>
    hcontrib i r hrpos ((min_le_right _ _).trans (hr0le i))
  rw [Finset.sum_congr rfl htiles,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by
      have := (R.tile i).localAngle_nonneg p
      positivity)] at hsum
  have hθnn : 0 ≤ θ := by rcases hθ with h | h | h <;> rw [h] <;> positivity
  have hreal := (ENNReal.ofReal_eq_ofReal_iff
    (by positivity)
    (Finset.sum_nonneg fun i _ => by
      have := (R.tile i).localAngle_nonneg p
      positivity)).mp hsum
  have hfact : ∑ i, (R.tile i).localAngle p / 2 * r ^ 2
      = (∑ i, (R.tile i).localAngle p) * (r ^ 2 / 2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfact] at hreal
  have hr2 : (0 : ℝ) < r ^ 2 / 2 := by positivity
  refine ⟨θ, hθ, hcor, ?_⟩
  have hkey : (∑ i, (R.tile i).localAngle p) * (r ^ 2 / 2) = θ * (r ^ 2 / 2) := by
    rw [← hreal]; ring
  exact mul_right_cancel₀ hr2.ne' hkey

end Erdos634.Laczkovich.L23E
