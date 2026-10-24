import Mathlib
import Erdos634.Draft.L1990NC3G
import Erdos634.Draft.LaczFormal1990F6b

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- non-convex part NC3-H: the frontier is straight at a non-vertex point

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 1), Beeson-Zhang.

`straight_at_nonvertex`: if `p` is a frontier point of the region of a dissection and `p` is a vertex of no tile, then near `p` the
frontier lies on one line through `p` (the zero set of a nonconstant affine functional vanishing at `p`).  Each tile through `p`
has `p` in the relative interior of a side (the interior case contradicts `p` in the frontier); two such tiles whose side lines differ
would have overlapping interiors (a common positive direction, `common_pos_dir`).
-/

namespace Erdos634.Laczkovich.L1990NC3

open MeasureTheory Set Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Filter Topology
open Erdos634.Laczkovich.L1990F6b (isCompact_region)

theorem aff_eval (ℓ : Plane →ᵃ[ℝ] ℝ) (p w : Plane) : ℓ (p + w) = ℓ p + ℓ.linear w := by
  have := ℓ.map_vadd p w
  simpa [vadd_eq_add, add_comm] using this

theorem aff_eval' (ℓ : Plane →ᵃ[ℝ] ℝ) (p y : Plane) : ℓ y = ℓ p + ℓ.linear (y - p) := by
  have := aff_eval ℓ p (y - p)
  rwa [add_sub_cancel] at this

theorem straight_at_nonvertex {N : ℕ} (R : RegionDissection N) {p : Plane} (hp : p ∈ frontier R.region)
    (hv : ∀ (t : Fin N) (k : Fin 3), (R.tile t).pts k ≠ p) :
    ∃ ℓ : Plane →ᵃ[ℝ] ℝ, ℓ.linear ≠ 0 ∧ ℓ p = 0 ∧
      ∃ ρ > 0, ∀ y ∈ Metric.ball p ρ, y ∈ frontier R.region → ℓ y = 0 := by
  classical
  have hclosed : IsClosed R.region := (isCompact_region R).isClosed
  have hpR : p ∈ R.region := by
    have := frontier_subset_closure hp
    rwa [hclosed.closure_eq] at this
  have hnint : p ∉ interior R.region := hp.2
  have hsub : ∀ t, (R.tile t).carrier ⊆ R.region := fun t => by
    rw [← R.covers]; exact Set.subset_iUnion (fun i => (R.tile i).carrier) t
  have hint_tile : ∀ t, interior (R.tile t).carrier ⊆ interior R.region := fun t => interior_mono (hsub t)
  have hkey : ∀ t, p ∈ (R.tile t).carrier → ∃ k, (R.tile t).basis.coord k p = 0 ∧
      ∀ j, j ≠ k → 0 < (R.tile t).basis.coord j p := by
    intro t ht
    have hx : ∀ k, p ≠ (R.tile t).pts k := fun k h => hv t k h.symm
    rcases (R.tile t).classify hx with h | h | ⟨k, hk⟩
    · exact absurd (hint_tile t (((R.tile t).mem_interior_iff_coord_pos p).mpr h)) hnint
    · exact h
    · rw [(R.tile t).carrier_eq_nonneg_coord] at ht; exact absurd (ht k) (not_le.mpr hk)
  choose! kk hkk using hkey
  have hev : ∀ᶠ y in 𝓝 p, ∀ t, (p ∉ (R.tile t).carrier → y ∉ (R.tile t).carrier) ∧
      (p ∈ (R.tile t).carrier → ∀ j, j ≠ kk t → 0 < (R.tile t).basis.coord j y) := by
    rw [Filter.eventually_all]
    intro t
    refine Filter.Eventually.and ?_ ?_
    · by_cases ht : p ∈ (R.tile t).carrier
      · exact Filter.Eventually.of_forall (fun y h => absurd ht h)
      · have : (R.tile t).carrierᶜ ∈ 𝓝 p := (R.tile t).isCompact.isClosed.isOpen_compl.mem_nhds ht
        filter_upwards [this] with y hy _ using hy
    · by_cases ht : p ∈ (R.tile t).carrier
      · have : ∀ᶠ y in 𝓝 p, ∀ j, j ≠ kk t → 0 < (R.tile t).basis.coord j y := by
          rw [Filter.eventually_all]
          intro j
          by_cases hj : j = kk t
          · exact Filter.Eventually.of_forall (fun y h => absurd hj h)
          · have hc : Continuous ((R.tile t).basis.coord j) := AffineMap.continuous_of_finiteDimensional _
            have hpos := (hkk t ht).2 j hj
            filter_upwards [(hc.tendsto p).eventually (lt_mem_nhds hpos)] with y hy _ using hy
        filter_upwards [this] with y hy _ using hy
      · exact Filter.Eventually.of_forall (fun y h => absurd h ht)
  obtain ⟨ρ, hρ, hρev⟩ := Metric.eventually_nhds_iff.mp hev
  have hpR' := hpR
  rw [← R.covers] at hpR'
  obtain ⟨t0, ht0⟩ := Set.mem_iUnion.mp hpR'
  set ℓ : Plane →ᵃ[ℝ] ℝ := (R.tile t0).basis.coord (kk t0) with hℓ
  have hℓp : ℓ p = 0 := (hkk t0 ht0).1
  have hℓne : ℓ.linear ≠ 0 := (R.tile t0).coord_linear_ne_zero (kk t0)
  -- parallelism of the side directions
  have hpar : ∀ t, p ∈ (R.tile t).carrier → ∀ w, ((R.tile t).basis.coord (kk t)).linear w = 0 → ℓ.linear w = 0 := by
    intro t ht w hw
    by_cases htt : t = t0
    · subst htt; exact hw
    have hℓt : ((R.tile t).basis.coord (kk t)).linear ≠ 0 := (R.tile t).coord_linear_ne_zero (kk t)
    refine par_kernel ℓ.linear _ hℓne hℓt ?_ w hw
    rintro ⟨v, hv1, hv2⟩
    set ε : ℝ := ρ / (2 * (‖v‖ + 1)) with hε
    have hε0 : 0 < ε := by positivity
    have hdist : dist (p + ε • v) p < ρ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      have : ε * ‖v‖ ≤ ρ / 2 := by
        rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [norm_nonneg v]
      linarith
    have hy := hρev hdist
    have hy0 := (hy t0).2 ht0
    have hyt := (hy t).2 ht
    have h0 : 0 < ℓ (p + ε • v) := by
      rw [aff_eval, hℓp, map_smul, hv1]; simpa using hε0
    have h1 : 0 < ((R.tile t).basis.coord (kk t)) (p + ε • v) := by
      rw [aff_eval, (hkk t ht).1, map_smul, hv2]; simpa using hε0
    have hi0 : p + ε • v ∈ interior (R.tile t0).carrier := by
      rw [(R.tile t0).mem_interior_iff_coord_pos]
      intro j
      by_cases hj : j = kk t0
      · subst hj; exact h0
      · exact hy0 j hj
    have hi1 : p + ε • v ∈ interior (R.tile t).carrier := by
      rw [(R.tile t).mem_interior_iff_coord_pos]
      intro j
      by_cases hj : j = kk t
      · subst hj; exact h1
      · exact hyt j hj
    exact Set.disjoint_left.mp (R.interiors_disjoint htt) hi1 hi0
  refine ⟨ℓ, hℓne, hℓp, ρ, hρ, fun y hyb hyf => ?_⟩
  have hyR : y ∈ R.region := by
    have := frontier_subset_closure hyf
    rwa [hclosed.closure_eq] at this
  have hyR' := hyR
  rw [← R.covers] at hyR'
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hyR'
  have hev := hρev (Metric.mem_ball.mp hyb)
  have hpt : p ∈ (R.tile t).carrier := by
    by_contra h; exact (hev t).1 h ht
  have hnotint : ¬ ∀ j, 0 < (R.tile t).basis.coord j y := fun h =>
    hyf.2 (hint_tile t (((R.tile t).mem_interior_iff_coord_pos y).mpr h))
  push Not at hnotint
  obtain ⟨j, hj⟩ := hnotint
  have hnn : ∀ i, 0 ≤ (R.tile t).basis.coord i y := by
    have := ht
    rw [(R.tile t).carrier_eq_nonneg_coord] at this
    exact this
  have hj0 : (R.tile t).basis.coord j y = 0 := le_antisymm hj (hnn j)
  have hjk : j = kk t := by
    by_contra hjk
    have := (hev t).2 hpt j hjk
    linarith
  subst hjk
  have h2 : ((R.tile t).basis.coord (kk t)).linear (y - p) = 0 := by
    have := aff_eval' ((R.tile t).basis.coord (kk t)) p y
    rw [hj0, (hkk t hpt).1] at this
    linarith
  have h3 := hpar t hpt (y - p) h2
  rw [aff_eval' ℓ p y, hℓp, h3]; simp

end Erdos634.Laczkovich.L1990NC3

#print axioms Erdos634.Laczkovich.L1990NC3.straight_at_nonvertex
