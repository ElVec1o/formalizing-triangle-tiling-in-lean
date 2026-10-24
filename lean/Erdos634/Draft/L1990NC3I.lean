import Mathlib
import Erdos634.Draft.L1990NC3H

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- non-convex part NC3-I: `vert` from a proper corner

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 1), Beeson-Zhang.

`vert_of_corner`: let `P` be an injective simple polygon and `R` a dissection of `loopRegion P`.  If the two edges at the vertex `P i`
are not collinear (`oriP (P (i-1)) (P i) (P (i+1)) <> 0`, the proper-corner hypothesis) then `P i` is a vertex of some tile.
Otherwise the frontier would be straight near `P i` (`straight_at_nonvertex`) while both edges at `P i` lie in the frontier.
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.LaczFormal.WN (edgeSetP)

namespace Erdos634.Laczkovich.L1990NC3

theorem ker_of_seg_frontier {N : ℕ} (R : RegionDissection N) (ℓ : Plane →ᵃ[ℝ] ℝ) {p q : Plane} (hℓp : ℓ p = 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hρℓ : ∀ y ∈ Metric.ball p ρ, y ∈ frontier R.region → ℓ y = 0)
    (hseg : segment ℝ p q ⊆ frontier R.region) : ℓ.linear (q - p) = 0 := by
  set s : ℝ := min 1 (ρ / (2 * (‖q - p‖ + 1))) with hs
  have hs0 : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : s ≤ ρ / (2 * (‖q - p‖ + 1)) := min_le_right _ _
  have hy : p + s • (q - p) ∈ segment ℝ p q := mem_seg_param hs0.le hs1
  have hball : p + s • (q - p) ∈ Metric.ball p ρ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    have h3 : s * (2 * (‖q - p‖ + 1)) ≤ ρ := by
      have := mul_le_mul_of_nonneg_right hs2 (show (0 : ℝ) ≤ 2 * (‖q - p‖ + 1) by positivity)
      rwa [div_mul_cancel₀ _ (by positivity)] at this
    nlinarith [norm_nonneg (q - p)]
  have h0 := hρℓ _ hball (hseg hy)
  rw [aff_eval, hℓp, map_smul] at h0
  simp only [smul_eq_mul, zero_add] at h0
  rcases mul_eq_zero.mp h0 with h | h
  · exact absurd h hs0.ne'
  · exact h

theorem vert_of_corner {N : ℕ} (R : RegionDissection N) {n : ℕ} [NeZero n] (hn : 3 ≤ n) (P : SimpleLoop n)
    (hinj : Function.Injective P.v) (hreg : R.region = loopRegion P)
    (hcorner : ∀ i : Fin n, oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0) (i : Fin n) :
    ∃ (t : Fin N) (k : Fin 3), (R.tile t).pts k = P.v i := by
  by_contra hnot
  push Not at hnot
  have hfr : frontier R.region = edgeSetP P.v := by rw [hreg]; exact frontier_loopRegion_eq hn P hinj
  have hp : P.v i ∈ frontier R.region := by
    rw [hfr]; exact Set.mem_iUnion.mpr ⟨i, left_mem_segment ℝ _ _⟩
  obtain ⟨ℓ, hℓne, hℓp, ρ, hρ, hρℓ⟩ := straight_at_nonvertex R hp hnot
  have e1 : segment ℝ (P.v i) (P.v (i + 1)) ⊆ frontier R.region := by
    rw [hfr]; exact fun z hz => Set.mem_iUnion.mpr ⟨i, hz⟩
  have e2 : segment ℝ (P.v i) (P.v (i - 1)) ⊆ frontier R.region := by
    rw [hfr, segment_symm]
    intro z hz
    refine Set.mem_iUnion.mpr ⟨i - 1, ?_⟩
    rwa [sub_add_cancel]
  have k1 := ker_of_seg_frontier R ℓ hℓp hρ hρℓ e1
  have k2 := ker_of_seg_frontier R ℓ hℓp hρ hρℓ e2
  have hc := cross_zero_of_ker ℓ.linear hℓne k1 k2
  apply hcorner i
  unfold oriP
  simp only [PiLp.sub_apply] at hc ⊢
  linear_combination hc

end Erdos634.Laczkovich.L1990NC3

#print axioms Erdos634.Laczkovich.L1990NC3.vert_of_corner
