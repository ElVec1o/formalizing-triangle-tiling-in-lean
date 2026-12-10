import Erdos634.Draft.Wk62A
import Erdos634.Draft.Wk53K
import Erdos634.Draft.Wk53H

/-!
# Wk62B: DCG 19 Theorem 3, Case I: frame helpers on segments and the clearance at an interior point of a side (atom T3-3b, part 2)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
* `fx_comb`, `fy_comb`: frame coordinates are affine; `fy_seg_pos`, `fy_seg_zero`, `fy_seg_end`, `fx_seg_ge`, `fx_seg_le`: what they say on a segment.
* `exists_clearance_at`: for `O` on the side `[v_{n-1}, v_0]` of a simple loop, `O != v_{n-1}`, `O != v_0`, the edges `[v_k, v_{k+1}]`, `0 <= k <= n-2`, are at a positive distance `rho` from `O`
  (generalizes `Wk53K.exists_clearance`, which is the case `O = v_0` for the edges `1..n-2`).
-/

namespace Erdos634.Draft.Wk62

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk25Shoe (shoe)

theorem comb_sub (V p q : Plane) {a b : ℝ} (hab : a + b = 1) : a • p + b • q - V = a • (p - V) + b • (q - V) := by
  have : V = (a + b) • V := by rw [hab, one_smul]
  conv_lhs => rw [this]
  module

theorem fx_comb (V u p q : Plane) {a b : ℝ} (hab : a + b = 1) : fx V u (a • p + b • q) = a * fx V u p + b * fx V u q := by
  unfold fx; rw [comb_sub V p q hab, inner_add_left, real_inner_smul_left, real_inner_smul_left]

theorem fy_comb (V u p q : Plane) {a b : ℝ} (hab : a + b = 1) : fy V u (a • p + b • q) = a * fy V u p + b * fy V u q := by
  unfold fy; rw [comb_sub V p q hab, inner_add_left, real_inner_smul_left, real_inner_smul_left]

theorem fy_seg_pos {V u p q z : Plane} (hp : 0 < fy V u p) (hq : 0 < fy V u q) (hz : z ∈ segment ℝ p q) : 0 < fy V u z := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [fy_comb V u p q hab]
  rcases ha.lt_or_eq with h | h
  · nlinarith [mul_pos h hp, mul_nonneg hb hq.le]
  · have : b = 1 := by linarith
    subst this; rw [← h]; simpa using hq

theorem fy_seg_zero {V u p q z : Plane} (hp : fy V u p = 0) (hq : fy V u q = 0) (hz : z ∈ segment ℝ p q) : fy V u z = 0 := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [fy_comb V u p q hab, hp, hq]; ring

theorem fy_seg_end {V u p q z : Plane} (hp : fy V u p = 0) (hq : 0 < fy V u q) (hz : z ∈ segment ℝ p q) (hz0 : fy V u z = 0) : z = p := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [fy_comb V u p q hab, hp] at hz0
  have hb0 : b = 0 := by
    have : b * fy V u q = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hq.ne'
  have ha1 : a = 1 := by linarith
  rw [hb0, ha1]; simp

theorem fx_seg_ge {V u p q z : Plane} {m : ℝ} (hp : m ≤ fx V u p) (hq : m ≤ fx V u q) (hz : z ∈ segment ℝ p q) : m ≤ fx V u z := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [fx_comb V u p q hab]
  have e : m = a * m + b * m := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

theorem fx_seg_le {V u p q z : Plane} {m : ℝ} (hp : fx V u p ≤ m) (hq : fx V u q ≤ m) (hz : z ∈ segment ℝ p q) : fx V u z ≤ m := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [fx_comb V u p q hab]
  have e : m = a * m + b * m := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hp ha, mul_le_mul_of_nonneg_left hq hb]

/-- `O` on the side `[v_{n-1}, v_0]`, distinct from both ends, is not on any edge `[v_k, v_{k+1}]`, `k + 2 <= n` -/
theorem not_mem_edge_at {n : ℕ} [NeZero n] (P : SimpleLoop n) (hn3 : 3 ≤ n) {O : Plane}
    (hO : O ∈ segment ℝ (vNP P (n - 1)) (vNP P n)) (h1 : O ≠ vNP P (n - 1)) (h2 : O ≠ vNP P n) {k : ℕ} (hk : k + 2 ≤ n) :
    O ∉ segment ℝ (vNP P k) (vNP P (k + 1)) := by
  intro hmem
  have hnn : n - 1 + 1 = n := by omega
  rcases (by omega : k = 0 ∨ k + 2 = n ∨ (1 ≤ k ∧ k + 2 ≤ n - 1)) with rfl | hk2 | ⟨hk1, hk3⟩
  · have := adjP P (n - 1)
    rw [hnn, show n - 1 + 2 = n + 1 by omega] at this
    have hm : O ∈ segment ℝ (vNP P (n - 1)) (vNP P n) ∩ segment ℝ (vNP P n) (vNP P (n + 1)) := by
      refine ⟨hO, ?_⟩
      rw [vNP_n0, vNP_n1]
      simpa using hmem
    rw [this] at hm
    exact h2 hm
  · obtain rfl : k = n - 2 := by omega
    have := adjP P (n - 2)
    rw [show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega] at this
    have hm : O ∈ segment ℝ (vNP P (n - 2)) (vNP P (n - 1)) ∩ segment ℝ (vNP P (n - 1)) (vNP P n) := by
      refine ⟨?_, hO⟩
      have e : n - 2 + 1 = n - 1 := by omega
      rw [e] at hmem; exact hmem
    rw [this] at hm
    exact h1 hm
  · have := nonadjP P (i := k) (j := n - 1) (by omega) hk3 (by omega)
    rw [hnn] at this
    exact Set.disjoint_left.mp this hmem hO

theorem exists_clearance_at {n : ℕ} [NeZero n] (P : SimpleLoop n) {O : Plane}
    (hO : O ∈ segment ℝ (vNP P (n - 1)) (vNP P n)) (h1 : O ≠ vNP P (n - 1)) (h2 : O ≠ vNP P n) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ k, k + 2 ≤ n → ∀ z ∈ segment ℝ (vNP P k) (vNP P (k + 1)), ρ ≤ ‖z - O‖ := by
  have h3 := P.three_le
  set K : Set Plane := ⋃ k ∈ Finset.Icc 0 (n - 2), segment ℝ (vNP P k) (vNP P (k + 1)) with hK
  have hKc : IsCompact K :=
    (Finset.finite_toSet (Finset.Icc 0 (n - 2))).isCompact_biUnion (fun k _ => Erdos634.Draft.LaczFormal4E.isCompact_seg _ _)
  have hKne : K.Nonempty := ⟨vNP P 0, Set.mem_biUnion (x := 0) (by simp) (left_mem_segment ℝ _ _)⟩
  have hV : O ∉ K := by
    intro h
    obtain ⟨k, hk, hmem⟩ := Set.mem_iUnion₂.mp h
    have hk' := Finset.mem_Icc.mp hk
    exact not_mem_edge_at P h3 hO h1 h2 (by omega) hmem
  have hpos : 0 < Metric.infDist O K := (hKc.isClosed.notMem_iff_infDist_pos hKne).mp hV
  refine ⟨Metric.infDist O K, hpos, fun k hk z hz => ?_⟩
  have hzK : z ∈ K := Set.mem_biUnion (x := k) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) hz
  have := Metric.infDist_le_dist_of_mem (x := O) hzK
  rwa [dist_eq_norm, norm_sub_rev] at this

end Erdos634.Draft.Wk62
