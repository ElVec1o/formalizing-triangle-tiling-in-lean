import Mathlib
import Erdos634.Draft.BeesonThm11

/-!
# Beeson map, batch 19d: T-T12 (Beeson III, Theorem 12, existence of a tiling of `(2 alpha, beta, alpha + beta)` with a square times `2K^2 - M^2` tiles)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Theorems 11 and 12), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed Theorem 12: `M, K` positive integers with `s = 2 sin(alpha/2) = M/K` (not necessarily lowest terms, `K` need not divide `M^2`).
Then a tiling of `ABC` (angles `(2 alpha, beta, alpha + beta)`) exists by a tile similar to `(alpha, beta, gamma)`, with a square times `2K^2 - M^2`
tiles.  Printed proof: scale `(M,K)` by `j = K` and apply Theorem 11 (`beeson_thm11`).  Here the same reduction: `(M', N', K') =
(K M, K^2 N0, K^2)` with `N0 = 2K^2 - M^2`; as in `BeesonThm11` the shape is recorded by side lengths (tile `(KM, K^2 - M^2, K^2)`, `a/c = M/K`,
target `(AC, BC, AB) = (K^2 (K^2-M^2), K M N0, K^4)`), and `M < K` is the printed range `0 < s < 1` (the tile has `gamma > pi/2`).
Witness: `(M,K) = (2,3)`: `N0 = 14`, the tile `(6,5,9)` and a `126 = 9 * 14` tiling (the printed remark).
-/

namespace Erdos634.BeesonMap19d

open Erdos634.Geometry Erdos634.Draft.FDBBaseBetaE1 Erdos634.Realizable Erdos634.BeesonThm11

theorem thm12 (M K : ℕ) (hM : 0 < M) (hMK : M < K) :
    ∃ N0 : ℕ, N0 + M ^ 2 = 2 * K ^ 2 ∧ ∃ D : CongruentDissection (K ^ 2 * N0),
      HasSides D.target ((K : ℝ) ^ 2 * ((K : ℝ) ^ 2 - (M : ℝ) ^ 2)) ((K : ℝ) * M * N0) ((K : ℝ) ^ 4) ∧
      HasSides D.model ((K : ℝ) * M) ((K : ℝ) ^ 2 - (M : ℝ) ^ 2) ((K : ℝ) ^ 2) := by
  have hK : 0 < K := by omega
  have hsq : M ^ 2 ≤ 2 * K ^ 2 := by nlinarith
  obtain ⟨N0, hN0⟩ : ∃ N0, N0 + M ^ 2 = 2 * K ^ 2 := ⟨2 * K ^ 2 - M ^ 2, by omega⟩
  refine ⟨N0, hN0, ?_⟩
  have hMK2 : M ^ 2 < K ^ 2 := by nlinarith
  have hlt : (K * M) ^ 2 < K ^ 2 * N0 := by
    have : M ^ 2 < N0 := by omega
    calc (K * M) ^ 2 = K ^ 2 * M ^ 2 := by ring
      _ < K ^ 2 * N0 := Nat.mul_lt_mul_of_pos_left this (by positivity)
  obtain ⟨D, h1, h2⟩ := beeson_thm11 (K * M) (K ^ 2 * N0) (K ^ 2) (by positivity)
    (by have : (K * M) ^ 2 + K ^ 2 * N0 = K ^ 2 * (N0 + M ^ 2) := by ring
        rw [this, hN0]; ring) hlt ⟨N0, rfl⟩
  have hR : (N0 : ℝ) + (M : ℝ) ^ 2 = 2 * (K : ℝ) ^ 2 := by exact_mod_cast hN0
  have hKR : (K : ℝ) ≠ 0 := by positivity
  refine ⟨D, hs_congr h1 ?_ ?_ ?_, hs_congr h2 ?_ ?_ ?_⟩
  · push_cast; linear_combination (K : ℝ) ^ 2 * hR
  · push_cast; field_simp
  · push_cast; ring
  · push_cast; ring
  · push_cast
    rw [show (K : ℝ) ^ 2 * N0 / (K : ℝ) ^ 2 = N0 by field_simp]
    linear_combination hR
  · push_cast; ring

/-- witness: `(M,K) = (2,3)`, `N0 = 14`: a `9 * 14 = 126`-tiling by the tile `(6,5,9)` (target `(45, 84, 81)`). -/
theorem thm12_wit : ∃ N0 : ℕ, N0 + 2 ^ 2 = 2 * 3 ^ 2 ∧ ∃ D : CongruentDissection (3 ^ 2 * N0),
    HasSides D.target 45 84 81 ∧ HasSides D.model 6 5 9 := by
  obtain ⟨N0, h, D, h1, h2⟩ := thm12 2 3 (by norm_num) (by norm_num)
  refine ⟨N0, h, D, hs_congr h1 ?_ ?_ ?_, hs_congr h2 ?_ ?_ ?_⟩
  · norm_num
  · have : (N0 : ℝ) = 14 := by
      have : N0 = 14 := by omega
      simp [this]
    rw [this]; norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num

end Erdos634.BeesonMap19d

#print axioms Erdos634.BeesonMap19d.thm12
#print axioms Erdos634.BeesonMap19d.thm12_wit
