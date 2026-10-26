import Erdos634.Draft.LaczFormalL22Par
import Erdos634.Draft.L95CGenKit

/-!
# L95C Bridge: piece-level bridge from real-coordinate pieces to `RatSimTile` / `RatSimDiss` (Stage C2-C5 bridge, first lemma, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.1), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
`ratSimTile_of_sq`: a triangle whose three squared sides are `k^2` times those of a rational tile `R` (vertex matching `σ`, `k` rational) is a `RatSimTile R.Δ`
(`LaczL22.congr_of_sq3` for the congruence, the sides of `R` being rational for `IsRationalTri`).  `dist_pt_sq` computes the squared side of a coordinate triangle `tri x y z`.
Plan for the full bridge (not done here): scale each real-angle figure by `1/(lambda c)` (all sines are proportional to `c = cos(alpha/2)`; by the table
side^2/c^2 = perfect rational squares, computed for Fig. 4), take `k` = side / side of `R`, obtain `RatSimTile` for the tile pieces, `lemma22_i` / `lemma22_ii_vert` for parallelograms / trapezoids.
-/

namespace Erdos634.L95C

open Erdos634.Geometry Erdos634.LaczL22 Erdos634.LaczL21 Erdos634.CertCoord Erdos634.L95C.Gen

theorem ratSimTile_of_sq (R : RTri) (T : Tri) (σ : Equiv.Perm (Fin 3)) (k : ℚ) (hk : 0 < k)
    (h01 : dist (T.pts 0) (T.pts 1) ^ 2 = (k : ℝ) ^ 2 * dist (R.Δ.pts (σ 0)) (R.Δ.pts (σ 1)) ^ 2)
    (h12 : dist (T.pts 1) (T.pts 2) ^ 2 = (k : ℝ) ^ 2 * dist (R.Δ.pts (σ 1)) (R.Δ.pts (σ 2)) ^ 2)
    (h20 : dist (T.pts 2) (T.pts 0) ^ 2 = (k : ℝ) ^ 2 * dist (R.Δ.pts (σ 2)) (R.Δ.pts (σ 0)) ^ 2) :
    RatSimTile R.Δ T := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨?_, (k : ℝ), hk', congr_of_sq3 T R.Δ σ k hk' h01 h12 h20⟩
  have hR : IsRationalTri R.Δ := R.rational
  have e : ∀ i j : Fin 3, dist (T.pts i) (T.pts j) ^ 2 = (k : ℝ) ^ 2 * dist (R.Δ.pts (σ i)) (R.Δ.pts (σ j)) ^ 2 → ∃ s : ℚ, dist (T.pts i) (T.pts j) = s := by
    intro i j h
    obtain ⟨s, hs⟩ := hR (σ i) (σ j)
    refine ⟨k * s, ?_⟩
    have h2 : dist (T.pts i) (T.pts j) ^ 2 = ((k * s : ℚ) : ℝ) ^ 2 := by
      rw [h, hs]; push_cast; ring
    have := (sq_eq_sq₀ dist_nonneg ?_).mp h2
    · exact this
    · have : (0 : ℝ) ≤ dist (R.Δ.pts (σ i)) (R.Δ.pts (σ j)) := dist_nonneg
      rw [hs] at this
      push_cast
      exact mul_nonneg hk'.le this
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨0, by simp⟩
  · exact e 0 1 h01
  · rw [dist_comm]; exact e 2 0 h20
  · rw [dist_comm]; exact e 0 1 h01
  · exact ⟨0, by simp⟩
  · exact e 1 2 h12
  · exact e 2 0 h20
  · rw [dist_comm]; exact e 1 2 h12
  · exact ⟨0, by simp⟩

theorem dist_pt_sq (p q : P2) : dist (pt p) (pt q) ^ 2 = dsq p q := by
  simp only [pt, dsq]
  rw [dist_sq_mkPt]

end Erdos634.L95C
#print axioms Erdos634.L95C.ratSimTile_of_sq
