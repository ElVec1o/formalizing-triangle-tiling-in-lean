import Mathlib
import Erdos634.Draft.BeesonMap31d
import Erdos634.Draft.BeesonMap30c

/-!
# Beeson map, batch 31e: R-T41 (Beeson-Rosu Theorem 41) UNCONDITIONAL: the `j = 1` hypothesis `hJ1` of `BeesonMap30c.r_t41_of_j1` is discharged

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v2, Lemma 40, Theorems 37 and 41), Beeson (1206.2229v4), Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed proof of Theorem 41: a `j = 1` tiling of the triquadratic triangle, with a quadratic tiling tacked onto `AC` (Lemma 40, `BeesonMap31d.glue_trisector`), is a
`j = 1` tiling of the isosceles-beta triangle, excluded by Theorem 37 (`BeesonMap31c.thm37_j1`).  Here the tile is scaled by `K^2 / c` to the integer tile
`(M K, K^2 - M^2, K^2)` of Theorem 37 (`Realizable.scaleDissection`).

* `no_j1_core`: no `CongruentDissection` of a triquadratic triangle with `K a = M c`, `K^2 b = c (K^2 - M^2)`, `gcd(M,K) = 1`, `0 < M < K`, sides `(K c, K b, M (b + c))`.
* `r_t41_unc`: **R-T41 without hypothesis**: a real triquadratic dissection of `N` tiles has `N = j^2 (2 k^2 - m^2)`, `j >= 2`, `N` not squarefree, hence not prime.
-/

open scoped Classical
set_option linter.unusedVariables false

namespace Erdos634.BeesonMap31e

open Erdos634.Geometry Erdos634.Draft.BeesonMap27c Erdos634.Draft.BeesonMap28b Erdos634.Draft.FDBBaseBetaE1
  Erdos634.BeesonMap31d Erdos634.BeesonMap31c Erdos634.Realizable

variable {N : ℕ}

theorem no_j1_core (D : CongruentDissection N) {a b c : ℝ} {K M : ℕ} (hM : 0 < M) (hMK : M < K) (hco : Nat.Coprime M K)
    (hMod : HasSides D.model a b c) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hKa : (K : ℝ) * a = M * c) (hKb : (K : ℝ) ^ 2 * b = c * ((K : ℝ) ^ 2 - (M : ℝ) ^ 2))
    (hBC : dist (D.target.pts 0) (D.target.pts 1) = K * c)
    (hBE : dist (D.target.pts 2) (D.target.pts 0) = K * b)
    (hCE : dist (D.target.pts 1) (D.target.pts 2) = M * (b + c)) : False := by
  obtain ⟨D', hDM, τ, d1, d2, d3⟩ := glue_trisector D (K := K) (M := M) (by omega) ha hb hc hMod hKa hKb hBC hBE hCE
  have hKr : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨r, hrd⟩ : ∃ r : ℝ, r = (K : ℝ) ^ 2 / c := ⟨_, rfl⟩
  have hrpos : 0 < r := by rw [hrd]; positivity
  have hr0 : r ≠ 0 := hrpos.ne'
  have hD1 : dist ((scaleDissection 0 r hr0 D').target.pts (τ 1)) ((scaleDissection 0 r hr0 D').target.pts (τ 2)) = (K : ℝ) ^ 3 := by
    rw [scaleDissection_target_pts, scaleDissection_target_pts, homothetyEquiv_dist, d1, abs_of_pos hrpos, hrd]
    field_simp
  have hD2 : dist ((scaleDissection 0 r hr0 D').target.pts (τ 2)) ((scaleDissection 0 r hr0 D').target.pts (τ 0)) = (K : ℝ) ^ 3 := by
    rw [scaleDissection_target_pts, scaleDissection_target_pts, homothetyEquiv_dist, d2, abs_of_pos hrpos, hrd]
    field_simp
  have hD3 : dist ((scaleDissection 0 r hr0 D').target.pts (τ 0)) ((scaleDissection 0 r hr0 D').target.pts (τ 1))
      = (M : ℝ) * (3 * (K : ℝ) ^ 2 - (M : ℝ) ^ 2) := by
    rw [scaleDissection_target_pts, scaleDissection_target_pts, homothetyEquiv_dist, d3, abs_of_pos hrpos, hrd]
    field_simp
    linear_combination hKb
  have hMod'' : HasSides (scaleDissection 0 r hr0 D').model ((M : ℝ) * K) ((K : ℝ) ^ 2 - (M : ℝ) ^ 2) ((K : ℝ) ^ 2) := by
    obtain ⟨σ, s1, s2, s3⟩ := hMod
    refine ⟨σ, ?_, ?_, ?_⟩
    · rw [scaleDissection_model_pts, scaleDissection_model_pts, hDM, homothetyEquiv_dist, s1, abs_of_pos hrpos, hrd]
      field_simp
      linear_combination hKa
    · rw [scaleDissection_model_pts, scaleDissection_model_pts, hDM, homothetyEquiv_dist, s2, abs_of_pos hrpos, hrd]
      field_simp
      linear_combination hKb
    · rw [scaleDissection_model_pts, scaleDissection_model_pts, hDM, homothetyEquiv_dist, s3, abs_of_pos hrpos, hrd]
      field_simp
  exact thm37_j1 K M hM hMK hco (scaleDissection 0 r hr0 D') τ hD1 hD2 hD3 hMod''


/-- **R-T41 (Beeson-Rosu Theorem 41), unconditional**: a real `CongruentDissection` of a triquadratic triangle `(2 alpha, beta, alpha + beta)` by the tile `3 alpha + 2 beta = pi`
has `N = j^2 (2 k^2 - m^2)` with `j >= 2`; in particular `N` is not squarefree, hence not prime. -/
theorem r_t41_unc (D : CongruentDissection N) {α β a b c : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hd : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = 2 * α) (hP1 : D.target.angleAt 1 = β) (hP2 : D.target.angleAt 2 = α + β)
    (hns : ¬ Erdos634.BeesonColoring.Triple3 (2 * α) β (α + β) α β (2 * α + β)) :
    ∃ j m k : ℤ, 2 ≤ j ∧ (N : ℤ) = j ^ 2 * (2 * k ^ 2 - m ^ 2) ∧ ¬ Squarefree N := by
  obtain ⟨M, K, hM, hK, hlt, heq, hsin, hKa, hKb, hZ, hY, hX, -, hlam, j, m, k, hcop, hj, hm, hk, hMj, hKj, hNj, -⟩ :=
    triquad_dis D hrel hd hP0 hP1 hP2 hns
  have hj2 : 2 ≤ j := by
    by_contra hlt2
    have hj1 : j = 1 := by omega
    subst hj1
    have hMK2 : M ^ 2 < K ^ 2 := by nlinarith [heq, hlt]
    have hMK : M < K := by
      by_contra hcon
      push_neg at hcon
      nlinarith [Nat.pow_le_pow_left hcon 2]
    have hMm : (M : ℤ) = m := by rw [hMj]; ring
    have hKk : (K : ℤ) = k := by rw [hKj]; ring
    have hcoMK : Nat.Coprime M K := by
      rw [← Nat.isCoprime_iff_coprime]
      rw [hMm, hKk]; exact hcop
    obtain ⟨lam, hl0, hae, hbe, hce, -⟩ := hlam
    have hKr : (0 : ℝ) < K := by exact_mod_cast hK
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hha : 0 < a := by rw [hae]; positivity
    have hhc : 0 < c := by rw [hce]; positivity
    have hhb : 0 < b := by
      have hd2 : (0 : ℝ) < (K : ℝ) ^ 2 - (M : ℝ) ^ 2 := by
        have : (M : ℝ) ^ 2 < (K : ℝ) ^ 2 := by exact_mod_cast hMK2
        linarith
      have h1 : 0 < (K : ℝ) ^ 2 * b := by rw [hKb]; exact mul_pos hhc hd2
      by_contra h
      push_neg at h
      have := mul_nonneg (sq_nonneg (K : ℝ)) (neg_nonneg.mpr h)
      nlinarith
    exact no_j1_core D hM hMK hcoMK (hasSides_of_threeAlpha hd) hha hhb hhc hKa hKb hZ hY hX
  refine ⟨j, m, k, hj2, hNj, ?_⟩
  lift j to ℕ using (by omega)
  intro hsq
  have hdvd : j * j ∣ N := by
    have : ((j * j : ℕ) : ℤ) ∣ (N : ℤ) := ⟨2 * k ^ 2 - m ^ 2, by rw [hNj]; push_cast; ring⟩
    exact_mod_cast this
  have hu := hsq j hdvd
  rw [Nat.isUnit_iff] at hu
  omega

theorem r_t41_prime_unc (D : CongruentDissection N) {α β a b c : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hd : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = 2 * α) (hP1 : D.target.angleAt 1 = β) (hP2 : D.target.angleAt 2 = α + β)
    (hns : ¬ Erdos634.BeesonColoring.Triple3 (2 * α) β (α + β) α β (2 * α + β)) (hN : N.Prime) : False := by
  obtain ⟨-, -, -, -, -, hsq⟩ := r_t41_unc D hrel hd hP0 hP1 hP2 hns
  exact hsq hN.squarefree

end Erdos634.BeesonMap31e

#print axioms Erdos634.BeesonMap31e.no_j1_core
#print axioms Erdos634.BeesonMap31e.r_t41_unc
#print axioms Erdos634.BeesonMap31e.r_t41_prime_unc
