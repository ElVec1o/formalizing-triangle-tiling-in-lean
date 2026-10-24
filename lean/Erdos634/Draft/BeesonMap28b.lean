import Mathlib
import Erdos634.Draft.BeesonMap28a
import Erdos634.Draft.BeesonCol5Dmat

/-!
# Beeson map, batch 28b: side lengths of the triquadratic target from a REAL dissection (printed Lemmas 31, 33, 35, 36, 39 of 1206.2229v4)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229v4, Lemmas 31-36, 39; Theorem 10), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

The earlier rows `l31`, `l33`, `l35`, `l36_main`, `lemma39` took the law of sines, the area equation, the colour identity (Theorem 1) and
`N = 2 K^2 - M^2` as hypotheses on bare reals.  From a real `CongruentDissection` of the target `(2 alpha, beta, alpha + beta)` by a tile with
`3 alpha + 2 beta = pi` (`ThreeAlphaData`), not similar to the tile, all of them are DERIVED: `BeesonMap27c.t10_dis` gives integers `M, K` with
`M (a+b+c) = X - Y + Z`, `M^2 + N = 2 K^2`, `2 sin(alpha/2) = M/K`; `Row14.setupX` gives `a = s c`, `b = (1-s^2) c`, `X = s (2-s^2) Z`,
`Y = (1-s^2) Z`.  Conclusion `triquad_dis`: `Z = K c`, `Y = K b`, `X = M (b + c)` (Lemmas 35, 36, 39), `(X,Y,Z) = K ((2-s^2) a, b, c)` with `mu = K`
(Lemmas 31, 33), `(a,b,c) = lam (M, N/K - K, K)`, `(X,Y,Z) = lam (M N/K, N - K^2, K^2)` with `lam = c/K` (Lemma 33), and the lowest-terms parametrisation
`M = j m`, `K = j k`, `N = j^2 (2k^2 - m^2)`, `K | M^2 <-> k | j` (Lemma 36).  `triquad_dis_applied` applies it to the 28-tiling
of `BeesonMap28a.t10_witness`.
-/

open scoped Classical

namespace Erdos634.Draft.BeesonMap28b

open Erdos634.Geometry Erdos634.BeesonColoring Erdos634.Draft.BeesonMap27c

variable {N : ℕ}

theorem triquad_dis (D : CongruentDissection N) {α β a b c : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hd : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = 2 * α) (hP1 : D.target.angleAt 1 = β) (hP2 : D.target.angleAt 2 = α + β)
    (hns : ¬ Triple3 (2 * α) β (α + β) α β (2 * α + β)) :
    ∃ M K : ℕ, 0 < M ∧ 0 < K ∧ M ^ 2 < N ∧ M ^ 2 + N = 2 * K ^ 2 ∧ 2 * Real.sin (α / 2) = (M : ℝ) / K ∧
      (K : ℝ) * a = M * c ∧ (K : ℝ) ^ 2 * b = c * ((K : ℝ) ^ 2 - (M : ℝ) ^ 2) ∧
      D.target.oppLen 2 = K * c ∧ D.target.oppLen 1 = K * b ∧ D.target.oppLen 0 = M * (b + c) ∧
      (D.target.oppLen 0 = K * ((2 - (2 * Real.sin (α / 2)) ^ 2) * a) ∧ D.target.oppLen 1 = K * b ∧
        D.target.oppLen 2 = K * c) ∧
      (∃ lam : ℝ, 0 < lam ∧ a = lam * M ∧ b = lam * ((N : ℝ) / K - K) ∧ c = lam * K ∧
        D.target.oppLen 0 = lam * (M * N / K) ∧ D.target.oppLen 1 = lam * (N - (K : ℝ) ^ 2) ∧
        D.target.oppLen 2 = lam * (K : ℝ) ^ 2) ∧
      (∃ j m k : ℤ, IsCoprime m k ∧ 0 < j ∧ 0 < m ∧ 0 < k ∧ (M : ℤ) = j * m ∧ (K : ℤ) = j * k ∧
        (N : ℤ) = j ^ 2 * (2 * k ^ 2 - m ^ 2) ∧ ((K : ℤ) ∣ (M : ℤ) ^ 2 ↔ k ∣ j)) := by
  obtain ⟨-, M, K, hM, hMsum, hlt, hK, hKpos, hsM, -, -⟩ := t10_dis D hrel hd hP0 hP1 hP2 hns
  have hns' : ¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β) := by
    rw [hP0, hP1, hP2]; exact hns
  have hα := Erdos634.BeesonH1.lemma1_unconditional D hrel hd hns'
  obtain ⟨s, S, hs0, hs1, hc, has, hbs, hYZ, -, -, hXZ, hsu⟩ := Row14.setupX D hα hrel hd hP0 hP1 hP2
  have hsK : s = (M : ℝ) / K := by rw [hsu]; exact hsM
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hZpos : 0 < D.target.oppLen 2 := D.target.oppLen_pos 2
  set X := D.target.oppLen 0 with hXd
  set Y := D.target.oppLen 1 with hYd
  set Z := D.target.oppLen 2 with hZd
  have hsKM : s * K = M := by rw [hsK]; field_simp
  have hfac : 0 < 2 + s - s ^ 2 := by nlinarith
  have hMc : (M : ℝ) * c = s * Z := by
    have e : ((M : ℝ) * c - s * Z) * (2 + s - s ^ 2) = 0 := by
      rw [has, hbs, hXZ, hYZ] at hMsum
      linear_combination hMsum
    have := (mul_eq_zero.mp e).resolve_right hfac.ne'
    linarith
  have hZ : Z = K * c := by
    have : s * Z = s * (K * c) := by rw [← hMc, ← hsKM]; ring
    exact mul_left_cancel₀ hs0.ne' this
  have hY : Y = K * b := by rw [hYZ, hZ, hbs]; ring
  have hX : X = M * (b + c) := by
    rw [hXZ, hZ, hbs, ← hsKM]; ring
  have hKa : (K : ℝ) * a = M * c := by rw [has, ← hsKM]; ring
  have hNr : (N : ℝ) = 2 * (K : ℝ) ^ 2 - (M : ℝ) ^ 2 := by
    have : ((M ^ 2 + N : ℕ) : ℝ) = ((2 * K ^ 2 : ℕ) : ℝ) := by rw [hK]
    push_cast at this; linarith
  have hKb : (K : ℝ) ^ 2 * b = c * ((K : ℝ) ^ 2 - (M : ℝ) ^ 2) := by
    rw [hbs, ← hsKM]; ring
  refine ⟨M, K, hM, hKpos, hlt, hK, hsM, hKa, hKb, hZ, hY, hX, ?_, ?_, ?_⟩
  · skip
    refine ⟨?_, hY, hZ⟩
    rw [← hsu, hXZ, hZ, has]; ring
  · refine ⟨c / K, by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [has, hsK]; field_simp
    · rw [hbs, hNr, hsK]; field_simp; ring
    · field_simp
    · rw [hX, hbs, hNr, hsK]; field_simp; ring
    · rw [hY, hbs, hNr, hsK]; field_simp; ring
    · rw [hZ]; field_simp
  · obtain ⟨g, m, k, hg, hcop, hMe, hKe⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_right M hKpos)
    have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hMe; omega)
    have hkpos : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hKe; omega)
    have hcopZ : IsCoprime (m : ℤ) (k : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
    have hMk : (M : ℤ) * k = K * m := by
      rw [hMe, hKe]; push_cast; ring
    have hKz : (M : ℤ) ^ 2 + N = 2 * (K : ℤ) ^ 2 := by exact_mod_cast hK
    obtain ⟨j, hj, hMj, hKj, hNj, hdvd⟩ := Erdos634.BeesonCol5Dmat.l36_main hcopZ (by exact_mod_cast hmpos)
      (by exact_mod_cast hkpos) (by exact_mod_cast hKpos) hMk hKz
    exact ⟨j, m, k, hcopZ, hj, by exact_mod_cast hmpos, by exact_mod_cast hkpos, hMj, hKj, hNj, hdvd⟩

/-- **Printed Lemma 32 for a real dissection (`T-L32`).**  With `s = 2 sin(alpha/2)`: `M = K s`, `N = K^2 (2 - s^2)` and `s^2 (M^2 + N) = 2 M^2`
(printed: `M = mu s`, `N = mu^2 (2 - s^2)`, `mu = K`). -/
theorem l32_dis (D : CongruentDissection N) {α β a b c : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hd : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = 2 * α) (hP1 : D.target.angleAt 1 = β) (hP2 : D.target.angleAt 2 = α + β)
    (hns : ¬ Triple3 (2 * α) β (α + β) α β (2 * α + β)) :
    ∃ K : ℕ, 0 < K ∧ (∃ M : ℕ, 0 < M ∧ (M : ℝ) = K * (2 * Real.sin (α / 2))) ∧
      (N : ℝ) = (K : ℝ) ^ 2 * (2 - (2 * Real.sin (α / 2)) ^ 2) ∧
      (2 * Real.sin (α / 2)) ^ 2 * (((K : ℝ) * (2 * Real.sin (α / 2))) ^ 2 + N) = 2 * ((K : ℝ) * (2 * Real.sin (α / 2))) ^ 2 := by
  obtain ⟨M, K, hM, hKpos, -, hK, hsM, -⟩ := triquad_dis D hrel hd hP0 hP1 hP2 hns
  have hKr : (0 : ℝ) < K := by exact_mod_cast hKpos
  have hMK : (M : ℝ) = K * (2 * Real.sin (α / 2)) := by rw [hsM]; field_simp
  have hNr : (N : ℝ) = 2 * (K : ℝ) ^ 2 - (M : ℝ) ^ 2 := by
    have : ((M ^ 2 + N : ℕ) : ℝ) = ((2 * K ^ 2 : ℕ) : ℝ) := by rw [hK]
    push_cast at this; linarith
  have hNs : (N : ℝ) = (K : ℝ) ^ 2 * (2 - (2 * Real.sin (α / 2)) ^ 2) := by
    rw [hNr, hMK]; ring
  refine ⟨K, hKpos, ⟨M, hM, hMK⟩, hNs, ?_⟩
  rw [← hMK, hNs, hMK]; ring

/-- Applied to the 28-tiling (`beeson_thm11 2 28 4`). -/
theorem triquad_dis_applied :
    ∃ (D : CongruentDissection 28) (M K : ℕ), 0 < M ∧ M ^ 2 + 28 = 2 * K ^ 2 ∧
      D.target.oppLen 2 = K * 4 ∧ D.target.oppLen 1 = K * 3 ∧ D.target.oppLen 0 = M * 7 := by
  obtain ⟨D, α, β, a, b, c, hrel, hd, hP0, hP1, hP2, hns, ha, hb, hc⟩ := Erdos634.Draft.BeesonMap28a.t10_witness
  obtain ⟨M, K, hM, -, -, hK, -, -, -, hZ, hY, hX, -⟩ := triquad_dis D hrel hd hP0 hP1 hP2 hns
  subst ha hb hc
  exact ⟨D, M, K, hM, hK, hZ, hY, by rw [hX]; norm_num⟩

end Erdos634.Draft.BeesonMap28b

#print axioms Erdos634.Draft.BeesonMap28b.triquad_dis
#print axioms Erdos634.Draft.BeesonMap28b.triquad_dis_applied
