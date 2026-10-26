import Erdos634.Draft.LaczFormal9f

/-!
# L95C Wit33: witnesses for Laczkovich DM 140 (1995), Theorems 3.1 and 3.3 (Stage A, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 3.1, Lemma 3.2, Thm 3.3; the trapezoid is credited
there to Mihaletzky), Beeson (request of 2026-10-26), Beeson-Zhang, Zhang, Roșu, Paliy, Herdt.  Formalization debt, not /goal progress.

* `l95c_thm33_m14_chain`: the printed example `(x, y) = (-1, 4)`.  `dm140_thm33` applied at `(-1, 4)`; it returns an equilateral
  `CongruentDissection N` with `N = 56 k^2` (`|x y (x+2y)(y+2x)| = 56`) whose model has side lengths proportional to `(7, 8, 13)` (the tile
  of Lemma 3.2), and, since `7` divides `56` exactly once, `7` has an ODD exponent in `N`.  The theorem does not fix `k` (the printed text, p. 86, gives for this tile the output of Thm 3.1: side `11760`, `2 469 600` triangles, and no `k`; our construction chain gives only existence of `k`).
* `l95c_thm31_pi3_witness`: a hypothesis witness for `thm33_if_rtri_pi3`: the rational tile `(3, 7, 8)` has `vang R.Δ 1 = pi/3`
  (`cos = (9 + 64 - 49)/48 = 1/2`), and the theorem then produces an equilateral dissection (`Thm33If`).
-/

open scoped Classical
open EuclideanGeometry Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement Erdos634.Draft.TheoremPConditional
  Erdos634.Draft.LaczFormal Erdos634.LaczL35 Erdos634.LaczL22 Erdos634.CertCoord Erdos634.LaczThm33If

namespace Erdos634.L95C

theorem l95c_thm33_m14_chain : ∃ (k N : ℕ), 0 < k ∧ N = 56 * k ^ 2 ∧
    ∃ D : CongruentDissection N, Equilateral D ∧ ∃ s : ℝ, 0 < s ∧ ∃ σ : Equiv.Perm (Fin 3),
      D.model.oppLen (σ 0) = s * 7 ∧ D.model.oppLen (σ 1) = s * 8 ∧ D.model.oppLen (σ 2) = s * 13 ∧
      Odd (padicValNat 7 N) := by
  obtain ⟨k, N, hk, hN, D, hE, s, hs, σ, h0, h1, h2⟩ :=
    Erdos634.Laczkovich9.dm140_thm33 (-1) 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e7 : (((-1 : ℤ) * (-1 + 2 * 4)).natAbs : ℝ) = 7 := by
    have : ((-1 : ℤ) * (-1 + 2 * 4)).natAbs = 7 := by decide
    rw [this]; norm_num
  have e8 : (((4 : ℤ) * (4 + 2 * (-1))).natAbs : ℝ) = 8 := by
    have : ((4 : ℤ) * (4 + 2 * (-1))).natAbs = 8 := by decide
    rw [this]; norm_num
  have e13 : ((((-1 : ℤ) ^ 2 + (-1) * 4 + 4 ^ 2)).natAbs : ℝ) = 13 := by
    have : (((-1 : ℤ) ^ 2 + (-1) * 4 + 4 ^ 2)).natAbs = 13 := by decide
    rw [this]; norm_num
  have hN56 : N = 56 * k ^ 2 := by
    have : (((-1 : ℤ) * 4 * (-1 + 2 * 4) * (4 + 2 * (-1))).natAbs) = 56 := by decide
    rw [hN, this]
  refine ⟨k, N, hk, hN56, D, hE, s, hs, σ, ?_, ?_, ?_, ?_⟩
  · rw [h0, e7]
  · rw [h1, e8]
  · rw [h2, e13]
  · haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    have hk0 : k ≠ 0 := hk.ne'
    have h56 : (56 : ℕ) = 7 * 8 := by norm_num
    rw [hN56, h56, padicValNat.mul (by norm_num) (pow_ne_zero 2 hk0),
      padicValNat.mul (by norm_num) (by norm_num), padicValNat.pow 2 hk0, padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 7 ∣ 8)]
    exact ⟨padicValNat 7 k, by omega⟩

theorem l95c_thm31_pi3_witness : ∃ R : RTri, R.a = 3 ∧ R.b = 7 ∧ R.c = 8 ∧ vang R.Δ 1 = Real.pi / 3 ∧
    ∃ (N : ℕ) (D : CongruentDissection N), Equilateral D ∧
      TileAngles D (vang R.Δ 0) (vang R.Δ 1) (vang R.Δ 2) := by
  obtain ⟨R, ra, rb, rc⟩ := exists_RTri_rat 3 7 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hk : Real.cos (vang R.Δ 1) = 1 / 2 := by
    rw [RTri.cos_vang1 R, ra, rb, rc]; norm_num
  have hpi := Real.pi_pos
  have hz : vang R.Δ 1 = Real.pi / 3 :=
    angle_eq_of_cos (angle_nonneg _ _ _) (angle_le_pi _ _ _) (by positivity) (by linarith)
      (by rw [hk, Real.cos_pi_div_three])
  exact ⟨R, ra, rb, rc, hz, thm33_if_rtri_pi3 R hz⟩

end Erdos634.L95C

#print axioms Erdos634.L95C.l95c_thm33_m14_chain
#print axioms Erdos634.L95C.l95c_thm31_pi3_witness
