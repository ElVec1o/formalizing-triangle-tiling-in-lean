import Mathlib
import Erdos634.Draft.BeesonFan10L35
import Erdos634.Draft.BeesonFan9Bridge
import Erdos634.Draft.BeesonOther1206M

/-!
# BRPF C: Beeson-Rosu Lemma 35 with equation (6) DERIVED (Beeson 1206.2229v4 Theorem 19 for the isosceles-beta shape)

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemma 35, eq. (6)), Beeson (1206.2229v4, Thm 19), Zhang, Laczkovich, Bonfioli, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

`BeesonFan10.lemma35_geom` took eq. (6) `N = j^2 (3k^2 - m^2)` as a hypothesis (the paper cites [3, Thm 19]).  Here it is derived: the area equation and the law of
cosines give `X^2 (3k^2 - m^2) = N k^6` (`lemma35_pre`), `X` is a natural combination of the integer tile sides (`side_counts`, or `side_counts_swap` when b < a;
so no a < b hypothesis), and `gcd(k, 3k^2 - m^2) = 1` forces `k^3 | X`.
-/

open MeasureTheory Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.TilePlacement Erdos634.Draft.BeesonFan10
open scoped ENNReal

namespace Erdos634.Draft.BRPFC

theorem lemma35_pre {N : ℕ} (D : CongruentDissection N) {k m : ℝ} (hm : 0 < m) (hmk : m < k)
    (hA : dist (D.model.pts 1) (D.model.pts 2) = k * m)
    (hB : dist (D.model.pts 0) (D.model.pts 2) = k ^ 2 - m ^ 2)
    (hC : dist (D.model.pts 0) (D.model.pts 1) = k ^ 2)
    (hiso : dist (D.target.pts 2) (D.target.pts 0) = dist (D.target.pts 1) (D.target.pts 2))
    (hbase : cornerAngle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) = mA D 1) :
    dist (D.target.pts 1) (D.target.pts 2) * dist (D.target.pts 0) (D.target.pts 1) = N * (k * m) * k ^ 2 ∧
    dist (D.target.pts 0) (D.target.pts 1) * (k ^ 2) ^ 2 =
      dist (D.target.pts 1) (D.target.pts 2) * ((k * m) * ((k ^ 2 - m ^ 2) + 2 * k ^ 2)) := by
  set X := dist (D.target.pts 1) (D.target.pts 2) with hXd
  set Y := dist (D.target.pts 0) (D.target.pts 1) with hYd
  have hne : ∀ x y : Fin 3, x ≠ y → D.target.pts x ≠ D.target.pts y := fun x y h hh =>
    h (D.target.indep.injective hh)
  have hX : 0 < X := dist_pos.mpr (hne 1 2 (by decide))
  have hYpos : 0 < Y := dist_pos.mpr (hne 0 1 (by decide))
  -- hY : Y = 2 X cos beta  (law of cosines at the base corner pts 1)
  have h1 := cos_corner' (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) (hne 2 1 (by decide)) (hne 0 1 (by decide))
  rw [hbase, dist_comm (D.target.pts 2) (D.target.pts 1), hiso] at h1
  have hY : Y = 2 * X * Real.cos (mA D 1) := by
    have : Y * (Y - 2 * X * Real.cos (mA D 1)) = 0 := by
      have e : dist (D.target.pts 0) (D.target.pts 1) = Y := rfl
      rw [e, ← hXd] at h1
      nlinarith [h1]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hYpos.ne'
    · linarith
  -- hcos : law of cosines in the tile
  have hmp : D.model.pts 2 ≠ D.model.pts 1 := fun h => by
    have := D.model.indep.injective h; exact absurd this (by decide)
  have hmr : D.model.pts 0 ≠ D.model.pts 1 := fun h => by
    have := D.model.indep.injective h; exact absurd this (by decide)
  have h2 := cos_corner' (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) hmp hmr
  rw [dist_comm (D.model.pts 2) (D.model.pts 1), hA, hC, dist_comm (D.model.pts 2) (D.model.pts 0), hB] at h2
  have hkpos : 0 < k := by linarith
  have hcos : Real.cos (mA D 1) =
      ((k * m) ^ 2 + (k ^ 2) ^ 2 - (k ^ 2 - m ^ 2) ^ 2) / (2 * (k * m) * k ^ 2) := by
    have hd : 2 * (k * m) * k ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hd]
    have e : mA D 1 = cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) := rfl
    rw [e]
    nlinarith [h2]
  -- harea : X * Y = N * (k m) * k^2
  have hsin : 0 < Real.sin (mA D 1) := by
    have b0 : 0 < mA D 1 := Erdos634.MarchFlank.cornerAngle_pos D.model 1
    have a0 : 0 < mA D 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
    have c0 : 0 < mA D 2 := Erdos634.MarchFlank.cornerAngle_pos D.model 2
    have hs := mA_sum D
    exact Real.sin_pos_of_pos_of_lt_pi b0 (by linarith)
  have hvol := Erdos634.CongruentArea.congruentDissection_volume_target D
  rw [Erdos634.Draft.LaczFormal.Thm21.volume_tri_eq D.target, Erdos634.Draft.LaczFormal.Thm21.volume_tri_eq D.model,
    Erdos634.Laczkovich.L1990D.abs_detTri_angle1 D.target, Erdos634.Laczkovich.L1990D.abs_detTri_angle1 D.model] at hvol
  have eT2 : sideOpp D.target 0 = X := rfl
  have eT1 : sideOpp D.target 2 = Y := rfl
  have eTa : angleAt D.target 1 = mA D 1 := hbase
  have eM0 : sideOpp D.model 0 = k * m := hA
  have eM2 : sideOpp D.model 2 = k ^ 2 := hC
  have eMa : angleAt D.model 1 = mA D 1 := rfl
  rw [eT2, eT1, eTa, eM0, eM2, eMa] at hvol
  have hpos1 : 0 ≤ X * Y * Real.sin (mA D 1) / 2 := by positivity
  have hpos2 : 0 ≤ (k * m) * k ^ 2 * Real.sin (mA D 1) / 2 := by positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_eq_ofReal_iff hpos1 (mul_nonneg (Nat.cast_nonneg _) hpos2)] at hvol
  have harea : X * Y = N * (k * m) * k ^ 2 := by
    have : Real.sin (mA D 1) * (X * Y - N * (k * m) * k ^ 2) = 0 := by linarith [hvol]
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hsin.ne'
    · linarith
  refine ⟨harea, ?_⟩
  rw [hY, hcos]
  field_simp
  ring

theorem arith_eq6 {k m : ℤ} (hk : 0 < k) (hcop : IsCoprime k m) {X N : ℤ}
    (h : X ^ 2 * (3 * k ^ 2 - m ^ 2) = N * k ^ 6) :
    ∃ j : ℤ, X = j * k ^ 3 ∧ N = j ^ 2 * (3 * k ^ 2 - m ^ 2) := by
  obtain ⟨u, v, huv⟩ := hcop.pow_right (n := 2)
  have hD : IsCoprime k (3 * k ^ 2 - m ^ 2) :=
    ⟨u + 3 * v * k, -v, by linear_combination huv⟩
  have h6 : IsCoprime (k ^ 6) (3 * k ^ 2 - m ^ 2) := hD.pow_left
  have hd : k ^ 6 ∣ X ^ 2 * (3 * k ^ 2 - m ^ 2) := ⟨N, by rw [h]; ring⟩
  have hd2 : (k ^ 3) ^ 2 ∣ X ^ 2 := by
    have : k ^ 6 ∣ X ^ 2 := h6.dvd_of_dvd_mul_right hd
    simpa [← pow_mul] using this
  have hd3 : k ^ 3 ∣ X := (Int.pow_dvd_pow_iff (by norm_num)).mp hd2
  obtain ⟨j, hj⟩ := hd3
  refine ⟨j, by rw [hj]; ring, ?_⟩
  have hk6 : (k ^ 6 : ℤ) ≠ 0 := by positivity
  apply mul_right_cancel₀ hk6
  rw [hj] at h
  linear_combination -h

/-- **R-L35 with equation (6) derived.**  Printed Lemma 35 (iso-beta triangle, tile `(km, k^2-m^2, k^2)`, scale 1): there is a natural `j >= 1` with
`N = j^2 (3k^2 - m^2)` (eq. (6)), `X = j k^3`, `Y = j m (3k^2 - m^2)`, `Y < 2X`.  No hypothesis `a < b`. -/
theorem lemma35_unc {N : ℕ} (hN : 0 < N) (D : CongruentDissection N) {k m : ℕ} (hm : 0 < m) (hmk : m < k)
    (hcop : Nat.Coprime m k)
    (hA : dist (D.model.pts 1) (D.model.pts 2) = (k : ℝ) * m)
    (hB : dist (D.model.pts 0) (D.model.pts 2) = (k : ℝ) ^ 2 - (m : ℝ) ^ 2)
    (hC : dist (D.model.pts 0) (D.model.pts 1) = (k : ℝ) ^ 2)
    (hiso : dist (D.target.pts 2) (D.target.pts 0) = dist (D.target.pts 1) (D.target.pts 2))
    (hbase : cornerAngle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) = mA D 1) :
    ∃ j : ℕ, 0 < j ∧ (N : ℤ) = (j : ℤ) ^ 2 * (3 * (k : ℤ) ^ 2 - (m : ℤ) ^ 2) ∧
      dist (D.target.pts 1) (D.target.pts 2) = (j : ℝ) * (k : ℝ) ^ 3 ∧
      dist (D.target.pts 0) (D.target.pts 1) = (j : ℝ) * m * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) ∧
      dist (D.target.pts 0) (D.target.pts 1) < 2 * dist (D.target.pts 1) (D.target.pts 2) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmkR : (m : ℝ) < k := by exact_mod_cast hmk
  have hkR : (0 : ℝ) < k := by linarith
  obtain ⟨harea, hYX⟩ := lemma35_pre D hmR hmkR hA hB hC hiso hbase
  set X := dist (D.target.pts 1) (D.target.pts 2) with hXd
  set Y := dist (D.target.pts 0) (D.target.pts 1) with hYd
  -- X is a natural combination of the sides
  have hXnat : ∃ n : ℕ, X = (n : ℝ) := by
    rcases lt_or_gt_of_ne (show (k : ℝ) * m ≠ (k : ℝ) ^ 2 - (m : ℝ) ^ 2 from by
        intro h
        have h1 : (k : ℝ) ∣ 0 := by exact ⟨0, by simp⟩
        have : (k : ℤ) ∣ (m : ℤ) ^ 2 := ⟨k - m, by
          have h' : (k : ℝ) * m = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := h
          have : ((k : ℤ) * m : ℤ) = (k : ℤ) ^ 2 - (m : ℤ) ^ 2 := by exact_mod_cast h'
          linear_combination this⟩
        have hc : IsCoprime (k : ℤ) ((m : ℤ) ^ 2) :=
          (Nat.isCoprime_iff_coprime.mpr hcop.symm).pow_right
        have hu := hc.isUnit_of_dvd' (dvd_refl _) this
        rcases Int.isUnit_iff.mp hu with h1 | h1 <;> omega) with hlt | hgt
    · obtain ⟨n, E, p, q, r, -, -, -, hsum, -⟩ := Erdos634.Draft.BeesonFan9.side_counts hN D 1
        (by rw [hA, hB]; exact hlt) (by rw [hB, hC]; nlinarith)
      refine ⟨p * (k * m) + q * (k ^ 2 - m ^ 2) + r * k ^ 2, ?_⟩
      have e1 : (1 : Fin 3) + 1 = 2 := by decide
      rw [e1, hA, hB, hC] at hsum
      have hle : m ^ 2 ≤ k ^ 2 := by nlinarith
      push_cast [Nat.cast_sub hle]
      exact hsum
    · obtain ⟨p, d, r, hsum, -⟩ := Erdos634.Draft.BeesonOther1206M.side_counts_swap hN D 1
        (by rw [hB, hA]; exact hgt)
        (by rw [hA, hC]; nlinarith)
      refine ⟨p * (k * m) + d * (k ^ 2 - m ^ 2) + r * k ^ 2, ?_⟩
      have e1 : (1 : Fin 3) + 1 = 2 := by decide
      rw [e1, hA, hB, hC] at hsum
      have hle : m ^ 2 ≤ k ^ 2 := by nlinarith
      push_cast [Nat.cast_sub hle]
      exact hsum
  obtain ⟨n, hn⟩ := hXnat
  have hXpos : 0 < X := dist_pos.mpr (fun h => by
    have := D.target.indep.injective h; exact absurd this (by decide))
  -- X^2 (3k^2 - m^2) = N k^6
  have h1 : Y * (k ^ 2) ^ 2 = X * ((k * m) * ((k ^ 2 - m ^ 2) + 2 * k ^ 2)) := hYX
  have h2 : X * Y = N * (k * m) * k ^ 2 := harea
  have key : (n : ℝ) ^ 2 * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) = (N : ℝ) * (k : ℝ) ^ 6 := by
    have hkm : (k : ℝ) * m ≠ 0 := by positivity
    have : (X ^ 2 * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) - N * (k : ℝ) ^ 6) * ((k : ℝ) * m) = 0 := by
      linear_combination (k : ℝ) ^ 4 * h2 - X * h1
    rcases mul_eq_zero.mp this with h | h
    · rw [hn] at h; linarith
    · exact absurd h hkm
  have keyZ : (n : ℤ) ^ 2 * (3 * (k : ℤ) ^ 2 - (m : ℤ) ^ 2) = (N : ℤ) * (k : ℤ) ^ 6 := by exact_mod_cast key
  obtain ⟨j, hj, hNj⟩ := arith_eq6 (by exact_mod_cast (by linarith : 0 < k)) (Nat.isCoprime_iff_coprime.mpr hcop.symm) keyZ
  have hk3 : (0 : ℤ) < (k : ℤ) ^ 3 := by
    have : (0 : ℤ) < k := by exact_mod_cast (by linarith : 0 < k)
    positivity
  have hn0 : (0 : ℤ) < n := by
    have : (0 : ℝ) < n := by rw [← hn]; exact hXpos
    exact_mod_cast this
  have hj0 : 0 < j := by
    by_contra h
    push_neg at h
    have := mul_nonneg (neg_nonneg.mpr h) hk3.le
    nlinarith
  lift j to ℕ using hj0.le
  refine ⟨j, by exact_mod_cast hj0, hNj, ?_, ?_, ?_⟩
  · rw [hn]; exact_mod_cast hj
  · have hXj : X = (j : ℝ) * (k : ℝ) ^ 3 := by rw [hn]; exact_mod_cast hj
    have hk4 : (k : ℝ) ^ 4 ≠ 0 := by positivity
    apply mul_right_cancel₀ hk4
    rw [hXj] at h1
    linear_combination h1
  · have hXj : X = (j : ℝ) * (k : ℝ) ^ 3 := by rw [hn]; exact_mod_cast hj
    have hYj : Y = (j : ℝ) * m * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
      have hk4 : (k : ℝ) ^ 4 ≠ 0 := by positivity
      apply mul_right_cancel₀ hk4
      rw [hXj] at h1
      linear_combination h1
    rw [hYj, hXj]
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
    have hpos : 0 < ((k : ℝ) - m) ^ 2 * (2 * k + m) := by
      have : 0 < (k : ℝ) - m := by linarith
      positivity
    have : (m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) < 2 * (k : ℝ) ^ 3 := by nlinarith [hpos]
    nlinarith [mul_lt_mul_of_pos_left this hjR]

end Erdos634.Draft.BRPFC

#print axioms Erdos634.Draft.BRPFC.lemma35_unc
