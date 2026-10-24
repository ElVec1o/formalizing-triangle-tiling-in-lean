import Erdos634.Draft.BeesonColL35L36
import Erdos634.Draft.LaczFormal1990D
import Erdos634.Draft.BeesonMap22a

/-!
# FAN10: Beeson-Rosu (2607.23453 v3) Lemma 35 (isosceles-beta side lengths) on a real `CongruentDissection`

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (Lemma 35), Beeson (1206.2229 v4, Theorem 19 for equation (6)), Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed Lemma 35: `ABC` isosceles with angles `(beta, beta, 3 alpha)`, equal sides `X`, base `Y`, `N`-tiled by `(a, b, c)` = `(km, k^2-m^2, k^2)`;
then `X = j k^3`, `Y = j m (3k^2 - m^2)`, `Y/X = a (b+2c)/c^2`, `Y < 2X`.  The printed proof uses the perpendicular from `B` (here: the law of cosines
at the base corner `pts 1`, using only `|pts 2 - pts 1| = |pts 2 - pts 0|` (apex `pts 2`) and base angle `beta`), the law of cosines in the tile, the area equation
(`congruentDissection_volume_target` plus the sine area formula), and equation (6) `N = j^2 (3k^2 - m^2)`.
Here `hY`, `hcos`, `harea` are DERIVED from the dissection (algebra: `BeesonColL35L36.lemma35`).  The only remaining named hypotheses are equation (6)
(`h6`, cited by the paper to Beeson Theorem 19, NOT proved here) and the shape data (isosceles, base corner angle `= beta` of the tile; the apex
`3 alpha` follows from the angle sum).  The proof does not use edge counts (`side_counts` is not needed for Lemma 35 as printed).
-/

open MeasureTheory Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.TilePlacement
open scoped ENNReal

namespace Erdos634.Draft.BeesonFan10

theorem cos_corner' (p q r : Plane) (hpq : p ≠ q) (hrq : r ≠ q) :
    Real.cos (cornerAngle p q r) * (2 * dist p q * dist r q) = dist p q ^ 2 + dist r q ^ 2 - dist p r ^ 2 := by
  have := EuclideanGeometry.law_cos (V := Plane) p q r
  unfold cornerAngle
  nlinarith [this]

theorem lemma35_geom {N : ℕ} (D : CongruentDissection N) {k m j : ℝ} (hm : 0 < m) (hmk : m < k) (hj : 0 < j)
    (hA : dist (D.model.pts 1) (D.model.pts 2) = k * m)
    (hB : dist (D.model.pts 0) (D.model.pts 2) = k ^ 2 - m ^ 2)
    (hC : dist (D.model.pts 0) (D.model.pts 1) = k ^ 2)
    (hiso : dist (D.target.pts 2) (D.target.pts 0) = dist (D.target.pts 1) (D.target.pts 2))
    (hbase : cornerAngle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) = mA D 1)
    (h6 : (N : ℝ) = j ^ 2 * (3 * k ^ 2 - m ^ 2)) :
    dist (D.target.pts 1) (D.target.pts 2) = j * k * k ^ 2 ∧
    dist (D.target.pts 0) (D.target.pts 1) = j * m * ((k ^ 2 - m ^ 2) + 2 * k ^ 2) ∧
    dist (D.target.pts 0) (D.target.pts 1) / dist (D.target.pts 1) (D.target.pts 2) =
      (k * m) * ((k ^ 2 - m ^ 2) + 2 * k ^ 2) / (k ^ 2) ^ 2 ∧
    dist (D.target.pts 0) (D.target.pts 1) < 2 * dist (D.target.pts 1) (D.target.pts 2) := by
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
  exact Erdos634.BeesonColL35L36.lemma35 hm hmk hj hX hY hcos harea h6

#print axioms lemma35_geom

end Erdos634.Draft.BeesonFan10
