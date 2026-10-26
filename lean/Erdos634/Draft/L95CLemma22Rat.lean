import Erdos634.Draft.L95CRatIso
import Erdos634.Draft.LaczFormalL24Main

/-!
# L95C Lemma22Rat: the bridge for Laczkovich Lemma 2.2 (i)-(iii) (2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
For a rational tile `R` (angles `alpha, beta` at its vertices 0, 1) and RATIONAL `p, q`:
* (ii) `lemma22ii_rat`: the real-angle trapezoid of `lemma22ii_strips_all_angles` (`AB = p`, `BC = q`, `DC > 0`, scaled by `sin alpha sin beta`) is a `RatSimDiss R.Δ`, for every pair of angles of every rational tile
  (the strip case `CE > DC` included): the real-angle development, re-run with the scale-tracking glue predicate `RatSimDiss R.Δ` (`L95CRatStrips`, `L95CRatBase*`, `L95CRatMain`).
* (iii) `lemma22iii_rat`: the same for the isosceles trapezoid of `lemma22iii_strips_all_angles` (`L95CRatIso`).
* (i) `lemma22i_rat_para`: the parallelogram part of the base case is the rational Lemma 2.2(i) (`RatPar.para`, via `LaczL37`/`LaczL22.lemma22_i`); the rational Lemma 2.2(i) itself is `LaczL22.lemma22_i`
  (it has no real-angle strip case: a parallelogram is cut by one tile pair).
Witnesses: the tile `(2, 3, 4)` with `p = 100`, `q = 1` (ii) and `p0 = 2`, `q0 = 1` (iii).
-/

namespace Erdos634.L95C.Strips

open Erdos634.Geometry Erdos634.LaczL22 Erdos634.LaczL21 Erdos634.CertCoord Erdos634.L95C.L22 Erdos634.L95C.Gen Erdos634.L95C Erdos634.LaczL35 Real

theorem vang_pos (R : RTri) (j : Fin 3) : 0 < vang R.Δ j := Erdos634.MarchFlank.cornerAngle_pos R.Δ j

theorem vang_sum_lt (R : RTri) : vang R.Δ 0 + vang R.Δ 1 < π := by
  have h := vang_sum R.Δ
  have := vang_pos R 2
  linarith

theorem lemma22ii_rat (R : RTri) (p q : ℚ) (hp : 0 < p) (hq : 0 < q)
    (hDC : (q : ℝ) * sin (vang R.Δ 0 + 2 * vang R.Δ 1) < p * sin (vang R.Δ 1)) :
    RatSimDiss R.Δ (QuadSet (0, 0) (p * sin (vang R.Δ 0) * sin (vang R.Δ 1), 0)
        (p * sin (vang R.Δ 0) * sin (vang R.Δ 1) - q * (sin (vang R.Δ 0) * sin (vang R.Δ 1) * cos (vang R.Δ 0 + vang R.Δ 1)),
          q * (sin (vang R.Δ 0) * sin (vang R.Δ 1) * sin (vang R.Δ 0 + vang R.Δ 1)))
        (sin (vang R.Δ 0) * q * sin (vang R.Δ 0 + vang R.Δ 1) * cos (vang R.Δ 1),
          q * (sin (vang R.Δ 0) * sin (vang R.Δ 1) * sin (vang R.Δ 0 + vang R.Δ 1)))) :=
  lemma22ii_rat_aux R _ _ p q rfl rfl (vang_pos R 0) (vang_pos R 1) (vang_sum_lt R) (by exact_mod_cast hp) (by exact_mod_cast hq)
    ⟨p, rfl⟩ ⟨q, rfl⟩ hDC

theorem lemma22iii_rat (R : RTri) (p0 q0 : ℚ) (hp0 : 0 < p0) (hq0 : 0 < q0)
    (hDC : 2 * (q0 : ℝ) * cos (vang R.Δ 1) < p0) :
    RatSimDiss R.Δ (QuadSet (0, 0) (p0 * sin (vang R.Δ 0) * sin (vang R.Δ 1), 0)
        (p0 * sin (vang R.Δ 0) * sin (vang R.Δ 1) - q0 * sin (vang R.Δ 0) * sin (vang R.Δ 1) * cos (vang R.Δ 1),
          q0 * sin (vang R.Δ 0) * sin (vang R.Δ 1) * sin (vang R.Δ 1))
        (q0 * sin (vang R.Δ 0) * sin (vang R.Δ 1) * cos (vang R.Δ 1), q0 * sin (vang R.Δ 0) * sin (vang R.Δ 1) * sin (vang R.Δ 1))) :=
  lemma22iii_rat_aux R _ _ p0 q0 rfl rfl (vang_pos R 0) (vang_pos R 1) (vang_sum_lt R) (by exact_mod_cast hp0) (by exact_mod_cast hq0)
    ⟨p0, rfl⟩ ⟨q0, rfl⟩ hDC

/-- (i): the parallelogram of the base case with rational data is a `RatSimDiss` (`RatPar.para`). -/
theorem lemma22i_rat_para {R : RTri} {P : Par} (h : RatPar R P) :
    RatSimDiss R.Δ (convexHull ℝ {pt (L22_A P), pt (L22_F P), pt (L22_E P), pt (L22_D P)}) := h.para

/-! ### Witnesses -/

theorem wit_cosB : Real.cos (vang Erdos634.LaczL24.R234.Δ 1) = 11 / 16 := by
  have := RTri.cos_vang1 Erdos634.LaczL24.R234
  rw [this]; simp [Erdos634.LaczL24.R234]; norm_num

theorem wit_sinB : (1 : ℝ) / 2 < sin (vang Erdos634.LaczL24.R234.Δ 1) := by
  have h := Real.sin_sq_add_cos_sq (vang Erdos634.LaczL24.R234.Δ 1)
  rw [wit_cosB] at h
  have hs : 0 ≤ sin (vang Erdos634.LaczL24.R234.Δ 1) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by unfold vang; exact EuclideanGeometry.angle_nonneg _ _ _)
      (by unfold vang; exact EuclideanGeometry.angle_le_pi _ _ _)
  nlinarith

theorem wit_lemma22ii : RatSimDiss Erdos634.LaczL24.R234.Δ (QuadSet (0, 0)
    (((100 : ℚ) : ℝ) * sin (vang Erdos634.LaczL24.R234.Δ 0) * sin (vang Erdos634.LaczL24.R234.Δ 1), 0)
    (((100 : ℚ) : ℝ) * sin (vang Erdos634.LaczL24.R234.Δ 0) * sin (vang Erdos634.LaczL24.R234.Δ 1) -
        ((1 : ℚ) : ℝ) * (sin (vang Erdos634.LaczL24.R234.Δ 0) * sin (vang Erdos634.LaczL24.R234.Δ 1) *
          cos (vang Erdos634.LaczL24.R234.Δ 0 + vang Erdos634.LaczL24.R234.Δ 1)),
      ((1 : ℚ) : ℝ) * (sin (vang Erdos634.LaczL24.R234.Δ 0) * sin (vang Erdos634.LaczL24.R234.Δ 1) *
        sin (vang Erdos634.LaczL24.R234.Δ 0 + vang Erdos634.LaczL24.R234.Δ 1)))
    (sin (vang Erdos634.LaczL24.R234.Δ 0) * ((1 : ℚ) : ℝ) * sin (vang Erdos634.LaczL24.R234.Δ 0 + vang Erdos634.LaczL24.R234.Δ 1) *
        cos (vang Erdos634.LaczL24.R234.Δ 1),
      ((1 : ℚ) : ℝ) * (sin (vang Erdos634.LaczL24.R234.Δ 0) * sin (vang Erdos634.LaczL24.R234.Δ 1) *
        sin (vang Erdos634.LaczL24.R234.Δ 0 + vang Erdos634.LaczL24.R234.Δ 1)))) := by
  refine lemma22ii_rat Erdos634.LaczL24.R234 100 1 (by norm_num) (by norm_num) ?_
  have h1 := Real.sin_le_one (vang Erdos634.LaczL24.R234.Δ 0 + 2 * vang Erdos634.LaczL24.R234.Δ 1)
  have h2 := wit_sinB
  push_cast
  nlinarith

theorem wit_lemma22iii : RatSimDiss Erdos634.LaczL24.R234.Δ (QuadSet (0, 0)
    (((2 : ℚ) : ℝ) * sin (vang Erdos634.LaczL24.R234.Δ 0) * sin (vang Erdos634.LaczL24.R234.Δ 1), 0)
    (((2 : ℚ) : ℝ) * sin (vang Erdos634.LaczL24.R234.Δ 0) * sin (vang Erdos634.LaczL24.R234.Δ 1) -
        ((1 : ℚ) : ℝ) * sin (vang Erdos634.LaczL24.R234.Δ 0) * sin (vang Erdos634.LaczL24.R234.Δ 1) * cos (vang Erdos634.LaczL24.R234.Δ 1),
      ((1 : ℚ) : ℝ) * sin (vang Erdos634.LaczL24.R234.Δ 0) * sin (vang Erdos634.LaczL24.R234.Δ 1) * sin (vang Erdos634.LaczL24.R234.Δ 1))
    (((1 : ℚ) : ℝ) * sin (vang Erdos634.LaczL24.R234.Δ 0) * sin (vang Erdos634.LaczL24.R234.Δ 1) * cos (vang Erdos634.LaczL24.R234.Δ 1),
      ((1 : ℚ) : ℝ) * sin (vang Erdos634.LaczL24.R234.Δ 0) * sin (vang Erdos634.LaczL24.R234.Δ 1) * sin (vang Erdos634.LaczL24.R234.Δ 1))) := by
  refine lemma22iii_rat Erdos634.LaczL24.R234 2 1 (by norm_num) (by norm_num) ?_
  rw [wit_cosB]; push_cast; norm_num

end Erdos634.L95C.Strips
#print axioms Erdos634.L95C.Strips.lemma22ii_rat
#print axioms Erdos634.L95C.Strips.lemma22iii_rat
#print axioms Erdos634.L95C.Strips.wit_lemma22ii
#print axioms Erdos634.L95C.Strips.wit_lemma22iii
