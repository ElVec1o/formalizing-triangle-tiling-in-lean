import Erdos634.Draft.L95CRatBase3

/-!
# L95C RatTile: the trigonometric data of a rational tile (Lemma 2.2 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
For a rational tile `R` (sides `a, b, c`), `alpha`, `beta` its angles at the vertices 0 and 1: `cos alpha`, `cos beta` are rational, `sin^2`, `sin alpha sin beta` are rational (law of sines
`sin alpha / a = sin beta / b`, `sin^2 = 1 - cos^2`), and `sin(alpha+beta) = (c/a) sin alpha > 0`.  `TileData` collects this; `RatPar.of_data` builds `RatPar R P` from it and rational `p, q`.
-/

namespace Erdos634.L95C.Strips

open Erdos634.Geometry Erdos634.LaczL22 Erdos634.LaczL21 Erdos634.CertCoord Erdos634.L95C.L22 Erdos634.L95C.Gen Erdos634.L95C Erdos634.LaczL35

theorem IsQ.div {x y : ℝ} (hx : IsQ x) (hy : IsQ y) : IsQ (x / y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a / b, by push_cast; ring⟩

structure TileData (R : RTri) (sa ca sb cb : ℝ) : Prop where
  hca : ca = ((R.b : ℝ) ^ 2 + (R.c : ℝ) ^ 2 - (R.a : ℝ) ^ 2) / (2 * R.b * R.c)
  hcb : cb = ((R.a : ℝ) ^ 2 + (R.c : ℝ) ^ 2 - (R.b : ℝ) ^ 2) / (2 * R.a * R.c)
  hsa2 : IsQ (sa ^ 2)
  hsb2 : IsQ (sb ^ 2)
  hsasb : IsQ (sa * sb)
  hprop1 : sa ^ 2 * (R.b : ℝ) ^ 2 = sb ^ 2 * (R.a : ℝ) ^ 2
  hprop2 : sa ^ 2 * (R.c : ℝ) ^ 2 = (sa * cb + ca * sb) ^ 2 * (R.a : ℝ) ^ 2

theorem RatPar.of_data {R : RTri} {P : Par} (hd : TileData R P.sa P.ca P.sb P.cb) (hp : IsQ P.p) (hq : IsQ P.q) :
    RatPar R P :=
  ⟨hd.hca, hd.hcb, hd.hsa2, hd.hsb2, hd.hsasb, hp, hq, hd.hprop1, by unfold Par.sg; exact hd.hprop2⟩

theorem tileData (R : RTri) (hγ : True) :
    TileData R (Real.sin (vang R.Δ 0)) (Real.cos (vang R.Δ 0)) (Real.sin (vang R.Δ 1)) (Real.cos (vang R.Δ 1)) := by
  have ha : (0 : ℝ) < R.a := by exact_mod_cast R.pa
  have hb : (0 : ℝ) < R.b := by exact_mod_cast R.pb
  have hc : (0 : ℝ) < R.c := by exact_mod_cast R.pc
  set ca := Real.cos (vang R.Δ 0) with hca
  set cb := Real.cos (vang R.Δ 1) with hcb
  set sa := Real.sin (vang R.Δ 0) with hsa
  set sb := Real.sin (vang R.Δ 1) with hsb
  have hca' : ca = ((R.b : ℝ) ^ 2 + (R.c : ℝ) ^ 2 - (R.a : ℝ) ^ 2) / (2 * R.b * R.c) := RTri.cos_vang0 R
  have hcb' : cb = ((R.a : ℝ) ^ 2 + (R.c : ℝ) ^ 2 - (R.b : ℝ) ^ 2) / (2 * R.a * R.c) := RTri.cos_vang1 R
  have hsa0 : 0 ≤ sa := Real.sin_nonneg_of_nonneg_of_le_pi (by unfold vang; exact EuclideanGeometry.angle_nonneg _ _ _) (by unfold vang; exact EuclideanGeometry.angle_le_pi _ _ _)
  have hsb0 : 0 ≤ sb := Real.sin_nonneg_of_nonneg_of_le_pi (by unfold vang; exact EuclideanGeometry.angle_nonneg _ _ _) (by unfold vang; exact EuclideanGeometry.angle_le_pi _ _ _)
  have hsa2 : sa ^ 2 = 1 - ca ^ 2 := by rw [hsa, hca]; linarith [Real.sin_sq_add_cos_sq (vang R.Δ 0)]
  have hsb2 : sb ^ 2 = 1 - cb ^ 2 := by rw [hsb, hcb]; linarith [Real.sin_sq_add_cos_sq (vang R.Δ 1)]
  have hq1 : IsQ ca := ⟨((R.b : ℚ) ^ 2 + R.c ^ 2 - R.a ^ 2) / (2 * R.b * R.c), by rw [hca']; push_cast; ring⟩
  have hq2 : IsQ cb := ⟨((R.a : ℚ) ^ 2 + R.c ^ 2 - R.b ^ 2) / (2 * R.a * R.c), by rw [hcb']; push_cast; ring⟩
  have hSA2 : IsQ (sa ^ 2) := by rw [hsa2]; exact (show IsQ 1 from ⟨1, by norm_num⟩).sub (hq1.pow 2)
  have hSB2 : IsQ (sb ^ 2) := by rw [hsb2]; exact (show IsQ 1 from ⟨1, by norm_num⟩).sub (hq2.pow 2)
  have hprop1 : sa ^ 2 * (R.b : ℝ) ^ 2 = sb ^ 2 * (R.a : ℝ) ^ 2 := by
    rw [hsa2, hsb2, hca', hcb']
    field_simp
    ring
  have hlin : sa * R.b = sb * R.a := by
    have h1 : (sa * R.b) ^ 2 = (sb * R.a) ^ 2 := by rw [mul_pow, mul_pow]; exact hprop1
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp h1
  have hsasb : sa * sb = sa ^ 2 * R.b / R.a := by
    field_simp
    nlinarith [hlin]
  have hSS : IsQ (sa * sb) := by
    rw [hsasb]
    exact (hSA2.mul ⟨R.b, rfl⟩).div ⟨R.a, rfl⟩
  have hsg : sa * cb + ca * sb = sa * R.c / R.a := by
    have h1 : sb = sa * R.b / R.a := by field_simp; linarith [hlin]
    rw [h1, hca', hcb']
    field_simp
    ring
  refine ⟨hca', hcb', hSA2, hSB2, hSS, hprop1, ?_⟩
  rw [hsg]
  field_simp

end Erdos634.L95C.Strips
