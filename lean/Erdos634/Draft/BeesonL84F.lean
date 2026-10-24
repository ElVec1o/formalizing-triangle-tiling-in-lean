import Erdos634.Draft.BeesonL84E

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP R4a: `NoRelation` from `a, b in Q(lambda)` with positive `lambda`-coefficients

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, proof of Lemma 7.5, p. 16), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`noRelation_of_Qlam`: if `a/c = x lambda + y`, `b/c = z lambda + w` with `lambda` irrational, `x, y, z, w` rational and `x > 0`, `z > 0`, then no relation `j c = u a + v b` with `j > 0` holds
(coefficient of `lambda`: `u x + v z = 0` forces `u = v = 0`, so `j = 0`).  This is only the algebraic tail of the printed argument; Lemma 7.4 (`a, b in Q(lambda)`) and the sign claim `x, z > 0`
(printed cases 1, 2 of p. 16) are NOT proved here (see NOTES.md, R4).
-/

open Erdos634.Geometry Erdos634.Draft.BeesonL77 Erdos634.EdgeWordConversion

namespace Erdos634.Draft.BeesonL84

variable {N : ℕ}

theorem noRelation_of_Qlam (D : CongruentDissection N) {l x y z w : ℝ} (hl : Irrational l)
    (hx : ∃ q : ℚ, (q : ℝ) = x) (hy : ∃ q : ℚ, (q : ℝ) = y) (hz : ∃ q : ℚ, (q : ℝ) = z) (hw : ∃ q : ℚ, (q : ℝ) = w)
    (hxp : 0 < x) (hzp : 0 < z)
    (ha : sideLen D 0 = (x * l + y) * sideLen D 2) (hb : sideLen D 1 = (z * l + w) * sideLen D 2) : NoRelation D := by
  rintro ⟨j, u, v, hj, hrel⟩
  obtain ⟨qx, rfl⟩ := hx
  obtain ⟨qy, rfl⟩ := hy
  obtain ⟨qz, rfl⟩ := hz
  obtain ⟨qw, rfl⟩ := hw
  have hc := sideLen_pos D 2
  rw [ha, hb] at hrel
  -- divide by c: j = (u qx + v qz) l + (u qy + v qw)
  have h1 : (j : ℝ) = ((u * qx + v * qz : ℚ) : ℝ) * l + ((u * qy + v * qw : ℚ) : ℝ) := by
    have : (j : ℝ) * sideLen D 2 = (((u * qx + v * qz : ℚ) : ℝ) * l + ((u * qy + v * qw : ℚ) : ℝ)) * sideLen D 2 := by
      rw [hrel]; push_cast; ring
    exact mul_right_cancel₀ hc.ne' this
  set P : ℚ := u * qx + v * qz with hP
  set Q : ℚ := u * qy + v * qw with hQ
  have hP0 : P = 0 := by
    by_contra hne
    apply hl
    refine ⟨(j - Q) / P, ?_⟩
    have hPr : (P : ℝ) ≠ 0 := by exact_mod_cast hne
    push_cast
    field_simp
    linarith
  have hx' : 0 < qx := by exact_mod_cast hxp
  have hz' : 0 < qz := by exact_mod_cast hzp
  have huv : (u : ℚ) = 0 ∧ (v : ℚ) = 0 := by
    have hu0 : (0 : ℚ) ≤ u := Nat.cast_nonneg u
    have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
    have a1 : (u : ℚ) * qx = 0 := by
      have : 0 ≤ (u : ℚ) * qx := mul_nonneg hu0 hx'.le
      have : 0 ≤ (v : ℚ) * qz := mul_nonneg hv0 hz'.le
      linarith [hP0]
    have a2 : (v : ℚ) * qz = 0 := by
      have : 0 ≤ (u : ℚ) * qx := mul_nonneg hu0 hx'.le
      have : 0 ≤ (v : ℚ) * qz := mul_nonneg hv0 hz'.le
      linarith [hP0]
    exact ⟨(mul_eq_zero.mp a1).resolve_right hx'.ne', (mul_eq_zero.mp a2).resolve_right hz'.ne'⟩
  have hu : u = 0 := by exact_mod_cast huv.1
  have hv : v = 0 := by exact_mod_cast huv.2
  subst hu; subst hv
  have : (j : ℝ) = 0 := by rw [h1]; simp [hP, hQ]
  have : j = 0 := by exact_mod_cast this
  omega

end Erdos634.Draft.BeesonL84

#print axioms Erdos634.Draft.BeesonL84.noRelation_of_Qlam
