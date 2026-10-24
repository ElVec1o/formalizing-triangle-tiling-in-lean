-- Draft/LaczFormalDCG19Ear56.lean -- STEP E3: the winding number `twP u v w z` of the triangle loop (u,v,w) about z: `twP_in` (= 1 on the open ccw triangle), `twP_out` (= 0 outside the closed triangle).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear55

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (wind turnSum angStep sideFn wind_zero_of_halfplane)
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC

namespace Erdos634.Draft.LaczFormal4E

/-- Winding number of the triangle loop `(u,v,w)` about `z`. -/
noncomputable def twP (u v w z : Plane) : ℝ :=
  (Complex.arg ((tC v - tC z) / (tC u - tC z)) + Complex.arg ((tC w - tC z) / (tC v - tC z)) +
    Complex.arg ((tC u - tC z) / (tC w - tC z))) / (2 * Real.pi)

theorem twP_cyc (u v w z : Plane) : twP v w u z = twP u v w z := by unfold twP; congr 1; ring

theorem twP_eq_wind (u v w z : Plane) : twP u v w z = wind ![tC u, tC v, tC w] (tC z) := by
  unfold twP wind turnSum angStep
  simp [Fin.sum_univ_three]

theorem oriP_eq_crs (a b z : Plane) : oriP a b z = (tC a - tC z).re * (tC b - tC z).im - (tC a - tC z).im * (tC b - tC z).re := by
  simp only [Complex.sub_re, Complex.sub_im, toC_re, toC_im]; unfold oriP; ring

theorem im_ratio (a b z : Plane) : ((tC b - tC z) / (tC a - tC z)).im * Complex.normSq (tC a - tC z) = oriP a b z := by
  rw [oriP_eq_crs]
  by_cases hc : Complex.normSq (tC a - tC z) = 0
  · have h0 : tC a - tC z = 0 := Complex.normSq_eq_zero.mp hc
    rw [h0]; simp
  · rw [Complex.div_im]; field_simp

theorem arg_pos_of_im {w : ℂ} (h : 0 < w.im) : 0 < Complex.arg w ∧ Complex.arg w < Real.pi := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr h.le) (fun h0 => ?_), Complex.arg_lt_pi_iff.mpr (Or.inr h.ne')⟩
  have := Complex.arg_eq_zero_iff.mp h0.symm
  linarith [this.2]

theorem twP_in (u v w z : Plane) (h1 : 0 < oriP u v z) (h2 : 0 < oriP v w z) (h3 : 0 < oriP w u z) : twP u v w z = 1 := by
  have pos : ∀ a b : Plane, 0 < oriP a b z → 0 < ((tC b - tC z) / (tC a - tC z)).im := by
    intro a b h
    have := im_ratio a b z
    by_contra hneg
    push Not at hneg
    have : ((tC b - tC z) / (tC a - tC z)).im * Complex.normSq (tC a - tC z) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (Complex.normSq_nonneg _)
    linarith [im_ratio a b z]
  obtain ⟨a1, b1⟩ := arg_pos_of_im (pos u v h1)
  obtain ⟨a2, b2⟩ := arg_pos_of_im (pos v w h2)
  obtain ⟨a3, b3⟩ := arg_pos_of_im (pos w u h3)
  have hne : ∀ a b : Plane, 0 < oriP a b z → (tC b - tC z) / (tC a - tC z) ≠ 0 := fun a b h hz => by
    have := pos a b h; rw [hz] at this; simp at this
  -- the three ratios multiply to 1
  have hza : ∀ a b : Plane, 0 < oriP a b z → tC a - tC z ≠ 0 ∧ tC b - tC z ≠ 0 := by
    intro a b h
    refine ⟨fun h0 => ?_, fun h0 => ?_⟩
    · have := im_ratio a b z; rw [h0] at this; simp at this; linarith
    · have := hne a b h; rw [h0] at this; simp at this
  obtain ⟨zu, zv⟩ := hza u v h1
  obtain ⟨_, zw⟩ := hza v w h2
  have hprod : ((tC v - tC z) / (tC u - tC z)) * ((tC w - tC z) / (tC v - tC z)) * ((tC u - tC z) / (tC w - tC z)) = 1 := by
    field_simp
  have hang : ((Complex.arg ((tC v - tC z) / (tC u - tC z)) + Complex.arg ((tC w - tC z) / (tC v - tC z)) +
      Complex.arg ((tC u - tC z) / (tC w - tC z)) : ℝ) : Real.Angle) = 0 := by
    have e1 := Complex.arg_mul_coe_angle (hne u v h1) (hne v w h2)
    have e2 := Complex.arg_mul_coe_angle (mul_ne_zero (hne u v h1) (hne v w h2)) (hne w u h3)
    rw [hprod] at e2
    simp only [Complex.arg_one, Real.Angle.coe_zero] at e2
    rw [Real.Angle.coe_add, Real.Angle.coe_add, ← e1]
    exact e2.symm
  obtain ⟨k, hk⟩ := Real.Angle.coe_eq_zero_iff.mp hang
  have hk1 : (k : ℝ) * (2 * Real.pi) = Complex.arg ((tC v - tC z) / (tC u - tC z)) + Complex.arg ((tC w - tC z) / (tC v - tC z)) +
      Complex.arg ((tC u - tC z) / (tC w - tC z)) := by simpa [zsmul_eq_mul] using hk
  have hpi := Real.pi_pos
  have hk0 : (0 : ℝ) < k := by nlinarith
  have hk3 : (k : ℝ) < 2 := by nlinarith
  have hk1' : k = 1 := by
    have : (0 : ℤ) < k := by exact_mod_cast hk0
    have : k < 2 := by exact_mod_cast hk3
    omega
  unfold twP
  rw [← hk1, hk1']; field_simp; norm_num

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.twP_in
