import Mathlib
import Erdos634.Draft.Wk68A
import Erdos634.Draft.LaczFormalL37Plane
import Erdos634.Draft.Wk22EquiInf

/-!
# Wk69B: Lemma 2.2 (iii) on a frame-form trapezoid (item 15c, atom R10.2)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2 (iii); Discrete Comput. Geom. 48 (2012) 330-372, p. 335-337), Beeson, Beeson-Zhang.

`tTauI R.a R.b R.c W D` IS the top ratio of the isosceles trapezoid with base `W`, leg `D` and base angle `delta = vang R.Delta 1`:
`tTauI * W = W - 2 D cos delta` (`tTauI_mul`), since `cos delta = (a^2 + c^2 - b^2)/(2 a c)` (`Wk22EquiInf.cos_vang1`).
`frame_ratSimDiss`: for an orthonormal frame `(u, v)`, the frame-form trapezoid `frImg O u v (trapCoords (cot delta) W (D sin delta))` (bottom base `W`, leg `D` at the angle `delta`,
positive top) is a finite union of rational triangles similar to `R.Delta`.  This is the reading of `lemma22_iii_plane` on the set form used by `IsRatTrap` (set identity `frImg_eq_trapPlane`).
-/

namespace Erdos634.Draft.Wk69

open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk68 Erdos634.LaczL22 Erdos634.LaczL35 Erdos634.LaczL37
open scoped RealInnerProductSpace

/-- the top ratio is `1 - 2 D cos delta / W` -/
theorem tTauI_mul (R : RTri) (W Dd : ℚ) (hW : 0 < W) :
    ((tTauI R.a R.b R.c W Dd : ℚ) : ℝ) * (W : ℝ) = (W : ℝ) - 2 * Dd * Real.cos (vang R.Δ 1) := by
  rw [Erdos634.Draft.Wk22EquiInf.cos_vang1]
  have ha : (R.a : ℝ) ≠ 0 := by exact_mod_cast R.pa.ne'
  have hc : (R.c : ℝ) ≠ 0 := by exact_mod_cast R.pc.ne'
  have hW' : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  unfold tTauI
  push_cast
  field_simp

theorem sin_pos_of_bounds {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi) : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi h0 h1

/-- the set identity: the frame-form trapezoid is the plane trapezoid of the lemma -/
theorem frImg_eq_trapPlane (O u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) {δ : ℝ} (hs : 0 < Real.sin δ)
    (W Dd τ : ℝ) (hW : 0 < W) (hD : 0 < Dd) (hτ : τ * W = W - 2 * Dd * Real.cos δ) :
    frImg O u v (trapCoords (cotR δ) W (Dd * Real.sin δ)) =
      trapPlane O (W • u) (Dd • (Real.cos δ • u + Real.sin δ • v)) τ := by
  have hh : 0 < Dd * Real.sin δ := mul_pos hD hs
  have hc : (Dd * Real.sin δ) * cotR δ = Dd * Real.cos δ := by
    unfold cotR; field_simp
  ext z
  constructor
  · rintro ⟨q, ⟨h1, h2, h3, h4⟩, rfl⟩
    set t : ℝ := q.2 / (Dd * Real.sin δ) with ht
    have hy : t * (Dd * Real.sin δ) = q.2 := by rw [ht]; field_simp
    have hyc : q.2 * cotR δ = t * (Dd * Real.cos δ) := by
      rw [← hy, ← hc]; ring
    obtain ⟨s, hs'⟩ : ∃ s : ℝ, s * W + t * (Dd * Real.cos δ) = q.1 := ⟨(q.1 - t * (Dd * Real.cos δ)) / W, by field_simp; ring⟩
    refine ⟨s, t, div_nonneg h1 hh.le, ?_, ?_, ?_, ?_⟩
    · rw [ht, div_le_one hh]; exact h2
    · have : 0 ≤ s * W := by rw [hyc] at h3; linarith
      exact nonneg_of_mul_nonneg_left this hW
    · have : s * W ≤ (1 + (τ - 1) * t) * W := by
        have e : (1 + (τ - 1) * t) * W = W + t * (τ * W) - t * W := by ring
        rw [e, hτ]
        rw [hyc] at h4
        nlinarith
      exact le_of_mul_le_mul_right this hW
    · rw [← hs', ← hy]
      module
  · rintro ⟨s, t, ht0, ht1, hs0, hs1, rfl⟩
    refine ⟨(s * W + t * (Dd * Real.cos δ), t * (Dd * Real.sin δ)), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · exact mul_nonneg ht0 hh.le
    · simpa using mul_le_mul_of_nonneg_right ht1 hh.le
    · have e : t * (Dd * Real.sin δ) * cotR δ = t * (Dd * Real.cos δ) := by rw [mul_assoc, hc]
      show t * (Dd * Real.sin δ) * cotR δ ≤ s * W + t * (Dd * Real.cos δ)
      rw [e]
      nlinarith [mul_nonneg hs0 hW.le]
    · have e : t * (Dd * Real.sin δ) * cotR δ = t * (Dd * Real.cos δ) := by rw [mul_assoc, hc]
      show s * W + t * (Dd * Real.cos δ) ≤ W - t * (Dd * Real.sin δ) * cotR δ
      rw [e]
      have := mul_le_mul_of_nonneg_right hs1 hW.le
      have e2 : (1 + (τ - 1) * t) * W = W + t * (τ * W) - t * W := by ring
      rw [e2, hτ] at this
      nlinarith
    · show O + s • (W • u) + t • (Dd • (Real.cos δ • u + Real.sin δ • v)) = O + (s * W + t * (Dd * Real.cos δ)) • u + (t * (Dd * Real.sin δ)) • v
      module

/-- the angle between the base vector and the leg vector of the frame -/
theorem frame_angle (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ Real.pi)
    (W Dd : ℝ) (hW : 0 < W) (hD : 0 < Dd) :
    ‖W • u‖ = W ∧ ‖Dd • (Real.cos δ • u + Real.sin δ • v)‖ = Dd ∧
      InnerProductGeometry.angle (W • u) (Dd • (Real.cos δ • u + Real.sin δ • v)) = δ := by
  have hn : ‖Real.cos δ • u + Real.sin δ • v‖ = 1 := by
    have h2 : ‖Real.cos δ • u + Real.sin δ • v‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, huv, norm_smul, norm_smul, hu, hv,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have a1 := sq_abs (Real.cos δ)
      have a2 := sq_abs (Real.sin δ)
      nlinarith [Real.sin_sq_add_cos_sq δ]
    nlinarith [norm_nonneg (Real.cos δ • u + Real.sin δ • v)]
  have e1 : ‖W • u‖ = W := by rw [norm_smul, hu, Real.norm_of_nonneg hW.le]; ring
  have e2 : ‖Dd • (Real.cos δ • u + Real.sin δ • v)‖ = Dd := by rw [norm_smul, hn, Real.norm_of_nonneg hD.le]; ring
  refine ⟨e1, e2, ?_⟩
  unfold InnerProductGeometry.angle
  rw [e1, e2]
  have hin : ⟪W • u, Dd • (Real.cos δ • u + Real.sin δ • v)⟫ = W * Dd * Real.cos δ := by
    simp only [inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, huv]
    ring
  rw [hin]
  have : W * Dd * Real.cos δ / (W * Dd) = Real.cos δ := by field_simp
  rw [this, Real.arccos_cos h0 h1]

/-- **R10.2.**  Lemma 2.2 (iii) for the frame-form trapezoid of base `W`, leg `D` and base angle `delta = vang R.Delta 1` -/
theorem frame_ratSimDiss (R : RTri) (O u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    {δ : ℝ} (hδ : vang R.Δ 1 = δ) (h0 : 0 < δ) (h1 : δ < Real.pi) (W Dd : ℚ) (hW : 0 < W) (hD : 0 < Dd)
    (hτ : 0 < tTauI R.a R.b R.c W Dd) :
    RatSimDiss R.Δ (frImg O u v (trapCoords (cotR δ) (W : ℝ) ((Dd : ℝ) * Real.sin δ))) := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hD' : (0 : ℝ) < Dd := by exact_mod_cast hD
  obtain ⟨e1, e2, e3⟩ := frame_angle u v hu hv huv h0.le h1.le (W : ℝ) (Dd : ℝ) hW' hD'
  have hset := frImg_eq_trapPlane O u v hu hv huv (sin_pos_of_bounds h0 h1) (W : ℝ) (Dd : ℝ)
    ((tTauI R.a R.b R.c W Dd : ℚ) : ℝ) hW' hD' (by rw [tTauI_mul R W Dd hW, hδ])
  rw [hset]
  exact lemma22_iii_plane R O _ _ W Dd hW hD e1 e2 (by rw [e3, hδ]) hτ

/-- negative control for the identity `tTauI_mul`: the top ratio is not `1` when `cos delta != 0` (here `(a,b,c) = (2,4,3)`, `W = 2`, `D = 1`, `cos delta = (a^2+c^2-b^2)/(2ac) = -1/4`, so `tTauI = 1 - 2 D cos delta / W = 5/4 != 1`) -/
theorem tTauI_ne_one_234 : tTauI 2 4 3 2 1 ≠ 1 := by
  unfold tTauI; norm_num

#print axioms Erdos634.Draft.Wk69.frame_ratSimDiss
#print axioms Erdos634.Draft.Wk69.frImg_eq_trapPlane
#print axioms Erdos634.Draft.Wk69.tTauI_mul

end Erdos634.Draft.Wk69
