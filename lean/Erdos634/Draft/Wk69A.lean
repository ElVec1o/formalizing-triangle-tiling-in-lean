import Mathlib
import Erdos634.Draft.Wk68A

/-!
# Wk69A: scaling a rational trapezoid to absolute rational units (item 15c, atom R10.1)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335-337; Discrete Math. 140 (1995) Lemma 2.2, 2.1).

`IsRatTrap u0 g d S` (Wk68A) has base and leg in `Q u0`.  The consumer (`lemma22_iii_plane`) needs the base `W` and the leg `D` in `Q` themselves.
`isRatTrap_scale_down`: for `u0 > 0`, `IsRatTrap u0 g d S` gives `S1` with `IsRatTrap 1 g d S1` and `S` the image of `S1` under `z |-> u0 z`.
-/

namespace Erdos634.Draft.Wk69

open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk68
open scoped RealInnerProductSpace

theorem trapCoords_smul {c b h : ℝ} {q : ℝ × ℝ} (hq : q ∈ trapCoords c b h) {r : ℝ} (hr : 0 < r) :
    (r * q.1, r * q.2) ∈ trapCoords c (r * b) (r * h) := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  refine ⟨mul_nonneg hr.le h1, ?_, ?_, ?_⟩
  · simpa using mul_le_mul_of_nonneg_left h2 hr.le
  · have := mul_le_mul_of_nonneg_left h3 hr.le
    simp only
    nlinarith
  · have := mul_le_mul_of_nonneg_left h4 hr.le
    simp only
    nlinarith

/-- the unit-scaled frame image -/
theorem frImg_smul_eq {O u v : Plane} {c b h : ℝ} {u0 : ℝ} (hu0 : 0 < u0) :
    frImg O u v (trapCoords c (b * u0) (h * u0)) =
      (fun z : Plane => u0 • z) '' frImg (u0⁻¹ • O) u v (trapCoords c b h) := by
  ext z
  constructor
  · rintro ⟨q, hq, rfl⟩
    have hq' := trapCoords_smul hq (inv_pos.mpr hu0)
    have e1 : u0⁻¹ * (b * u0) = b := by field_simp
    have e2 : u0⁻¹ * (h * u0) = h := by field_simp
    rw [e1, e2] at hq'
    refine ⟨u0⁻¹ • O + (u0⁻¹ * q.1) • u + (u0⁻¹ * q.2) • v, ⟨(u0⁻¹ * q.1, u0⁻¹ * q.2), hq', rfl⟩, ?_⟩
    simp only [smul_add, smul_smul]
    rw [mul_inv_cancel₀ hu0.ne', one_smul]
    have e3 : u0 * (u0⁻¹ * q.1) = q.1 := by field_simp
    have e4 : u0 * (u0⁻¹ * q.2) = q.2 := by field_simp
    rw [e3, e4]
  · rintro ⟨y, ⟨q, hq, rfl⟩, rfl⟩
    have hq' := trapCoords_smul hq hu0
    rw [mul_comm u0 b, mul_comm u0 h] at hq'
    refine ⟨(u0 * q.1, u0 * q.2), hq', ?_⟩
    simp only [smul_add, smul_smul]
    rw [mul_inv_cancel₀ hu0.ne', one_smul]

/-- **R10.1.** A rational trapezoid (base and leg in `Q u0`) is the `u0`-multiple of a trapezoid with base and leg in `Q`. -/
theorem isRatTrap_scale_down {u0 g d : ℝ} {S : Set Plane} (hu0 : 0 < u0) (h : IsRatTrap u0 g d S) :
    ∃ S1, IsRatTrap 1 g d S1 ∧ S = (fun z : Plane => u0 • z) '' S1 := by
  obtain ⟨θ, O, u, v, qb, ql, hθ, hu, hv, huv, hh, hb, ht, hS⟩ := h
  have hh1 : 0 < (ql : ℝ) * 1 * Real.sin θ := by
    have : 0 < (ql : ℝ) * Real.sin θ * u0 := by nlinarith
    have h2 : 0 < (ql : ℝ) * Real.sin θ := by
      by_contra hc
      push Not at hc
      nlinarith
    simpa using h2
  have hb1 : 0 < (qb : ℝ) * 1 := by
    have : 0 < (qb : ℝ) := by
      by_contra hc
      push Not at hc
      nlinarith
    simpa using this
  have ht1 : 0 < (qb : ℝ) * 1 - 2 * ((ql : ℝ) * 1 * Real.sin θ) * cotR θ := by
    have h3 : 0 < ((qb : ℝ) - 2 * ((ql : ℝ) * Real.sin θ) * cotR θ) * u0 := by nlinarith
    have h4 : 0 < (qb : ℝ) - 2 * ((ql : ℝ) * Real.sin θ) * cotR θ := by
      by_contra hc
      push Not at hc
      nlinarith
    simpa using h4
  refine ⟨frImg (u0⁻¹ • O) u v (trapCoords (cotR θ) ((qb : ℝ) * 1) ((ql : ℝ) * 1 * Real.sin θ)), ?_, ?_⟩
  · exact ⟨θ, u0⁻¹ • O, u, v, qb, ql, hθ, hu, hv, huv, hh1, hb1, ht1, rfl⟩
  · rw [hS]
    have e1 : (qb : ℝ) * u0 = ((qb : ℝ) * 1) * u0 := by ring
    have e2 : (ql : ℝ) * u0 * Real.sin θ = ((ql : ℝ) * 1 * Real.sin θ) * u0 := by ring
    rw [e1, e2]
    exact frImg_smul_eq hu0

/-- witness: the unit square, `u0 = 2` (a square of side `2`) scales down to the unit square -/
theorem isRatTrap_scale_down_witness :
    ∃ S1, IsRatTrap 1 (Real.pi / 2) (Real.pi / 2) S1 ∧
      frImg (0 : Plane) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (trapCoords 0 2 2)
        = (fun z : Plane => (2 : ℝ) • z) '' S1 := by
  have h : IsRatTrap 2 (Real.pi / 2) (Real.pi / 2)
      (frImg (0 : Plane) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (trapCoords 0 2 2)) := by
    refine ⟨Real.pi / 2, 0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, 1, 1, Or.inl rfl, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · simp [EuclideanSpace.inner_single_left]
    · simp
    · simp
    · simp [cotR]
    · simp [cotR]
  exact isRatTrap_scale_down (by norm_num) h

/-- negative control: the scaling conclusion fails for `u0 <= 0` in the sense that `IsRatTrap 0` is empty (Wk68A) -/
theorem scale_down_needs_unit (g d : ℝ) (S : Set Plane) : ¬ IsRatTrap 0 g d S := not_isRatTrap_zero g d S

#print axioms Erdos634.Draft.Wk69.isRatTrap_scale_down
#print axioms Erdos634.Draft.Wk69.isRatTrap_scale_down_witness

end Erdos634.Draft.Wk69
