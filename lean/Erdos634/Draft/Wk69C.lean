import Mathlib
import Erdos634.Draft.Wk69B

/-!
# Wk69C: a rational trapezoid (base angle `delta` or `pi - delta`) is a rational similar dissection (item 15c, atom R10.2b)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Math. 140 (1995) Lemma 2.2 (iii); Discrete Comput. Geom. 48 (2012) 330-372, p. 335-337), Beeson, Beeson-Zhang.

`IsRatTrap 1 (pi - delta) delta S` has the long base `qb` and the leg `ql` rational and the base angle `theta in {pi - delta, delta}`.
* `theta = delta`: `frame_ratSimDiss` directly (the angle `delta` of the triangle `R` sits at vertex `1`).
* `theta = pi - delta`: the angle `pi - delta` cannot be an angle of `R` (it would exceed `pi` together with `delta`); the trapezoid is re-read from its OTHER base
  (the top, length `qb + 2 ql cos delta`, rational because `cos delta` is the rational `R.cos1`), where the base angle is `delta`: `flip_frImg` (set identity, frame `(O', u, -v)`).
`ratTrap_ratSimDiss`: `IsRatTrap 1 (pi - delta) delta S -> RatSimDiss R.Delta S` for every rational triangle `R` with `vang R.Delta 1 = delta`, `0 < delta < pi`.
-/

namespace Erdos634.Draft.Wk69

open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk68 Erdos634.LaczL22 Erdos634.LaczL35 Erdos634.LaczL37
open scoped RealInnerProductSpace

/-- the same trapezoid read from its other base -/
theorem flip_frImg (O u v : Plane) (c b h : ℝ) :
    frImg O u v (trapCoords c b h) = frImg (O + (c * h) • u + h • v) u (-v) (trapCoords (-c) (b - 2 * (c * h)) h) := by
  ext z
  constructor
  · rintro ⟨q, ⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨(q.1 - c * h, h - q.2), ⟨by linarith, by linarith, ?_, ?_⟩, ?_⟩
    · show (h - q.2) * -c ≤ q.1 - c * h
      nlinarith
    · show q.1 - c * h ≤ b - 2 * (c * h) - (h - q.2) * -c
      nlinarith
    · show O + q.1 • u + q.2 • v = O + (c * h) • u + h • v + (q.1 - c * h) • u + (h - q.2) • -v
      module
  · rintro ⟨q, ⟨h1, h2, h3, h4⟩, rfl⟩
    refine ⟨(q.1 + c * h, h - q.2), ⟨by linarith, by linarith, ?_, ?_⟩, ?_⟩
    · show (h - q.2) * c ≤ q.1 + c * h
      nlinarith
    · show q.1 + c * h ≤ b - (h - q.2) * c
      nlinarith
    · show O + (c * h) • u + h • v + q.1 • u + q.2 • -v = O + (q.1 + c * h) • u + (h - q.2) • v
      module

theorem cos_vang1_cos1 (R : RTri) : Real.cos (vang R.Δ 1) = ((R.cos1 : ℚ) : ℝ) := by
  rw [Erdos634.Draft.Wk22EquiInf.cos_vang1]
  have ha : (R.a : ℝ) ≠ 0 := by exact_mod_cast R.pa.ne'
  have hc : (R.c : ℝ) ≠ 0 := by exact_mod_cast R.pc.ne'
  unfold RTri.cos1
  push_cast
  rfl

/-- the case `theta = delta` -/
theorem ratTrap_case_delta (R : RTri) {δ : ℝ} (hδ : vang R.Δ 1 = δ) (h0 : 0 < δ) (h1 : δ < Real.pi)
    (O u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (qb ql : ℚ) (hqb : 0 < (qb : ℝ)) (hql : 0 < (ql : ℝ))
    (ht : 0 < (qb : ℝ) - 2 * ((ql : ℝ) * Real.sin δ) * cotR δ) :
    RatSimDiss R.Δ (frImg O u v (trapCoords (cotR δ) (qb : ℝ) ((ql : ℝ) * Real.sin δ))) := by
  have hqb' : 0 < qb := by exact_mod_cast hqb
  have hql' : 0 < ql := by exact_mod_cast hql
  have hs := sin_pos_of_bounds h0 h1
  have hc : ((ql : ℝ) * Real.sin δ) * cotR δ = (ql : ℝ) * Real.cos δ := by unfold cotR; field_simp
  have hτ : 0 < tTauI R.a R.b R.c qb ql := by
    have e := tTauI_mul R qb ql hqb'
    rw [hδ] at e
    have : 0 < ((tTauI R.a R.b R.c qb ql : ℚ) : ℝ) * (qb : ℝ) := by rw [e]; linarith [hc]
    have h2 : 0 < ((tTauI R.a R.b R.c qb ql : ℚ) : ℝ) := pos_of_mul_pos_left this hqb.le
    exact_mod_cast h2
  exact frame_ratSimDiss R O u v hu hv huv hδ h0 h1 qb ql hqb' hql' hτ

/-- **R10.2b.**  A trapezoid with rational base and leg (unit `1`) and base angle `delta` or `pi - delta` is a finite union of rational triangles similar to `R.Delta`. -/
theorem ratTrap_ratSimDiss (R : RTri) {δ : ℝ} (hδ : vang R.Δ 1 = δ) (h0 : 0 < δ) (h1 : δ < Real.pi) {S : Set Plane}
    (hS : IsRatTrap 1 (Real.pi - δ) δ S) : RatSimDiss R.Δ S := by
  obtain ⟨θ, O, u, v, qb, ql, hθ, hu, hv, huv, hh, hb, ht, rfl⟩ := hS
  have hs := sin_pos_of_bounds h0 h1
  rcases hθ with rfl | rfl
  · -- theta = pi - delta: read from the top base
    have esin : Real.sin (Real.pi - δ) = Real.sin δ := Real.sin_pi_sub δ
    have ecot : cotR (Real.pi - δ) = -cotR δ := by
      unfold cotR; rw [Real.cos_pi_sub, Real.sin_pi_sub]; ring
    rw [esin] at hh ht ⊢
    rw [ecot] at ht ⊢
    simp only [mul_one] at hh hb ht ⊢
    rw [flip_frImg]
    have hcc : ((ql : ℝ) * Real.sin δ) * cotR δ = (ql : ℝ) * Real.cos δ := by unfold cotR; field_simp
    have hcR : Real.cos δ = ((R.cos1 : ℚ) : ℝ) := by rw [← hδ]; exact cos_vang1_cos1 R
    -- the new base
    have eW : (qb : ℝ) - 2 * (-cotR δ * ((ql : ℝ) * Real.sin δ)) = (((qb + 2 * ql * R.cos1 : ℚ)) : ℝ) := by
      have : -cotR δ * ((ql : ℝ) * Real.sin δ) = -((ql : ℝ) * Real.cos δ) := by rw [← hcc]; ring
      rw [this, hcR]; push_cast; ring
    have hWpos : 0 < (qb : ℝ) - 2 * (-cotR δ * ((ql : ℝ) * Real.sin δ)) := by
      have : (qb : ℝ) - 2 * (-cotR δ * ((ql : ℝ) * Real.sin δ)) = (qb : ℝ) - 2 * ((ql : ℝ) * Real.sin δ) * -cotR δ := by ring
      rw [this]; exact ht
    rw [eW] at hWpos ⊢
    have hv' : ‖-v‖ = 1 := by rw [norm_neg]; exact hv
    have hq' : ⟪u, -v⟫ = 0 := by rw [inner_neg_right, huv, neg_zero]
    have hql' : 0 < ql := by
      have : 0 < (ql : ℝ) := by
        by_contra hc; push Not at hc; nlinarith
      exact_mod_cast this
    have hW' : 0 < qb + 2 * ql * R.cos1 := by exact_mod_cast hWpos
    have hτ : 0 < tTauI R.a R.b R.c (qb + 2 * ql * R.cos1) ql := by
      have e := tTauI_mul R (qb + 2 * ql * R.cos1) ql hW'
      rw [hδ] at e
      have e2 : ((tTauI R.a R.b R.c (qb + 2 * ql * R.cos1) ql : ℚ) : ℝ) * ((qb + 2 * ql * R.cos1 : ℚ) : ℝ) = (qb : ℝ) := by
        rw [e, hcR]; push_cast; ring
      have : 0 < ((tTauI R.a R.b R.c (qb + 2 * ql * R.cos1) ql : ℚ) : ℝ) * ((qb + 2 * ql * R.cos1 : ℚ) : ℝ) := by rw [e2]; exact hb
      have h2 := pos_of_mul_pos_left this hWpos.le
      exact_mod_cast h2
    rw [neg_neg]
    exact frame_ratSimDiss R _ u (-v) hu hv' hq' hδ h0 h1 _ ql hW' hql' hτ
  · -- theta = delta
    simp only [mul_one] at hh hb ht ⊢
    exact ratTrap_case_delta R hδ h0 h1 O u v hu hv huv qb ql hb (by
      by_contra hc; push Not at hc; nlinarith) ht

#print axioms Erdos634.Draft.Wk69.ratTrap_ratSimDiss
#print axioms Erdos634.Draft.Wk69.flip_frImg

end Erdos634.Draft.Wk69
