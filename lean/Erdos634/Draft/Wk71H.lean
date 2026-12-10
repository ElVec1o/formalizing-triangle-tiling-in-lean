import Mathlib
import Erdos634.Draft.Wk71G
import Erdos634.Draft.Wk69C

/-!
# Wk71H: the rational isosceles trapezoid of the decomposition is a `CLD` of zero defect (item 15e, atom G6)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2 (iii); Discrete Comput. Geom. 48 (2012) 334-337), Beeson, Beeson-Zhang, Zhang; `Wk69.frame_ratSimDiss`, `Wk69.ratTrap_ratSimDiss` (this project).

The labelled form of `Wk69.ratTrap_ratSimDiss`: `lemma22_iii_plane_LD` (actual-plane Lemma 2.2 (iii)), `frame_CLD` (the frame-form trapezoid), `ratTrap_CLD`: every `IsRatTrap 1 (pi - delta) delta S`, `delta = vang R.Delta 1`,
is a `CLD R S (fun _ => 0)`.  Both base angles `delta` and `pi - delta` (the flip: the same trapezoid read from its other base) have the zero defect.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.Wk36 Erdos634.CertCoord Erdos634.Draft.Wk43
  Erdos634.Draft.Wk58 Erdos634.LaczL22 Erdos634.Realizable Erdos634.Draft.Wk71 Erdos634.LaczL37 Erdos634.Draft.Wk38 Erdos634.Draft.Wk68 Erdos634.Draft.Wk69 Erdos634.LaczL35
open scoped RealInnerProductSpace

namespace Erdos634.Draft.Wk71

/-- **Lemma 2.2 (iii), actual-plane form, labelled.** -/
theorem lemma22_iii_plane_LD (R : RTri) (A w d : Plane) (W Dd : ℚ) (hW : 0 < W) (hD : 0 < Dd)
    (hwn : ‖w‖ = W) (hdn : ‖d‖ = Dd) (hang : InnerProductGeometry.angle w d = vang R.Δ 1)
    (hτpos : 0 < tTauI R.a R.b R.c W Dd) :
    CLD R (trapPlane A w d ((tTauI R.a R.b R.c W Dd : ℚ) : ℝ)) (fun _ => 0) := by
  have hdet := hdet_of_angle1 R w d W Dd hW hD hwn hdn hang
  have hw : inner ℝ w w = (W : ℝ) ^ 2 := by rw [real_inner_self_eq_norm_sq, hwn]
  have hd : inner ℝ d d = (Dd : ℝ) ^ 2 := by rw [real_inner_self_eq_norm_sq, hdn]
  have key := trap_iii_LD R A w d hdet W Dd hW hD hw hd (gram_of_angle1 R w d W Dd hW hD hwn hdn hang) hτpos
  rwa [chart_image_trap] at key

/-- the frame-form trapezoid of base `W`, leg `D`, base angle `delta`, labelled -/
theorem frame_CLD (R : RTri) (O u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    {δ : ℝ} (hδ : vang R.Δ 1 = δ) (h0 : 0 < δ) (h1 : δ < Real.pi) (W Dd : ℚ) (hW : 0 < W) (hD : 0 < Dd)
    (hτ : 0 < tTauI R.a R.b R.c W Dd) :
    CLD R (frImg O u v (trapCoords (cotR δ) (W : ℝ) ((Dd : ℝ) * Real.sin δ))) (fun _ => 0) := by
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hD' : (0 : ℝ) < Dd := by exact_mod_cast hD
  obtain ⟨e1, e2, e3⟩ := frame_angle u v hu hv huv h0.le h1.le (W : ℝ) (Dd : ℝ) hW' hD'
  have hset := frImg_eq_trapPlane O u v hu hv huv (sin_pos_of_bounds h0 h1) (W : ℝ) (Dd : ℝ)
    ((tTauI R.a R.b R.c W Dd : ℚ) : ℝ) hW' hD' (by rw [tTauI_mul R W Dd hW, hδ])
  rw [hset]
  exact lemma22_iii_plane_LD R O _ _ W Dd hW hD e1 e2 (by rw [e3, hδ]) hτ

theorem ratTrap_case_delta_CLD (R : RTri) {δ : ℝ} (hδ : vang R.Δ 1 = δ) (h0 : 0 < δ) (h1 : δ < Real.pi)
    (O u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (qb ql : ℚ) (hqb : 0 < (qb : ℝ)) (hql : 0 < (ql : ℝ))
    (ht : 0 < (qb : ℝ) - 2 * ((ql : ℝ) * Real.sin δ) * cotR δ) :
    CLD R (frImg O u v (trapCoords (cotR δ) (qb : ℝ) ((ql : ℝ) * Real.sin δ))) (fun _ => 0) := by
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
  exact frame_CLD R O u v hu hv huv hδ h0 h1 qb ql hqb' hql' hτ

/-- **R11d.G6.**  A trapezoid with rational base and leg (unit `1`) and base angle `delta` or `pi - delta` is a `CLD` of zero defect. -/
theorem ratTrap_CLD (R : RTri) {δ : ℝ} (hδ : vang R.Δ 1 = δ) (h0 : 0 < δ) (h1 : δ < Real.pi) {S : Set Plane}
    (hS : IsRatTrap 1 (Real.pi - δ) δ S) : CLD R S (fun _ => 0) := by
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
    exact frame_CLD R _ u (-v) hu hv' hq' hδ h0 h1 _ ql hW' hql' hτ
  · -- theta = delta
    simp only [mul_one] at hh hb ht ⊢
    exact ratTrap_case_delta_CLD R hδ h0 h1 O u v hu hv huv qb ql hb (by
      by_contra hc; push Not at hc; nlinarith) ht

#print axioms Erdos634.Draft.Wk71.lemma22_iii_plane_LD
#print axioms Erdos634.Draft.Wk71.ratTrap_CLD

end Erdos634.Draft.Wk71
