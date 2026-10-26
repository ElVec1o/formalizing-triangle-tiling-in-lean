import Mathlib
import Erdos634.Draft.BRPFW4L34c1

/-!
Credit: Michael Beeson and Rosu (Lemma 34, Case 2 = mirror image of Case 1), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, Lemma 34 helper pieces c2: the reflection across the perpendicular bisector of the side  (NOTE/UNAUDITED)
`mirrorIso e m0 x = m0 + rho (x - m0)`, `rho v = v - 2 <e,v> e` (reflection in the line perpendicular to the unit vector `e`).
`mirror_line`: it maps `P0 + s e` to `P0 + (L - s) e` for `m0 = P0 + (L/2) e`; `cross e (mirror x - mirror y) = cross e (x - y)`.
-/

open scoped Classical
open Erdos634.Geometry

namespace Erdos634.Draft.BRPFW4

/-- the linear reflection `v -> v - 2 <e,v> e` -/
noncomputable def rhoLin (e : Plane) : Plane ≃ₗᵢ[ℝ] Plane := Submodule.reflection (ℝ ∙ e)ᗮ

theorem rhoLin_apply {e : Plane} (he : ‖e‖ = 1) (v : Plane) : rhoLin e v = v - (2 * inner ℝ e v) • e := by
  unfold rhoLin
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp [he]
  module

/-- the reflection across the line through `m0` perpendicular to `e` -/
noncomputable def mirrorIso (e m0 : Plane) : Plane ≃ᵃⁱ[ℝ] Plane :=
  ((AffineIsometryEquiv.constVAdd ℝ Plane (-m0)).trans (rhoLin e).toAffineIsometryEquiv).trans
    (AffineIsometryEquiv.constVAdd ℝ Plane m0)

theorem mirrorIso_apply (e m0 x : Plane) : mirrorIso e m0 x = m0 + rhoLin e (-m0 + x) := rfl

theorem rho_e {e : Plane} (he : ‖e‖ = 1) : rhoLin e e = -e := by
  rw [rhoLin_apply he]
  have : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  rw [this]; module

theorem mirror_line {e : Plane} (he : ‖e‖ = 1) (P0 : Plane) (L s : ℝ) :
    mirrorIso e (P0 + (L / 2) • e) (P0 + s • e) = P0 + (L - s) • e := by
  rw [mirrorIso_apply]
  have h1 : -(P0 + (L / 2) • e) + (P0 + s • e) = (s - L / 2) • e := by module
  rw [h1, map_smul, rho_e he]
  module

theorem mirror_sub {e : Plane} (he : ‖e‖ = 1) (m0 x y : Plane) :
    mirrorIso e m0 x - mirrorIso e m0 y = rhoLin e (x - y) := by
  rw [mirrorIso_apply, mirrorIso_apply, add_sub_add_left_eq_sub, ← map_sub]
  congr 1
  abel

theorem cross_rho {e : Plane} (he : ‖e‖ = 1) (v : Plane) : cross e (rhoLin e v) = cross e v := by
  rw [rhoLin_apply he]
  simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem mirror_involutive {e : Plane} (m0 x : Plane) (he : ‖e‖ = 1) :
    mirrorIso e m0 (mirrorIso e m0 x) = x := by
  rw [mirrorIso_apply (x := mirrorIso e m0 x), mirrorIso_apply]
  have : -m0 + (m0 + rhoLin e (-m0 + x)) = rhoLin e (-m0 + x) := by abel
  rw [this]
  have h2 : rhoLin e (rhoLin e (-m0 + x)) = -m0 + x := by
    rw [rhoLin_apply he, rhoLin_apply he]
    simp only [map_sub, map_smul, inner_sub_right, inner_smul_right]
    have : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
    rw [this]; module
  rw [h2]; abel

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.mirror_line
#print axioms Erdos634.Draft.BRPFW4.mirror_involutive
