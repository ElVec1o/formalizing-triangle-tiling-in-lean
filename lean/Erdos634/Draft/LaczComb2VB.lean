import Mathlib
import Erdos634.CertCoord
import Erdos634.Draft.LaczComb2VA

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 2 (verbatim) -- part VB: the normalising similarity

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 2), Beeson-Zhang.
Formalization debt, not progress on the /goal outcomes.

The similarity `E x = M (x - p)`, `M = [[a, b], [-b, a]]` (rotation and homothety), as an affine equivalence of the
plane (`simE`), its action on coordinates, and the fact that it preserves the corner angles of triangles
(`allAngles_simE_subset`), so that the tiles of the transported region dissection have angles in the original
angle set.
-/

namespace Erdos634.Laczkovich.LaczComb2V

open Erdos634.Geometry Erdos634.CertCoord Erdos634.DissectionMap Erdos634.RegionDissection
open Erdos634.Laczkovich.L1990G Erdos634.Laczkovich.L1990H Erdos634.Laczkovich.L1990T1D

/-- The linear map `M = [[a, b], [-b, a]]`. -/
noncomputable def simLin (a b : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun x := mkPt (a * x 0 + b * x 1) (-b * x 0 + a * x 1)
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring

theorem simLin_apply (a b : ℝ) (x : Plane) :
    simLin a b x = mkPt (a * x 0 + b * x 1) (-b * x 0 + a * x 1) := rfl

/-- The inverse matrix `(1 / (a^2 + b^2)) [[a, -b], [b, a]]`. -/
noncomputable def simInv (a b : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun x := mkPt ((a * x 0 - b * x 1) / (a ^ 2 + b ^ 2)) ((b * x 0 + a * x 1) / (a ^ 2 + b ^ 2))
  map_add' x y := by
    ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp <;> ring

noncomputable def simLinEquiv (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) : Plane ≃ₗ[ℝ] Plane :=
  LinearEquiv.ofLinear (simLin a b) (simInv a b)
    (by
      apply LinearMap.ext; intro x
      ext i; fin_cases i <;> simp [simLin_apply, simInv] <;> field_simp <;> ring)
    (by
      apply LinearMap.ext; intro x
      ext i; fin_cases i <;> simp [simLin_apply, simInv] <;> field_simp <;> ring)

/-- The normalising similarity `E x = M (x - p)`. -/
noncomputable def simE (p : Plane) (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) : Plane ≃ᵃ[ℝ] Plane :=
  (AffineEquiv.constVAdd ℝ Plane (-p)).trans (simLinEquiv a b hab).toAffineEquiv

theorem simE_apply (p : Plane) (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) (x : Plane) :
    simE p a b hab x = mkPt (a * (x 0 - p 0) + b * (x 1 - p 1)) (-b * (x 0 - p 0) + a * (x 1 - p 1)) := by
  ext i; fin_cases i <;> simp [simE, simLinEquiv, simLin_apply] <;> ring

theorem simE_sub (p : Plane) (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) (x y : Plane) :
    simE p a b hab x - simE p a b hab y = simLin a b (x - y) := by
  ext i; fin_cases i <;> simp [simE_apply, simLin_apply] <;> ring

theorem simLin_inner (a b : ℝ) (u v : Plane) :
    inner ℝ (simLin a b u) (simLin a b v) = (a ^ 2 + b ^ 2) * inner ℝ u v := by
  rw [Erdos634.Laczkovich.L1990G.inner_eq_dot, Erdos634.Laczkovich.L1990G.inner_eq_dot]
  simp only [dot, simLin_apply, mkPt_zero, mkPt_one]
  ring

theorem simLin_norm (a b : ℝ) (u : Plane) : ‖simLin a b u‖ = Real.sqrt (a ^ 2 + b ^ 2) * ‖u‖ := by
  have h : ‖simLin a b u‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, simLin_inner]
  rw [← Real.sqrt_sq (norm_nonneg (simLin a b u)), h, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg u)]

theorem simLin_angle (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) (u v : Plane) :
    InnerProductGeometry.angle (simLin a b u) (simLin a b v) = InnerProductGeometry.angle u v := by
  unfold InnerProductGeometry.angle
  congr 1
  rw [simLin_inner, simLin_norm, simLin_norm]
  have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
  have hsq : Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (a ^ 2 + b ^ 2) = a ^ 2 + b ^ 2 :=
    Real.mul_self_sqrt hpos.le
  have : Real.sqrt (a ^ 2 + b ^ 2) * ‖u‖ * (Real.sqrt (a ^ 2 + b ^ 2) * ‖v‖) =
      (a ^ 2 + b ^ 2) * (‖u‖ * ‖v‖) := by
    calc Real.sqrt (a ^ 2 + b ^ 2) * ‖u‖ * (Real.sqrt (a ^ 2 + b ^ 2) * ‖v‖)
        = (Real.sqrt (a ^ 2 + b ^ 2) * Real.sqrt (a ^ 2 + b ^ 2)) * (‖u‖ * ‖v‖) := by ring
      _ = (a ^ 2 + b ^ 2) * (‖u‖ * ‖v‖) := by rw [hsq]
  rw [this]
  exact mul_div_mul_left _ _ hab

theorem cornerAngle_simE (p : Plane) (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) (x y z : Plane) :
    cornerAngle (simE p a b hab x) (simE p a b hab y) (simE p a b hab z) = cornerAngle x y z := by
  unfold cornerAngle EuclideanGeometry.angle
  simp only [vsub_eq_sub]
  rw [simE_sub, simE_sub, simLin_angle a b hab]

theorem mapTri_pts' (e : Plane ≃ᵃ[ℝ] Plane) (T : Tri) (k : Fin 3) : (mapTri e T).pts k = e (T.pts k) := rfl

theorem modelAngles_simE_subset (p : Plane) (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) (T : Tri) :
    modelAngles (mapTri (simE p a b hab) T) ⊆ modelAngles T := by
  rintro _ ⟨k, rfl⟩
  exact ⟨k, by simp only [mapTri_pts']; exact cornerAngle_simE p a b hab _ _ _⟩

theorem allAngles_simE_subset {N : ℕ} (p : Plane) (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) (R : RegionDissection N) :
    allAngles (mapRegionDissection (simE p a b hab) R) ⊆ allAngles R := by
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  refine Set.mem_iUnion.mpr ⟨i, ?_⟩
  rw [mapRegionDissection_tile] at hi
  exact modelAngles_simE_subset p a b hab _ hi

theorem convex_image_affine (e : Plane ≃ᵃ[ℝ] Plane) {S : Set Plane} (h : Convex ℝ S) : Convex ℝ (e '' S) :=
  h.affine_image e.toAffineMap

end Erdos634.Laczkovich.LaczComb2V

#print axioms Erdos634.Laczkovich.LaczComb2V.allAngles_simE_subset
