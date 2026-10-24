import Mathlib
import Erdos634.Draft.L32FanNB
import Erdos634.Draft.L1990Thm1E

/-!
# DCG 48 (2012) Remark 2.3, general N, part C: the tiles, the region equality, disjoint interiors

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Remark 2.3), Beeson-Zhang.  Formalization debt.

Tile `T_k = (P_k, P_{k+1}, X)`; the union of the `T_k`, `k < m`, equals the half-plane polygon `fanPoly` (discrete intermediate value
argument on the signs of `cross(P_k, x)`), and distinct tiles have disjoint interiors (separated by the line through `X` and `P_{k+1}`).
-/

namespace Erdos634.Draft.L32FanN

open Erdos634.Geometry Erdos634.CertCoord Erdos634.AreaDet Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21

variable (γ : ℝ)

theorem det_tile (θ : ℝ) : det3 (Real.cos θ) (Real.sin θ) (Real.cos (θ + γ)) (Real.sin (θ + γ)) 0 0 = Real.sin γ := by
  simp only [det3, Real.cos_add, Real.sin_add]
  linear_combination (Real.sin γ) * Real.sin_sq_add_cos_sq θ

theorem sin_pos_gamma (hg : 0 < γ) (hγπ : γ < Real.pi) : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hg hγπ

/-- The tile `(P_θ, P_{θ+γ}, X)`. -/
noncomputable def tileT (hg : 0 < γ) (hγπ : γ < Real.pi) (θ : ℝ) : Tri :=
  mkTri (Real.cos θ) (Real.sin θ) (Real.cos (θ + γ)) (Real.sin (θ + γ)) 0 0
    (by rw [det_tile]; exact (sin_pos_gamma γ hg hγπ).ne')

variable (hg : 0 < γ) (hγπ : γ < Real.pi)
include hg hγπ

theorem tileT_pts (θ : ℝ) : (tileT γ hg hγπ θ).pts = ![PtR θ, PtR (θ + γ), mkPt 0 0] :=
  mkTri_pts _ _ _ _ _ _ _

theorem mk_coords' (x : Plane) : x = mkPt (x 0) (x 1) := by
  ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one]

/-- membership in a tile from three sign conditions -/
theorem tile_mem (θ : ℝ) (x : Plane) (h1 : 0 ≤ cross2 (PtR θ) x) (h2 : cross2 (PtR (θ + γ)) x ≤ 0)
    (h3 : 0 ≤ cross2 (PtR (θ + γ) - PtR θ) (x - PtR θ)) : x ∈ (tileT γ hg hγπ θ).carrier := by
  have hD : 0 < det3 (Real.cos θ) (Real.sin θ) (Real.cos (θ + γ)) (Real.sin (θ + γ)) 0 0 := by
    rw [det_tile]; exact sin_pos_gamma γ hg hγπ
  rw [mk_coords' γ hg hγπ x]
  have e0 : det3 (x 0) (x 1) (Real.cos (θ + γ)) (Real.sin (θ + γ)) 0 0 = - cross2 (PtR (θ + γ)) x := by
    simp only [det3, cross2, PtR, mkPt_zero, mkPt_one]; ring
  have e1 : det3 (Real.cos θ) (Real.sin θ) (x 0) (x 1) 0 0 = cross2 (PtR θ) x := by
    simp only [det3, cross2, PtR, mkPt_zero, mkPt_one]; ring
  have e2 : det3 (Real.cos θ) (Real.sin θ) (Real.cos (θ + γ)) (Real.sin (θ + γ)) (x 0) (x 1)
      = cross2 (PtR (θ + γ) - PtR θ) (x - PtR θ) := by
    simp only [det3, cross2, PtR, PiLp.sub_apply, mkPt_zero, mkPt_one]; ring
  exact mem_carrier_of_dets hD (by rw [e0]; linarith) (by rw [e1]; exact h1) (by rw [e2]; exact h3)

omit hg hγπ in
theorem convex_ge2 (w : Plane) : Convex ℝ {x : Plane | 0 ≤ cross2 w x} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq] at *
  obtain rfl : b = 1 - a := by linarith
  simp only [cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  nlinarith [mul_nonneg ha hx, mul_nonneg hb hy]

omit hg hγπ in
theorem convex_le2 (w : Plane) : Convex ℝ {x : Plane | cross2 w x ≤ 0} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq] at *
  obtain rfl : b = 1 - a := by linarith
  simp only [cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at *
  nlinarith [mul_nonneg ha (neg_nonneg.2 hx), mul_nonneg hb (neg_nonneg.2 hy)]

omit hg hγπ in
theorem cross2_X_right (w : Plane) : cross2 w (mkPt 0 0) = 0 := by
  simp [cross2, mkPt_zero, mkPt_one]

/-- `T_θ` lies on the left of every ray `P_φ` with `φ <= θ`, `θ + γ - φ <= π`. -/
theorem tile_ge (θ φ : ℝ) (h1 : 0 ≤ θ - φ) (h2 : θ + γ - φ ≤ Real.pi) :
    (tileT γ hg hγπ θ).carrier ⊆ {x : Plane | 0 ≤ cross2 (PtR φ) x} := by
  show Tri.carrier _ ⊆ _
  unfold Tri.carrier
  rw [tileT_pts]
  apply convexHull_min _ (convex_ge2 _)
  rintro p ⟨i, rfl⟩
  fin_cases i
  · show 0 ≤ cross2 (PtR φ) (PtR θ)
    rw [cross_PtR]; exact Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith)
  · show 0 ≤ cross2 (PtR φ) (PtR (θ + γ))
    rw [cross_PtR]; exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) h2
  · show 0 ≤ cross2 (PtR φ) (mkPt 0 0)
    rw [cross2_X_right]

theorem tile_le (θ : ℝ) : (tileT γ hg hγπ θ).carrier ⊆ {x : Plane | cross2 (PtR (θ + γ)) x ≤ 0} := by
  show Tri.carrier _ ⊆ _
  unfold Tri.carrier
  rw [tileT_pts]
  apply convexHull_min _ (convex_le2 _)
  rintro p ⟨i, rfl⟩
  fin_cases i
  · show cross2 (PtR (θ + γ)) (PtR θ) ≤ 0
    rw [cross_PtR]
    have : θ - (θ + γ) = -γ := by ring
    rw [this, Real.sin_neg]
    linarith [sin_pos_gamma γ hg hγπ]
  · show cross2 (PtR (θ + γ)) (PtR (θ + γ)) ≤ 0
    rw [cross2_self]
  · show cross2 (PtR (θ + γ)) (mkPt 0 0) ≤ 0
    rw [cross2_X_right]

omit hg hγπ in
theorem PtR_ne_zero (θ : ℝ) : PtR θ ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp [PtR, mkPt_zero, mkPt_one] at h0 h1
  nlinarith [Real.sin_sq_add_cos_sq θ]

omit hg hγπ in
/-- Two sets separated by a line through the origin have disjoint interiors. -/
theorem disj_of_sep (Ta Tb : Set Plane) (w : Plane) (hw : w ≠ 0) (hA : ∀ x ∈ Ta, cross2 w x ≤ 0)
    (hB : ∀ x ∈ Tb, 0 ≤ cross2 w x) : Disjoint (interior Ta) (interior Tb) := by
  rw [Set.disjoint_left]
  intro p hpa hpb
  have hI : p ∈ interior (Ta ∩ Tb) := by rw [interior_inter]; exact ⟨hpa, hpb⟩
  have hp := interior_subset hI
  refine Erdos634.Laczkovich.L1990T1E.not_mem_interior_of_cross (Ta ∩ Tb) (-w) 0 (neg_ne_zero.2 hw) ?_ p ?_ hI
  · intro x hx
    have := hA x hx.1
    simp only [sub_zero, cross_neg_left]
    show 0 ≤ - cross2 w x
    linarith
  · have a1 := hA p hp.1
    have a2 := hB p hp.2
    simp only [sub_zero, cross_neg_left]
    show - cross2 w p = 0
    linarith

end Erdos634.Draft.L32FanN
