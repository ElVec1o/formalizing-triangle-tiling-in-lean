import Erdos634.Draft.Wk50G

/-!
# Wk50G2: the trapezoid `T_j` as a strictly convex quadrilateral (DCG 19 Lemma 7, atom R4a, continued)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
`fpt V u x y = V + x u + y vv u`; `quadConv` builds a `ConvPoly 4` from coordinates; `trapQ r` is `P_r, P_{r+1}, W_{r+1}, X_r` (`r` real, the strip uses `r = j`);
`trapQ_zig`: its vertices are `zX`, `zW` and `P_j`.  `windP_trap_one` / `windP_trap_zero`: `windP` of the trapezoid loop is `1` strictly inside and `0` outside the carrier.
-/

namespace Erdos634.Draft.Wk50

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

/-- the point with frame coordinates `(x, y)` -/
noncomputable def fpt (V u : Plane) (x y : ℝ) : Plane := V + x • u + y • vv u

theorem cross2_fpt {u : Plane} (hu : ‖u‖ = 1) (V : Plane) (x1 y1 x2 y2 x3 y3 : ℝ) :
    cross2 (fpt V u x2 y2 - fpt V u x1 y1) (fpt V u x3 y3 - fpt V u x1 y1) = (y2 - y1) * (x3 - x1) - (x2 - x1) * (y3 - y1) := by
  have e1 : fpt V u x2 y2 - fpt V u x1 y1 = (x2 - x1) • u + (y2 - y1) • vv u := by unfold fpt; module
  have e2 : fpt V u x3 y3 - fpt V u x1 y1 = (x3 - x1) • u + (y3 - y1) • vv u := by unfold fpt; module
  rw [e1, e2]
  show crs _ _ = _
  rw [crs_comb hu]

/-- a strictly convex quadrilateral from frame coordinates -/
noncomputable def quadConv {u : Plane} (hu : ‖u‖ = 1) (V : Plane) (px py : Fin 4 → ℝ)
    (h : ∀ i j : Fin 4, j ≠ i → j ≠ i + 1 →
      0 < (py (i + 1) - py i) * (px j - px i) - (px (i + 1) - px i) * (py j - py i)) : ConvPoly 4 where
  v := fun i => fpt V u (px i) (py i)
  three_le := by norm_num
  left := fun i j h1 h2 => by
    show 0 < cross2 (fpt V u (px (i + 1)) (py (i + 1)) - fpt V u (px i) (py i)) (fpt V u (px j) (py j) - fpt V u (px i) (py i))
    rw [cross2_fpt hu]
    exact h i j h1 h2

/-- the coordinates of the trapezoid `P_r, P_{r+1}, W_{r+1}, X_r` -/
noncomputable def trapX (ℓ γ r : ℝ) : Fin 4 → ℝ :=
  ![r * ℓ * Real.cos γ, (r + 1) * ℓ * Real.cos γ, (r + 1) * ℓ * Real.cos γ + bq ℓ γ - 2 * ℓ * Real.cos γ, r * ℓ * Real.cos γ + bq ℓ γ]

noncomputable def trapY (ℓ γ r : ℝ) : Fin 4 → ℝ :=
  ![r * ℓ * Real.sin γ, (r + 1) * ℓ * Real.sin γ, (r + 1) * ℓ * Real.sin γ, r * ℓ * Real.sin γ]

theorem trap_left {ℓ γ : ℝ} (hℓ : 0 < ℓ) (hγ0 : 0 < γ) (hγ1 : γ < Real.pi) (r : ℝ) :
    ∀ i j : Fin 4, j ≠ i → j ≠ i + 1 →
      0 < (trapY ℓ γ r (i + 1) - trapY ℓ γ r i) * (trapX ℓ γ r j - trapX ℓ γ r i) -
        (trapX ℓ γ r (i + 1) - trapX ℓ γ r i) * (trapY ℓ γ r j - trapY ℓ γ r i) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hγ0 hγ1
  have hB := bq_pos hℓ hγ0 hγ1
  have ht := short_pos hℓ hγ0 hγ1
  have hls : 0 < ℓ * Real.sin γ := mul_pos hℓ hs
  have hts : 0 < bq ℓ γ - 2 * ℓ * Real.cos γ := lt_of_lt_of_le hls ht
  have p1 : 0 < ℓ * Real.sin γ * bq ℓ γ := mul_pos hls hB
  have p2 : 0 < ℓ * Real.sin γ * (bq ℓ γ - 2 * ℓ * Real.cos γ) := mul_pos hls hts
  intro i j h1 h2
  fin_cases i <;> fin_cases j <;> simp [trapX, trapY] at h1 h2 ⊢ <;> nlinarith [p1, p2]

/-- the trapezoid `T_r` as a strictly convex polygon -/
noncomputable def trapQ {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {ℓ γ : ℝ} (hℓ : 0 < ℓ) (hγ0 : 0 < γ) (hγ1 : γ < Real.pi) (r : ℝ) : ConvPoly 4 :=
  quadConv hu V (trapX ℓ γ r) (trapY ℓ γ r) (trap_left hℓ hγ0 hγ1 r)

/-- the vertices of `trapQ` for `r = j` are `P_j`, `P_{j+1}`, `W_{j+1}`, `X_j` -/
theorem trapQ_zig {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {ℓ γ : ℝ} (hℓ : 0 < ℓ) (hγ0 : 0 < γ) (hγ1 : γ < Real.pi) (j : ℕ) :
    (trapQ hu V hℓ hγ0 hγ1 (j : ℝ)).v 2 = zW V u ℓ γ (j + 1) ∧ (trapQ hu V hℓ hγ0 hγ1 (j : ℝ)).v 3 = zX V u ℓ γ j := by
  constructor
  · show fpt V u (trapX ℓ γ j 2) (trapY ℓ γ j 2) = _
    unfold fpt zW trapX trapY; simp
  · show fpt V u (trapX ℓ γ j 3) (trapY ℓ γ j 3) = _
    unfold fpt zX trapX trapY; simp

theorem windP_trap_one {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {ℓ γ : ℝ} (hℓ : 0 < ℓ) (hγ0 : 0 < γ) (hγ1 : γ < Real.pi) (r : ℝ) {z : Plane}
    (hz : ∀ i, 0 < oriP ((trapQ hu V hℓ hγ0 hγ1 r).v i) ((trapQ hu V hℓ hγ0 hγ1 r).v (i + 1)) z) :
    windP (trapQ hu V hℓ hγ0 hγ1 r).v z = 1 :=
  windP_conv_one (trapQ hu V hℓ hγ0 hγ1 r) hz

theorem windP_trap_zero {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {ℓ γ : ℝ} (hℓ : 0 < ℓ) (hγ0 : 0 < γ) (hγ1 : γ < Real.pi) (r : ℝ) {z : Plane}
    (hz : z ∉ (trapQ hu V hℓ hγ0 hγ1 r).carrier) :
    windP (trapQ hu V hℓ hγ0 hγ1 r).v z = 0 :=
  Erdos634.Draft.Wk45B.windP_out (trapQ hu V hℓ hγ0 hγ1 r) z hz

end Erdos634.Draft.Wk50
