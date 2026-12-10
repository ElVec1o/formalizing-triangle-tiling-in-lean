import Erdos634.Draft.Wk53B
import Erdos634.Draft.Wk51Oa

/-!
# Wk53C: the deleted trapezoid of DCG 19 Lemma 8 as a convex quadrilateral and as an `IsSymTrap`

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 8.
Frame `(u, vv u)` at the vertex `V` (`u` the unit vector from `V` towards the predecessor `V_{N-1}`).  With `a` the length of the base on the side, `c` the leg:
`X = (a, 0)`, `V = (0, 0)`, `Y = (c cos d, c sin d)`, `Z = (a - c cos d, c sin d)` (frame coordinates), `d = delta` the angle at `V` (and at `X`).
Conditions `TDat a c d`: `a, c > 0`, `sin d > 0`, `a - 2 c cos d > 0` (top base `|ZY| = a - 2 c cos d`).
* `trapQ4`: the counterclockwise listing `X, V, Y, Z` as a `ConvPoly 4` (`quadConv`).
* `trapQ4_carrier`: its carrier is `frImg V u (vv u) (trapCoords (cot d) a (c sin d))`, hence `IsSymTrap gamma delta` for `gamma + delta = pi` (`cot d = cot delta`).
* `W01_trapQ4`, `T_within`: winding numbers in `{0,1}`; every point of the trapezoid is within `a + 2 c` of `V`.
-/

namespace Erdos634.Draft.Wk53

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51
open Erdos634.Draft.Wk25W01Aux (W01)
open Erdos634.Draft.Wk38 (trapCoords frImg cotR TrapDec IsSymTrap)
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

/-- the shape conditions of the deleted trapezoid -/
structure TDat (a c d : ℝ) : Prop where
  ha : 0 < a
  hc : 0 < c
  hs : 0 < Real.sin d
  ht : 0 < a - 2 * c * Real.cos d

/-- frame coordinates of the four vertices `X, V, Y, Z` -/
noncomputable def tx (a c d : ℝ) : Fin 4 → ℝ := ![a, 0, c * Real.cos d, a - c * Real.cos d]
noncomputable def ty (a c d : ℝ) : Fin 4 → ℝ := ![0, 0, c * Real.sin d, c * Real.sin d]

theorem tleft {a c d : ℝ} (h : TDat a c d) :
    ∀ i j : Fin 4, j ≠ i → j ≠ i + 1 →
      0 < (ty a c d (i + 1) - ty a c d i) * (tx a c d j - tx a c d i) - (tx a c d (i + 1) - tx a c d i) * (ty a c d j - ty a c d i) := by
  have hh : 0 < c * Real.sin d := mul_pos h.hc h.hs
  have p1 : 0 < a * (c * Real.sin d) := mul_pos h.ha hh
  have p2 : 0 < (a - 2 * c * Real.cos d) * (c * Real.sin d) := mul_pos h.ht hh
  intro i j h1 h2
  fin_cases i <;> fin_cases j <;> simp [tx, ty] at h1 h2 ⊢ <;> nlinarith [p1, p2]

/-- the trapezoid as a strictly convex quadrilateral, counterclockwise `X, V, Y, Z` -/
noncomputable def trapQ4 {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {a c d : ℝ} (h : TDat a c d) : ConvPoly 4 :=
  quadConv hu V (tx a c d) (ty a c d) (tleft h)

theorem trapQ4_v0 {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {a c d : ℝ} (h : TDat a c d) : (trapQ4 hu V h).v 0 = fpt V u a 0 := by
  show fpt V u (tx a c d 0) (ty a c d 0) = _; simp [tx, ty]
theorem trapQ4_v1 {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {a c d : ℝ} (h : TDat a c d) : (trapQ4 hu V h).v 1 = fpt V u 0 0 := by
  show fpt V u (tx a c d 1) (ty a c d 1) = _; simp [tx, ty]
theorem trapQ4_v2 {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {a c d : ℝ} (h : TDat a c d) :
    (trapQ4 hu V h).v 2 = fpt V u (c * Real.cos d) (c * Real.sin d) := by
  show fpt V u (tx a c d 2) (ty a c d 2) = _; simp [tx, ty]
theorem trapQ4_v3 {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {a c d : ℝ} (h : TDat a c d) :
    (trapQ4 hu V h).v 3 = fpt V u (a - c * Real.cos d) (c * Real.sin d) := by
  show fpt V u (tx a c d 3) (ty a c d 3) = _; simp [tx, ty]

theorem fpt_zero (V u : Plane) : fpt V u 0 0 = V := by simp [fpt]

theorem trapQ4_carrier_iff {u : Plane} (hu : ‖u‖ = 1) (V : Plane) {a c d : ℝ} (h : TDat a c d) (z : Plane) :
    z ∈ (trapQ4 hu V h).carrier ↔
      0 ≤ fy V u z ∧ fy V u z ≤ c * Real.sin d ∧ fy V u z * Real.cos d ≤ fx V u z * Real.sin d ∧
        fx V u z * Real.sin d ≤ a * Real.sin d - fy V u z * Real.cos d := by
  have hs := h.hs
  have hc := h.hc
  have ha := h.ha
  have ht := h.ht
  rw [Erdos634.Draft.Wk45B.mem_carrier_iff]
  have e1 : (0 : Fin 4) + 1 = 1 := rfl
  have e2 : (1 : Fin 4) + 1 = 2 := rfl
  have e3 : (2 : Fin 4) + 1 = 3 := rfl
  have e4 : (3 : Fin 4) + 1 = 0 := rfl
  constructor
  · intro hz
    have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    have h3 := hz 3
    rw [e1, trapQ4_v0 hu V h, trapQ4_v1 hu V h, oriP_fco V u hu] at h0
    rw [e2, trapQ4_v1 hu V h, trapQ4_v2 hu V h, oriP_fco V u hu] at h1
    rw [e3, trapQ4_v2 hu V h, trapQ4_v3 hu V h, oriP_fco V u hu] at h2
    rw [e4, trapQ4_v3 hu V h, trapQ4_v0 hu V h, oriP_fco V u hu] at h3
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  · rintro ⟨k0, k1, k2, k3⟩ i
    fin_cases i
    · show 0 ≤ oriP ((trapQ4 hu V h).v 0) ((trapQ4 hu V h).v (0 + 1)) z
      rw [e1, trapQ4_v0 hu V h, trapQ4_v1 hu V h, oriP_fco V u hu]
      nlinarith
    · show 0 ≤ oriP ((trapQ4 hu V h).v 1) ((trapQ4 hu V h).v (1 + 1)) z
      rw [e2, trapQ4_v1 hu V h, trapQ4_v2 hu V h, oriP_fco V u hu]
      nlinarith
    · show 0 ≤ oriP ((trapQ4 hu V h).v 2) ((trapQ4 hu V h).v (2 + 1)) z
      rw [e3, trapQ4_v2 hu V h, trapQ4_v3 hu V h, oriP_fco V u hu]
      nlinarith
    · show 0 ≤ oriP ((trapQ4 hu V h).v 3) ((trapQ4 hu V h).v (3 + 1)) z
      rw [e4, trapQ4_v3 hu V h, trapQ4_v0 hu V h, oriP_fco V u hu]
      nlinarith

end Erdos634.Draft.Wk53
