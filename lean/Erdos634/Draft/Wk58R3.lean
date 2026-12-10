import Erdos634.Draft.Wk58R2

/-!
# Wk58R3: vector form of the spiral data of a polygon; `W` lies on the side `V_{k-1} V_k` (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335: "there is a point `W` on the side `V_{k-1} V_k` such that `V_{k-1} W = q^{k-1} a_1`").

`SpData`: the output of `poly_spiral_data` as a structure.  With `rotu theta = rot(theta) (u0, u1)`:
* `Z_step`: `Z_{j+1} - Z_j = (q^j s_0) rotu(j d)`;  `edge_vec`: the `j`-th edge is `s_j rotu(j d)`;
* `V_k_eq`: `V_k = Z_{k-1} + s_{k-1} rotu((k-1) d)` and `Z_k = Z_{k-1} + (q^{k-1} s_0) rotu((k-1) d)`: the point `W = Z_k` is on the side `V_{k-1} V_k`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36 Erdos634.Draft.Wk35 Erdos634.Laczkovich9z3

namespace Erdos634.Draft.Wk58

/-- the unit vector `(u0, u1)` rotated by `theta`. -/
noncomputable def rotu (u0 u1 θ : ℝ) : Plane := mkPt (Real.cos θ * u0 - Real.sin θ * u1) (Real.sin θ * u0 + Real.cos θ * u1)

structure SpData {M k : ℕ} [NeZero M] (hM : M = 2 * k) (hk : 2 ≤ k) (P : ConvPoly M) (q : ℝ) where
  E : Plane
  x : ℝ
  y : ℝ
  u0 : ℝ
  u1 : ℝ
  hxy : 0 < x ^ 2 + y ^ 2
  hu : u0 ^ 2 + u1 ^ 2 = 1
  ha0 : zX q (Real.pi / k) x y 1 - x = P.side ⟨0, by omega⟩ * u0
  ha1 : zY q (Real.pi / k) x y 1 - y = P.side ⟨0, by omega⟩ * u1
  hV : ∀ (j : ℕ) (h : j < k), P.v ⟨j, by omega⟩ = Zp E q (Real.pi / k) x y j
  hE : ∀ (j : ℕ) (h : j < M), E0 P ⟨j, h⟩ = P.side ⟨j, h⟩ * (Real.cos (j * (Real.pi / k)) * u0 - Real.sin (j * (Real.pi / k)) * u1) ∧
        E1 P ⟨j, h⟩ = P.side ⟨j, h⟩ * (Real.sin (j * (Real.pi / k)) * u0 + Real.cos (j * (Real.pi / k)) * u1)

namespace SpData
variable {M k : ℕ} [NeZero M] {hM : M = 2 * k} {hk : 2 ≤ k} {P : ConvPoly M} {q : ℝ} (D : SpData hM hk P q)

theorem Z_step (j : ℕ) :
    Zp D.E q (Real.pi / k) D.x D.y (j + 1) - Zp D.E q (Real.pi / k) D.x D.y j =
      (q ^ j * P.side ⟨0, by omega⟩) • rotu D.u0 D.u1 (j * (Real.pi / k)) := by
  have hz0 := FanData.zX_succ_diff q (Real.pi / k) D.x D.y j
  have hz1 := FanData.zY_succ_diff q (Real.pi / k) D.x D.y j
  have e0 : zX q (Real.pi / k) D.x D.y 0 = D.x := by simp [zX]
  have e1 : zY q (Real.pi / k) D.x D.y 0 = D.y := by simp [zY]
  have a0 : zX q (Real.pi / k) D.x D.y 1 - zX q (Real.pi / k) D.x D.y 0 = P.side ⟨0, by omega⟩ * D.u0 := by rw [e0]; exact D.ha0
  have a1 : zY q (Real.pi / k) D.x D.y 1 - zY q (Real.pi / k) D.x D.y 0 = P.side ⟨0, by omega⟩ * D.u1 := by rw [e1]; exact D.ha1
  rw [a0, a1] at hz0 hz1
  ext i; fin_cases i
  · simp only [Zp, rotu, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, Fin.zero_eta]
    linarith [hz0]
  · simp only [Zp, rotu, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one, Fin.mk_one]
    linarith [hz1]

theorem edge_vec (j : ℕ) (h : j < M) :
    P.v (⟨j, h⟩ + 1) - P.v ⟨j, h⟩ = P.side ⟨j, h⟩ • rotu D.u0 D.u1 (j * (Real.pi / k)) := by
  obtain ⟨e0, e1⟩ := D.hE j h
  ext i; fin_cases i
  · simp only [rotu, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, Fin.zero_eta]
    unfold E0 at e0
    linarith [e0]
  · simp only [rotu, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mkPt_one, Fin.mk_one]
    unfold E1 at e1
    linarith [e1]

/-- `V_k = Z_{k-1} + s_{k-1} rotu((k-1) d)`. -/
theorem V_k_eq (hk1 : 1 ≤ k) :
    P.v ⟨k, by omega⟩ = P.v ⟨k - 1, by omega⟩ + P.side ⟨k - 1, by omega⟩ • rotu D.u0 D.u1 (((k - 1 : ℕ) : ℝ) * (Real.pi / k)) := by
  have hM3 : 3 ≤ M := P.three_le
  have hfin : (⟨k - 1 + 1, by omega⟩ : Fin M) = ⟨k - 1, by omega⟩ + 1 := fin_succ_eq hM3 (k - 1) (by omega)
  have e := D.edge_vec (k - 1) (by omega)
  rw [← hfin] at e
  have hk' : k - 1 + 1 = k := by omega
  have : (⟨k - 1 + 1, by omega⟩ : Fin M) = ⟨k, by omega⟩ := Fin.ext hk'
  rw [this] at e
  rw [← e]; abel

end SpData

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.SpData.Z_step
#print axioms Erdos634.Draft.Wk58.SpData.edge_vec
#print axioms Erdos634.Draft.Wk58.SpData.V_k_eq
