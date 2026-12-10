import Erdos634.Draft.Wk58P2
import Erdos634.Draft.Wk58Q
import Erdos634.Draft.Wk36V2
import Erdos634.Draft.LaczFormal9l

/-!
# Wk58R: the vertices `V_0, ..., V_{k-1}` of the polygon lie on the spiral `Z_j`; the edges are `s_j rot(j d) u` (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335: "Repeating this argument we find that `E` is on the halflines `h_i` for every `i = 1, ..., k-1`");
the existence of the spiral centre follows `Wk36V2.spiral` (whose hypothesis is off by one for the last vertex: it needs `s_{K-1} = q s_{K-2}` to place `V_{K-1}`, here `K = k` and only
`s_1, ..., s_{k-2}` are given; the induction is redone below for `j <= k - 1`).

`poly_spiral_data`: for an equiangular `P : ConvPoly M`, `M = 2k`, `k >= 2`, with `s_{j+1} = q s_j` for `j + 2 < k`: a point `E`, `(x, y) = V_0 - E`, a unit vector `(u0, u1)` with
`Z_1 - Z_0 = s_0 u`, `V_j = Z_j` for `j < k`, and the closed form of every edge.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36 Erdos634.Draft.Wk35 Erdos634.Laczkovich9z3

namespace Erdos634.Draft.Wk58

theorem dd_eq {M k : ℕ} (hM : M = 2 * k) (hk : 1 ≤ k) : dd M = Real.pi / k := by
  unfold dd
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [hM]; push_cast; field_simp

theorem poly_spiral_data {M k : ℕ} [NeZero M] (hM : M = 2 * k) (hk : 2 ≤ k) (P : ConvPoly M)
    (ha : ∀ i, P.angle i = P.angle 0) {q : ℝ} (hq : 0 < q)
    (hgeo : ∀ (j : ℕ) (h : j + 2 < k), P.side ⟨j + 1, by omega⟩ = q * P.side ⟨j, by omega⟩) :
    ∃ (E : Plane) (x y u0 u1 : ℝ), 0 < x ^ 2 + y ^ 2 ∧ u0 ^ 2 + u1 ^ 2 = 1 ∧
      zX q (Real.pi / k) x y 1 - x = P.side ⟨0, by omega⟩ * u0 ∧ zY q (Real.pi / k) x y 1 - y = P.side ⟨0, by omega⟩ * u1 ∧
      (∀ (j : ℕ) (h : j < k), P.v ⟨j, by omega⟩ = Zp E q (Real.pi / k) x y j) ∧
      (∀ (j : ℕ) (h : j < M), E0 P ⟨j, h⟩ = P.side ⟨j, h⟩ * (Real.cos (j * (Real.pi / k)) * u0 - Real.sin (j * (Real.pi / k)) * u1) ∧
        E1 P ⟨j, h⟩ = P.side ⟨j, h⟩ * (Real.sin (j * (Real.pi / k)) * u0 + Real.cos (j * (Real.pi / k)) * u1)) := by
  have hM3 : 3 ≤ M := P.three_le
  have hd : dd M = Real.pi / k := dd_eq hM (by omega)
  obtain ⟨u0, u1, hu, hE⟩ := edge_closed_form P ha
  obtain ⟨hcs, hsin⟩ := dd_cos_sin hM3
  rw [hd] at hcs hsin
  set d : ℝ := Real.pi / k with hdd
  have hE' : ∀ (j : ℕ) (h : j < M), E0 P ⟨j, h⟩ = P.side ⟨j, h⟩ * (Real.cos (j * d) * u0 - Real.sin (j * d) * u1) ∧
      E1 P ⟨j, h⟩ = P.side ⟨j, h⟩ * (Real.sin (j * d) * u0 + Real.cos (j * d) * u1) := by
    intro j h
    have := hE ⟨j, h⟩
    rw [hd] at this
    simpa using this
  have hs0 := side_pos P ⟨0, by omega⟩
  obtain ⟨w0, w1, r0, r1⟩ := spiral_w (q := q) (c := Real.cos d) (s := Real.sin d) (a := P.side ⟨0, by omega⟩ * u0)
    (b := P.side ⟨0, by omega⟩ * u1) hq hcs hsin
  have hxy : 0 < w0 ^ 2 + w1 ^ 2 := by
    by_contra hcon
    push Not at hcon
    have h0 : w0 = 0 := by nlinarith [sq_nonneg w0, sq_nonneg w1]
    have h1 : w1 = 0 := by nlinarith [sq_nonneg w0, sq_nonneg w1]
    rw [h0, h1] at r0 r1
    have a0 : P.side ⟨0, by omega⟩ * u0 = 0 := by linarith
    have a1 : P.side ⟨0, by omega⟩ * u1 = 0 := by linarith
    have : u0 = 0 := by rcases mul_eq_zero.mp a0 with h | h; exact absurd h hs0.ne'; exact h
    have : u1 = 0 := by rcases mul_eq_zero.mp a1 with h | h; exact absurd h hs0.ne'; exact h
    nlinarith
  have hside : ∀ (j : ℕ) (hj : j + 1 < k), P.side ⟨j, by omega⟩ = q ^ j * P.side ⟨0, by omega⟩ := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := hgeo j (by omega)
      rw [h1, ih (by omega)]; ring
  refine ⟨mkPt (P.v ⟨0, by omega⟩ 0 - w0) (P.v ⟨0, by omega⟩ 1 - w1), w0, w1, u0, u1, hxy, hu, ?_, ?_, ?_, hE'⟩
  · unfold zX
    simp only [Nat.cast_one, one_mul, pow_one]
    linarith
  · unfold zY
    simp only [Nat.cast_one, one_mul, pow_one]
    linarith
  · intro j
    induction j with
    | zero =>
      intro _
      ext i; fin_cases i
      · simp [Zp, zX, mkPt_zero]
      · simp [Zp, zY, mkPt_one]
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have hjM : j + 1 < M := by omega
      have hfin : (⟨j + 1, hjM⟩ : Fin M) = ⟨j, by omega⟩ + 1 := fin_succ_eq hM3 j hjM
      obtain ⟨e0, e1⟩ := hE' j (by omega)
      rw [hside j hj] at e0 e1
      have hz0 := FanData.zX_succ_diff q d w0 w1 j
      have hz1 := FanData.zY_succ_diff q d w0 w1 j
      have ha0 : zX q d w0 w1 1 - zX q d w0 w1 0 = P.side ⟨0, by omega⟩ * u0 := by
        have : zX q d w0 w1 0 = w0 := by simp [zX]
        unfold zX at this ⊢
        simp only [Nat.cast_one, one_mul, pow_one] at this ⊢
        linarith
      have ha1 : zY q d w0 w1 1 - zY q d w0 w1 0 = P.side ⟨0, by omega⟩ * u1 := by
        have : zY q d w0 w1 0 = w1 := by simp [zY]
        unfold zY at this ⊢
        simp only [Nat.cast_one, one_mul, pow_one] at this ⊢
        linarith
      rw [ha0, ha1] at hz0 hz1
      ext i; fin_cases i
      · show P.v ⟨j + 1, by omega⟩ 0 = (mkPt (P.v ⟨0, by omega⟩ 0 - w0) (P.v ⟨0, by omega⟩ 1 - w1) 0) + zX q d w0 w1 (j + 1)
        have : P.v ⟨j + 1, hjM⟩ 0 = P.v ⟨j, by omega⟩ 0 + E0 P ⟨j, by omega⟩ := by
          rw [hfin]; unfold E0; ring
        rw [show (⟨j + 1, by omega⟩ : Fin M) = ⟨j + 1, hjM⟩ from rfl, this, e0]
        have ih0 := congrArg (fun z : Plane => z 0) ih'
        simp only [Zp, mkPt_zero] at ih0 ⊢
        rw [ih0]
        have : zX q d w0 w1 (j + 1) = zX q d w0 w1 j + q ^ j * (Real.cos (j * d) * (P.side ⟨0, by omega⟩ * u0) - Real.sin (j * d) * (P.side ⟨0, by omega⟩ * u1)) := by
          linarith [hz0]
        rw [this]; ring
      · show P.v ⟨j + 1, by omega⟩ 1 = (mkPt (P.v ⟨0, by omega⟩ 0 - w0) (P.v ⟨0, by omega⟩ 1 - w1) 1) + zY q d w0 w1 (j + 1)
        have : P.v ⟨j + 1, hjM⟩ 1 = P.v ⟨j, by omega⟩ 1 + E1 P ⟨j, by omega⟩ := by
          rw [hfin]; unfold E1; ring
        rw [show (⟨j + 1, by omega⟩ : Fin M) = ⟨j + 1, hjM⟩ from rfl, this, e1]
        have ih1 := congrArg (fun z : Plane => z 1) ih'
        simp only [Zp, mkPt_one] at ih1 ⊢
        rw [ih1]
        have : zY q d w0 w1 (j + 1) = zY q d w0 w1 j + q ^ j * (Real.sin (j * d) * (P.side ⟨0, by omega⟩ * u0) + Real.cos (j * d) * (P.side ⟨0, by omega⟩ * u1)) := by
          linarith [hz1]
        rw [this]; ring

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.poly_spiral_data
