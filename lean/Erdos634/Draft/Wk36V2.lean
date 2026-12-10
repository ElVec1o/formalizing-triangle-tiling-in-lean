import Erdos634.Draft.Wk36V1

/-!
# Wk36V2: the vertices `V_0, ..., V_{K-1}` of an equiangular polygon with geometric sides lie on a logarithmic spiral (DCG 48 (2012), Theorem 2.1 (v), step (b))

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.  This is the SECOND step of (v):
the printed statement (v) is NOT proved (named blockers in `internal working notes`).
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1 (v), p. 335: "`E` is on the halflines `h_i` for every `i = 1, ..., k-1`";
the point `E` is the centre of the spiral similarity of ratio `q` and angle `2π/M` that maps each `V_j` to `V_{j+1}`).

`spiral`: if `P : ConvPoly M` is equiangular and `s_{j+1} = q s_j` for `j + 1 < K` (`K ≤ M`), there is a point `E` with `V_j - E = q^j Rot(j · 2π/M) (V_0 - E)` for all `j < K`.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21 Erdos634.Laczkovich9z3 Erdos634.Draft.Wk35

namespace Erdos634.Draft.Wk36

section poly
variable {M : ℕ} [NeZero M]

theorem fin_zero_mk (hM : 0 < M) : (⟨0, hM⟩ : Fin M) = 0 := by
  apply Fin.ext; simp

theorem spiral_w {q c s a b : ℝ} (hq : 0 < q) (hcs : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) :
    ∃ w0 w1 : ℝ, w0 + a = q * (c * w0 - s * w1) ∧ w1 + b = q * (s * w0 + c * w1) := by
  have hΔ : 0 < q ^ 2 - 2 * q * c + 1 := by
    have : q ^ 2 - 2 * q * c + 1 = (q - c) ^ 2 + s ^ 2 := by linear_combination (-1 : ℝ) * hcs
    rw [this]; positivity
  obtain ⟨w0, hw0⟩ : ∃ w0 : ℝ, w0 = ((q * c - 1) * a + q * s * b) / (q ^ 2 - 2 * q * c + 1) := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ w1 : ℝ, w1 = (-(q * s) * a + (q * c - 1) * b) / (q ^ 2 - 2 * q * c + 1) := ⟨_, rfl⟩
  have hw0' : w0 * (q ^ 2 - 2 * q * c + 1) = (q * c - 1) * a + q * s * b := by rw [hw0]; exact div_mul_cancel₀ _ hΔ.ne'
  have hw1' : w1 * (q ^ 2 - 2 * q * c + 1) = -(q * s) * a + (q * c - 1) * b := by rw [hw1]; exact div_mul_cancel₀ _ hΔ.ne'
  refine ⟨w0, w1, ?_, ?_⟩
  · apply mul_right_cancel₀ hΔ.ne'
    linear_combination (1 - q * c) * hw0' + (q * s) * hw1' + (-a * q ^ 2) * hcs
  · apply mul_right_cancel₀ hΔ.ne'
    linear_combination (1 - q * c) * hw1' - (q * s) * hw0' + (-b * q ^ 2) * hcs

theorem spiral (P : ConvPoly M) (ha : ∀ i, P.angle i = P.angle 0) {q : ℝ} (hq : 0 < q) {K : ℕ} (hK : K ≤ M)
    (hgeo : ∀ (j : ℕ) (h : j + 1 < K), P.side ⟨j + 1, lt_of_lt_of_le h hK⟩ = q * P.side ⟨j, lt_of_le_of_lt (Nat.le_succ j) (lt_of_lt_of_le h hK)⟩) :
    ∃ e0 e1 : ℝ, ∀ (j : ℕ) (h : j < K),
      P.v ⟨j, lt_of_lt_of_le h hK⟩ 0 =
        e0 + q ^ j * (Real.cos (j * dd M) * (P.v 0 0 - e0) - Real.sin (j * dd M) * (P.v 0 1 - e1)) ∧
      P.v ⟨j, lt_of_lt_of_le h hK⟩ 1 =
        e1 + q ^ j * (Real.sin (j * dd M) * (P.v 0 0 - e0) + Real.cos (j * dd M) * (P.v 0 1 - e1)) := by
  have hM := P.three_le
  have hM0 : 0 < M := by omega
  obtain ⟨hcs, hsin⟩ := dd_cos_sin hM
  obtain ⟨u0, u1, hu, hE⟩ := edge_closed_form P ha
  have p0 := side_pos P 0
  obtain ⟨w0, w1, r0, r1⟩ := spiral_w (q := q) (c := Real.cos (dd M)) (s := Real.sin (dd M)) (a := P.side 0 * u0) (b := P.side 0 * u1) hq hcs hsin
  refine ⟨P.v 0 0 - w0, P.v 0 1 - w1, ?_⟩
  have hsides : ∀ (i : ℕ) (hi : i < K), P.side ⟨i, lt_of_lt_of_le hi hK⟩ = q ^ i * P.side 0 := by
    intro i
    induction i with
    | zero => intro hi; rw [fin_zero_mk hM0]; simp
    | succ i ihi =>
      intro hi
      rw [hgeo i hi, ihi (by omega), pow_succ]; ring
  intro j
  induction j with
  | zero =>
    intro h
    rw [fin_zero_mk hM0]
    simp only [pow_zero, Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, one_mul, sub_sub_cancel]
    constructor <;> ring
  | succ j ih =>
    intro h
    have hj : j < K := by omega
    obtain ⟨i0, i1⟩ := ih hj
    have hjM : j < M := lt_of_lt_of_le hj hK
    have hj1M : j + 1 < M := lt_of_lt_of_le h hK
    have hfin : (⟨j + 1, hj1M⟩ : Fin M) = ⟨j, hjM⟩ + 1 := fin_succ_eq hM j hj1M
    obtain ⟨e0, e1⟩ := hE ⟨j, hjM⟩
    rw [hsides j hj] at e0 e1
    have ex0 : P.v ⟨j + 1, hj1M⟩ 0 = P.v ⟨j, hjM⟩ 0 + E0 P ⟨j, hjM⟩ := by
      rw [hfin]; unfold E0; ring
    have ex1 : P.v ⟨j + 1, hj1M⟩ 1 = P.v ⟨j, hjM⟩ 1 + E1 P ⟨j, hjM⟩ := by
      rw [hfin]; unfold E1; ring
    have ea : Real.cos (((j + 1 : ℕ) : ℝ) * dd M) = Real.cos (j * dd M) * Real.cos (dd M) - Real.sin (j * dd M) * Real.sin (dd M) := by
      push_cast; rw [add_mul, one_mul, Real.cos_add]
    have eb : Real.sin (((j + 1 : ℕ) : ℝ) * dd M) = Real.sin (j * dd M) * Real.cos (dd M) + Real.cos (j * dd M) * Real.sin (dd M) := by
      push_cast; rw [add_mul, one_mul, Real.sin_add]
    simp only [sub_sub_cancel] at i0 i1 ⊢
    simp only [Fin.val_mk] at e0 e1
    rw [ex0, ex1, e0, e1, i0, i1, ea, eb]
    constructor
    · linear_combination (q ^ j * Real.cos (j * dd M)) * r0 - (q ^ j * Real.sin (j * dd M)) * r1
    · linear_combination (q ^ j * Real.sin (j * dd M)) * r0 + (q ^ j * Real.cos (j * dd M)) * r1

end poly

end Erdos634.Draft.Wk36

#print axioms Erdos634.Draft.Wk36.spiral
