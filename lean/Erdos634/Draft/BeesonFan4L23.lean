import Erdos634.Draft.BeesonFan4L21

/-!
# VertexFan 4, part 4: Beeson (1206.2229 v4) Lemma 23, the sign table of `Phi1, Phi2` on the sides of the target

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 23, Definition 6), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed Lemma 23: traverse `ABC` counterclockwise, normalise `Phi_i = +1` on `AB`; then the signs of `Phi1`, `Phi2` on `AB, BC, CA` are as in the
five-row table.  Here `A, B, C = pts 0, pts 1, pts 2` of a `Tri` `P`, the sides are `leftUnit 0, 1, 2`, and the code is `mkCode` with base direction
the side `AB` (so `Phi1 = Phi2 = +1` on `AB` by construction).

* `side_vals`: from the real relations `pi - angle_B = mB delta + eB pi (mod 2 pi)`, `pi - angle_C = mC delta + eC pi (mod 2 pi)` (the exterior
  angles as lattice coordinates, printed "the turn at `B` has coordinates ...") the values on the three sides.  ORIENTATION: the same values hold
  for both orientations of `P` (`det > 0`: codes `(mB, eB)`, `(mB+mC, eB+eC)`; `det < 0`: the negatives, and `sg` is even), so the printed
  table needs no "counterclockwise" labelling hypothesis; this removes an unstated WLOG of the printed statement (see PRINTED_ISSUES).
* `lemma23_row1 .. lemma23_row5`: the five rows of the printed table, from `3 alpha + 2 beta = pi`, `delta = alpha + beta`, `Inj delta` and the angles
  of `P` at `B` and `C` (the angle at `A` is then `pi` minus them).
-/

open Erdos634.Geometry Erdos634.Draft.BeesonMap29a Erdos634.BeesonCol6

namespace Erdos634.BeesonFan4

theorem coe_rel {δ θ : ℝ} {m e k : ℤ} (h : Real.pi - θ = m * δ + e * Real.pi + 2 * Real.pi * k) :
    ((Real.pi - θ : ℝ) : Real.Angle) = m • ((δ : ℝ) : Real.Angle) + e • ((Real.pi : ℝ) : Real.Angle) := by
  rw [← Real.Angle.coe_zsmul, ← Real.Angle.coe_zsmul, ← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact ⟨k, by simp only [zsmul_eq_mul]; linarith⟩

theorem phi_vals {δ : ℝ} (hinj : Inj δ) {b0 : Real.Angle} {u : Dir} {n e : ℤ}
    (h : u.angle - b0 = n • ((δ : ℝ) : Real.Angle) + e • ((Real.pi : ℝ) : Real.Angle)) :
    (mkCode b0 δ hinj).Phi1 u = (sg e : ℝ) ∧ (mkCode b0 δ hinj).Phi2 u = (sg (n + e) : ℝ) := by
  obtain ⟨hn, he⟩ := mkCode_spec hinj h
  constructor
  · simp [DirCode.Phi1, phi1, he, sg_mod2]
  · simp [DirCode.Phi2, phi2, hn, he, sg_add_mod2]

theorem side_vals {δ : ℝ} (hinj : Inj δ) (P : Erdos634.Geometry.Tri) (mB eB mC eC kB kC : ℤ)
    (hB : Real.pi - P.angleAt 1 = mB * δ + eB * Real.pi + 2 * Real.pi * kB)
    (hC : Real.pi - P.angleAt 2 = mC * δ + eC * Real.pi + 2 * Real.pi * kC) :
    ∃ c : DirCode, c.Phi1 (P.leftUnit 0) = 1 ∧ c.Phi2 (P.leftUnit 0) = 1 ∧
      c.Phi1 (P.leftUnit 1) = (sg eB : ℝ) ∧ c.Phi2 (P.leftUnit 1) = (sg (mB + eB) : ℝ) ∧
      c.Phi1 (P.leftUnit 2) = (sg (eB + eC) : ℝ) ∧ c.Phi2 (P.leftUnit 2) = (sg (mB + mC + (eB + eC)) : ℝ) := by
  have hB' := coe_rel hB
  have hC' := coe_rel hC
  refine ⟨mkCode (P.leftUnit 0).angle δ hinj, ?_⟩
  have r0 : (P.leftUnit 0).angle - (P.leftUnit 0).angle
      = (0 : ℤ) • ((δ : ℝ) : Real.Angle) + (0 : ℤ) • ((Real.pi : ℝ) : Real.Angle) := by simp
  obtain ⟨a0, b0⟩ := phi_vals hinj r0
  simp [sg] at a0 b0
  rcases P.det_pos_or_neg with hp | hn
  · have t1 : (P.leftUnit 1).angle = (P.leftUnit 0).angle + ((Real.pi - P.angleAt 1 : ℝ) : Real.Angle) :=
      P.leftUnit_turn_of_pos hp 0
    have t2 : (P.leftUnit 2).angle = (P.leftUnit 1).angle + ((Real.pi - P.angleAt 2 : ℝ) : Real.Angle) :=
      P.leftUnit_turn_of_pos hp 1
    have r1 : (P.leftUnit 1).angle - (P.leftUnit 0).angle
        = mB • ((δ : ℝ) : Real.Angle) + eB • ((Real.pi : ℝ) : Real.Angle) := by
      rw [t1, hB', add_sub_cancel_left]
    have r2 : (P.leftUnit 2).angle - (P.leftUnit 0).angle
        = (mB + mC) • ((δ : ℝ) : Real.Angle) + (eB + eC) • ((Real.pi : ℝ) : Real.Angle) := by
      rw [t2, add_sub_right_comm, r1, hC', add_smul, add_smul]; abel
    obtain ⟨a1, b1⟩ := phi_vals hinj r1
    obtain ⟨a2, b2⟩ := phi_vals hinj r2
    exact ⟨a0, b0, a1, b1, a2, b2⟩
  · have e1 := eq_sub_of_add_eq (P.leftUnit_turn_of_neg hn 0).symm
    have e2 := eq_sub_of_add_eq (P.leftUnit_turn_of_neg hn 1).symm
    have e1' : (P.leftUnit 1).angle = (P.leftUnit 0).angle - ((Real.pi - P.angleAt 1 : ℝ) : Real.Angle) := e1
    have e2' : (P.leftUnit 2).angle = (P.leftUnit 1).angle - ((Real.pi - P.angleAt 2 : ℝ) : Real.Angle) := e2
    have r1 : (P.leftUnit 1).angle - (P.leftUnit 0).angle
        = (-mB) • ((δ : ℝ) : Real.Angle) + (-eB) • ((Real.pi : ℝ) : Real.Angle) := by
      rw [e1', hB', sub_sub_cancel_left, neg_smul, neg_smul]; abel
    have r2 : (P.leftUnit 2).angle - (P.leftUnit 0).angle
        = (-(mB + mC)) • ((δ : ℝ) : Real.Angle) + (-(eB + eC)) • ((Real.pi : ℝ) : Real.Angle) := by
      rw [e2', sub_right_comm, r1, hC']
      simp only [neg_smul, add_smul, neg_add]; abel
    obtain ⟨a1, b1⟩ := phi_vals hinj r1
    obtain ⟨a2, b2⟩ := phi_vals hinj r2
    refine ⟨a0, b0, ?_, ?_, ?_, ?_⟩
    · rw [a1, sg_neg]
    · rw [b1, ← neg_add, sg_neg]
    · rw [a2, sg_neg]
    · rw [b2, show -(mB + mC) + -(eB + eC) = -(mB + mC + (eB + eC)) by ring, sg_neg]

section rows
variable {α β δ : ℝ}

/-- Row 1: angles `(2 alpha, beta, alpha + beta)`: `Phi1 = (+,+,-)`, `Phi2 = (+,-,-)`. -/
theorem lemma23_row1 (hrel : 3 * α + 2 * β = Real.pi) (hδ : δ = α + β) (hinj : Inj δ) (P : Erdos634.Geometry.Tri) (hB : P.angleAt 1 = β) (hC : P.angleAt 2 = α + β) :
    ∃ c : DirCode, c.Phi1 (P.leftUnit 0) = 1 ∧ c.Phi1 (P.leftUnit 1) = 1 ∧ c.Phi1 (P.leftUnit 2) = -1 ∧
      c.Phi2 (P.leftUnit 0) = 1 ∧ c.Phi2 (P.leftUnit 1) = -1 ∧ c.Phi2 (P.leftUnit 2) = -1 := by
  obtain ⟨c, a0, b0, a1, b1, a2, b2⟩ := side_vals hinj P (-3) 0 (-1) 1 1 0
    (by rw [hB, hδ]; push_cast; linarith) (by rw [hC, hδ]; push_cast; linarith)
  refine ⟨c, a0, ?_, ?_, b0, ?_, ?_⟩
  · rw [a1]; norm_num [sg]
  · rw [a2]; norm_num [sg]
  · rw [b1]; norm_num [sg]
  · rw [b2]; norm_num [sg]

/-- Row 2: angles `(beta, 3 alpha, beta)`: `Phi1 = (+,+,+)`, `Phi2 = (+,+,-)`. -/
theorem lemma23_row2 (hrel : 3 * α + 2 * β = Real.pi) (hδ : δ = α + β) (hinj : Inj δ) (P : Erdos634.Geometry.Tri) (hB : P.angleAt 1 = 3 * α) (hC : P.angleAt 2 = β) :
    ∃ c : DirCode, c.Phi1 (P.leftUnit 0) = 1 ∧ c.Phi1 (P.leftUnit 1) = 1 ∧ c.Phi1 (P.leftUnit 2) = 1 ∧
      c.Phi2 (P.leftUnit 0) = 1 ∧ c.Phi2 (P.leftUnit 1) = 1 ∧ c.Phi2 (P.leftUnit 2) = -1 := by
  obtain ⟨c, a0, b0, a1, b1, a2, b2⟩ := side_vals hinj P 6 0 (-3) 0 (-1) 1
    (by rw [hB, hδ]; push_cast; linarith) (by rw [hC, hδ]; push_cast; linarith)
  refine ⟨c, a0, ?_, ?_, b0, ?_, ?_⟩
  · rw [a1]; norm_num [sg]
  · rw [a2]; norm_num [sg]
  · rw [b1]; norm_num [sg]
  · rw [b2]; norm_num [sg]

/-- Row 3: angles `(alpha + beta, alpha, alpha + beta)`: `Phi1 = (+,+,-)`, `Phi2 = (+,+,+)`. -/
theorem lemma23_row3 (hrel : 3 * α + 2 * β = Real.pi) (hδ : δ = α + β) (hinj : Inj δ) (P : Erdos634.Geometry.Tri) (hB : P.angleAt 1 = α) (hC : P.angleAt 2 = α + β) :
    ∃ c : DirCode, c.Phi1 (P.leftUnit 0) = 1 ∧ c.Phi1 (P.leftUnit 1) = 1 ∧ c.Phi1 (P.leftUnit 2) = -1 ∧
      c.Phi2 (P.leftUnit 0) = 1 ∧ c.Phi2 (P.leftUnit 1) = 1 ∧ c.Phi2 (P.leftUnit 2) = 1 := by
  obtain ⟨c, a0, b0, a1, b1, a2, b2⟩ := side_vals hinj P 2 0 (-1) 1 0 0
    (by rw [hB, hδ]; push_cast; linarith) (by rw [hC, hδ]; push_cast; linarith)
  refine ⟨c, a0, ?_, ?_, b0, ?_, ?_⟩
  · rw [a1]; norm_num [sg]
  · rw [a2]; norm_num [sg]
  · rw [b1]; norm_num [sg]
  · rw [b2]; norm_num [sg]

/-- Row 4: angles `(alpha, alpha + 2 beta, alpha)`: all signs `+`. -/
theorem lemma23_row4 (hrel : 3 * α + 2 * β = Real.pi) (hδ : δ = α + β) (hinj : Inj δ) (P : Erdos634.Geometry.Tri) (hB : P.angleAt 1 = α + 2 * β) (hC : P.angleAt 2 = α) :
    ∃ c : DirCode, c.Phi1 (P.leftUnit 0) = 1 ∧ c.Phi1 (P.leftUnit 1) = 1 ∧ c.Phi1 (P.leftUnit 2) = 1 ∧
      c.Phi2 (P.leftUnit 0) = 1 ∧ c.Phi2 (P.leftUnit 1) = 1 ∧ c.Phi2 (P.leftUnit 2) = 1 := by
  obtain ⟨c, a0, b0, a1, b1, a2, b2⟩ := side_vals hinj P (-4) 0 2 0 1 0
    (by rw [hB, hδ]; push_cast; linarith) (by rw [hC, hδ]; push_cast; linarith)
  refine ⟨c, a0, ?_, ?_, b0, ?_, ?_⟩
  · rw [a1]; norm_num [sg]
  · rw [a2]; norm_num [sg]
  · rw [b1]; norm_num [sg]
  · rw [b2]; norm_num [sg]

/-- Row 5: angles `(2 alpha, alpha, 2 beta)`: `Phi1 = (+,+,-)`, `Phi2 = (+,+,-)`. -/
theorem lemma23_row5 (hrel : 3 * α + 2 * β = Real.pi) (hδ : δ = α + β) (hinj : Inj δ) (P : Erdos634.Geometry.Tri) (hB : P.angleAt 1 = α) (hC : P.angleAt 2 = 2 * β) :
    ∃ c : DirCode, c.Phi1 (P.leftUnit 0) = 1 ∧ c.Phi1 (P.leftUnit 1) = 1 ∧ c.Phi1 (P.leftUnit 2) = -1 ∧
      c.Phi2 (P.leftUnit 0) = 1 ∧ c.Phi2 (P.leftUnit 1) = 1 ∧ c.Phi2 (P.leftUnit 2) = -1 := by
  obtain ⟨c, a0, b0, a1, b1, a2, b2⟩ := side_vals hinj P 2 0 (-6) 1 0 1
    (by rw [hB, hδ]; push_cast; linarith) (by rw [hC, hδ]; push_cast; linarith)
  refine ⟨c, a0, ?_, ?_, b0, ?_, ?_⟩
  · rw [a1]; norm_num [sg]
  · rw [a2]; norm_num [sg]
  · rw [b1]; norm_num [sg]
  · rw [b2]; norm_num [sg]

end rows

end Erdos634.BeesonFan4

#print axioms Erdos634.BeesonFan4.side_vals
#print axioms Erdos634.BeesonFan4.lemma23_row1
#print axioms Erdos634.BeesonFan4.lemma23_row2
#print axioms Erdos634.BeesonFan4.lemma23_row3
#print axioms Erdos634.BeesonFan4.lemma23_row4
#print axioms Erdos634.BeesonFan4.lemma23_row5
