import Erdos634.Draft.LaczFormalIIIcFinal
import Erdos634.Draft.LaczFormalFluxPolyPhiWit

/-!
# Wk78A: Laczkovich DCG 48 (2012), Lemma 7.2, as one statement for `N = 3, 4, 5, 6`

Printed: "If `N = 3`, then `Phi(A) = 3 d_1`.  If `4 <= N <= 5`, then `Phi(A) = 3 d_4`.  If `N = 6`, then
`Phi(A) = d_1 - d_2 + d_3 - d_4 + d_5 - d_6`."  Here `d_i = |X_{i-1} X_i|`, so the printed `d_i` is `P.side (i-1)`.
Standing conventions of Sect. 7.3: `alpha / pi` irrational, every angle of `A` is `pi/3` or `2 pi/3`, `X_0 X_1` on the `x`-axis
(`Phi` is anchored at side 0), for `N = 4` the sides `X_0 X_1`, `X_2 X_3` are parallel and `A` is not a parallelogram, for `N = 5`
the only acute angle of `A` is at `X_1`.

**Labelling point for `N = 4`.**  The print's proof uses `d_1 = d_3 + d_4`, i.e. `X_0 X_1` is the LONGER of the two parallel sides.
The printed sentence only asks that `X_0 X_1`, `X_2 X_3` be the parallel sides.  With the shorter base first the value is `-3 d_4`
(`phi_trapezoid_short_base`, instance `short_base_control`), and on a parallelogram it is `0` (`phi_parallelogram`, instance
`parallelogram_control`).  So `lemma72_printed` takes `side 2 < side 0` for `N = 4`.  (Laczkovich's application is unaffected: the
labelling is his to choose.  `LaczFormalIIIcFinal` already re-indexes by `rotP`.)

Credit: Laczkovich (DCG 48 (2012), Lemma 7.2).  Formalization debt, not progress on the /goal outcomes.  NOTE, UNAUDITED.
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.IIIc Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal.Wk78

variable (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)

/-- Every angle of `A` is `pi/3` or `2 pi/3`. -/
def Angles3 {M : ℕ} [NeZero M] (P : ConvPoly M) : Prop := ∀ i, P.angle i = Real.pi / 3 ∨ P.angle i = 2 * Real.pi / 3

theorem Phi_rotP {M : ℕ} [NeZero M] (P : ConvPoly M) (s : Fin M) :
    (rotP P s).Phi α hα = P.flux (fAlphaAt α hα (P.sideDir s).angle).weight := by
  unfold ConvPoly.Phi
  rw [rotP_flux, rotP_sideDir, zero_add]

/-- Parallelogram angle pattern (`pi/3` at `v_0, v_2`... read from `v_1, v_3` obtuse): opposite sides are equal. -/
theorem quad_par_sides (P : ConvPoly 4) (h1 : P.angle 1 = 2 * Real.pi / 3) (h2 : P.angle 2 = Real.pi / 3)
    (h3 : P.angle 3 = 2 * Real.pi / 3) : P.side 0 = P.side 2 ∧ P.side 1 = P.side 3 := by
  have hX := P.closure_x
  have hY := P.closure_y
  rw [Fin.sum_univ_four] at hX hY
  obtain ⟨c1, s1⟩ := P.turn_b 0 1 (by decide) h1
  obtain ⟨c2, s2⟩ := P.turn_a 1 2 (by decide) h2
  obtain ⟨c3, s3⟩ := P.turn_b 2 3 (by decide) h3
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu := P.unit_sq 0
  have c2' : P.cx 2 = -P.cx 0 := by rw [c2, c1, s1]; linear_combination (-(P.cx 0) / 4) * hr
  have s2' : P.sy 2 = -P.sy 0 := by rw [s2, c1, s1]; linear_combination (-(P.sy 0) / 4) * hr
  have c3' : P.cx 3 = -P.cx 1 := by rw [c3, c2', s2', c1]; ring
  have s3' : P.sy 3 = -P.sy 1 := by rw [s3, c2', s2', s1]; ring
  rw [c2', c3', c1] at hX
  rw [s2', s3', s1] at hY
  have hs0 : 0 < Real.sqrt 3 := by positivity
  -- (d0 - d2) u0 + (d1 - d3) u1 = 0 with u0, u1 independent
  have e1 : ((P.side 0 - P.side 2) + (P.side 1 - P.side 3) / 2) * P.cx 0
      - (P.side 1 - P.side 3) * (Real.sqrt 3 / 2) * P.sy 0 = 0 := by linear_combination hX
  have e2 : ((P.side 0 - P.side 2) + (P.side 1 - P.side 3) / 2) * P.sy 0
      + (P.side 1 - P.side 3) * (Real.sqrt 3 / 2) * P.cx 0 = 0 := by linear_combination hY
  have hA : (P.side 0 - P.side 2) + (P.side 1 - P.side 3) / 2 = 0 := by
    linear_combination P.cx 0 * e1 + P.sy 0 * e2 + (-(P.side 0 - P.side 2) - (P.side 1 - P.side 3) / 2) * hu
  have hB : (P.side 1 - P.side 3) * (Real.sqrt 3 / 2) = 0 := by
    linear_combination P.cx 0 * e2 - P.sy 0 * e1 + (-(P.side 1 - P.side 3) * (Real.sqrt 3 / 2)) * hu
  have h13 : P.side 1 - P.side 3 = 0 := (mul_eq_zero.mp hB).resolve_right (by positivity)
  exact ⟨by linarith, by linarith⟩

theorem quad_angle_sum (P : ConvPoly 4) : P.angle 0 + P.angle 1 + P.angle 2 + P.angle 3 = 2 * Real.pi := by
  have h := poly_angle_sum P
  rw [Fin.sum_univ_four] at h
  rw [h]; norm_num

/-- For a quadrilateral with angles in `{pi/3, 2 pi/3}`, a strictly shorter side opposite side 0 forces the long-base trapezoid
pattern: `pi/3` at `v_0, v_1` and `2 pi/3` at `v_2, v_3`. -/
theorem trapezoid_pattern (P : ConvPoly 4) (hall : Angles3 P) (hlt : P.side 2 < P.side 0) :
    P.angle 0 = Real.pi / 3 ∧ P.angle 1 = Real.pi / 3 ∧ P.angle 2 = 2 * Real.pi / 3 ∧ P.angle 3 = 2 * Real.pi / 3 := by
  have hpi := Real.pi_pos
  have hsum := quad_angle_sum P
  have hα : ¬ ∃ r : ℚ, Real.sqrt 2 * Real.pi = (r : ℝ) * Real.pi := by
    rintro ⟨r, hr⟩
    exact irrational_sqrt_two ⟨r, (mul_right_cancel₀ Real.pi_ne_zero hr).symm⟩
  have e0 : (0 : Fin 4) + 1 = 1 := by decide
  -- the long-base pattern on a rotation of `P` gives its side relations
  have key : ∀ s : Fin 4, P.angle (1 + s) = Real.pi / 3 → P.angle (2 + s) = 2 * Real.pi / 3 → P.angle (3 + s) = 2 * Real.pi / 3 →
      P.side (1 + s) = P.side (3 + s) ∧ P.side (0 + s) = P.side (2 + s) + P.side (3 + s) := by
    intro s h1 h2 h3
    obtain ⟨a, b, -⟩ := lemma72_four _ hα (rotP P s) (by rw [rotP_angle]; exact h1) (by rw [rotP_angle]; exact h2)
      (by rw [rotP_angle]; exact h3)
    simp only [rotP_side] at a b
    exact ⟨a, b⟩
  have par : ∀ s : Fin 4, P.angle (1 + s) = 2 * Real.pi / 3 → P.angle (2 + s) = Real.pi / 3 → P.angle (3 + s) = 2 * Real.pi / 3 →
      P.side (0 + s) = P.side (2 + s) ∧ P.side (1 + s) = P.side (3 + s) := by
    intro s h1 h2 h3
    obtain ⟨a, b⟩ := quad_par_sides (rotP P s) (by rw [rotP_angle]; exact h1) (by rw [rotP_angle]; exact h2)
      (by rw [rotP_angle]; exact h3)
    simp only [rotP_side] at a b
    exact ⟨a, b⟩
  have p0 : 0 < P.side 0 := side_pos P 0
  have p1 : 0 < P.side 1 := side_pos P 1
  have p2 : 0 < P.side 2 := side_pos P 2
  have p3 : 0 < P.side 3 := side_pos P 3
  rcases hall 0 with a0 | a0 <;> rcases hall 1 with a1 | a1 <;> rcases hall 2 with a2 | a2 <;> rcases hall 3 with a3 | a3 <;>
    (try (exfalso; rw [a0, a1, a2, a3] at hsum; linarith))
  · -- pi/3 at 0,1
    exact ⟨a0, a1, a2, a3⟩
  · -- pi/3 at 0,2: parallelogram
    exfalso
    have h := (par 0 (by simpa using a1) (by simpa using a2) (by simpa using a3)).1
    rw [show (0 : Fin 4) + 0 = 0 from rfl, show (2 : Fin 4) + 0 = 2 from rfl] at h
    linarith
  · -- pi/3 at 0,3 : rotation by 3
    exfalso
    have h := (key 3 (by rw [show (1 : Fin 4) + 3 = 0 by decide]; exact a0) (by rw [show (2 : Fin 4) + 3 = 1 by decide]; exact a1)
      (by rw [show (3 : Fin 4) + 3 = 2 by decide]; exact a2)).1
    rw [show (1 : Fin 4) + 3 = 0 by decide, show (3 : Fin 4) + 3 = 2 by decide] at h
    linarith
  · -- pi/3 at 1,2 : rotation by 1
    exfalso
    have h := (key 1 (by rw [show (1 : Fin 4) + 1 = 2 by decide]; exact a2) (by rw [show (2 : Fin 4) + 1 = 3 by decide]; exact a3)
      (by rw [show (3 : Fin 4) + 1 = 0 by decide]; exact a0)).1
    rw [show (1 : Fin 4) + 1 = 2 by decide, show (3 : Fin 4) + 1 = 0 by decide] at h
    linarith
  · -- pi/3 at 1,3: parallelogram, rotation by 1
    exfalso
    have h := (par 1 (by rw [show (1 : Fin 4) + 1 = 2 by decide]; exact a2) (by rw [show (2 : Fin 4) + 1 = 3 by decide]; exact a3)
      (by rw [show (3 : Fin 4) + 1 = 0 by decide]; exact a0)).2
    rw [show (1 : Fin 4) + 1 = 2 by decide, show (3 : Fin 4) + 1 = 0 by decide] at h
    linarith
  · -- pi/3 at 2,3 : rotation by 2
    exfalso
    have h := (key 2 (by rw [show (1 : Fin 4) + 2 = 3 by decide]; exact a3) (by rw [show (2 : Fin 4) + 2 = 0 by decide]; exact a0)
      (by rw [show (3 : Fin 4) + 2 = 1 by decide]; exact a1)).2
    rw [show (0 : Fin 4) + 2 = 2 by decide, show (2 : Fin 4) + 2 = 0 by decide, show (3 : Fin 4) + 2 = 1 by decide] at h
    linarith

/-- **Laczkovich, DCG 48 (2012), Lemma 7.2** (0-indexed sides: printed `d_i = P.side (i-1)`).  For `N = 4` the base on the axis is the
longer parallel side (see the module header; without this the statement is false). -/
theorem lemma72_printed :
    (∀ P : ConvPoly 3, Angles3 P → P.Phi α hα = 3 * P.side 0) ∧
    (∀ P : ConvPoly 4, Angles3 P → P.side 2 < P.side 0 → P.Phi α hα = 3 * P.side 3) ∧
    (∀ P : ConvPoly 5, Angles3 P → P.angle 1 = Real.pi / 3 → (∀ i, i ≠ 1 → P.angle i = 2 * Real.pi / 3) →
      P.Phi α hα = 3 * P.side 3) ∧
    (∀ P : ConvPoly 6, Angles3 P →
      P.Phi α hα = P.side 0 - P.side 1 + P.side 2 - P.side 3 + P.side 4 - P.side 5) := by
  have hpi := Real.pi_pos
  refine ⟨fun P hall => ?_, fun P hall hlt => ?_, fun P _ h1 hother => ?_, fun P hall => ?_⟩
  · have hsum : ∑ i : Fin 3, P.angle i = Real.pi := by rw [poly_angle_sum]; norm_num
    rw [Fin.sum_univ_three] at hsum
    have hA : ∀ i, P.angle i = Real.pi / 3 := by
      rcases hall 0 with h0 | h0 <;> rcases hall 1 with h1 | h1 <;> rcases hall 2 with h2 | h2 <;>
        first | (exfalso; linarith) | (intro i; fin_cases i <;> assumption)
    exact (lemma72_three α hα P hA).2.2
  · obtain ⟨-, a1, a2, a3⟩ := trapezoid_pattern P hall hlt
    exact (lemma72_four α hα P a1 a2 a3).2.2
  · exact (lemma72_five α hα P h1 (hother 2 (by decide)) (hother 3 (by decide)) (hother 4 (by decide))).2.2
  · have hsum : ∑ i : Fin 6, P.angle i = 4 * Real.pi := by rw [poly_angle_sum]; norm_num
    have hA : ∀ i, P.angle i = 2 * Real.pi / 3 := by
      intro i
      by_contra hne
      have hi : P.angle i = Real.pi / 3 := (hall i).resolve_right hne
      have hle : ∀ j ∈ Finset.univ, P.angle j ≤ 2 * Real.pi / 3 := by
        intro j _
        rcases hall j with h | h <;> rw [h]; linarith
      have hlt : ∑ j : Fin 6, P.angle j < ∑ _j : Fin 6, 2 * Real.pi / 3 :=
        Finset.sum_lt_sum hle ⟨i, Finset.mem_univ i, by rw [hi]; linarith⟩
      rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
      push_cast at hlt
      linarith
    exact (lemma72_six α hα P hA).2.2

/-- The long-base hypothesis implies the printed parallelism of `X_0 X_1` and `X_2 X_3` (their unit directions are opposite). -/
theorem lemma72_four_parallel (P : ConvPoly 4) (hall : Angles3 P) (hlt : P.side 2 < P.side 0) :
    P.cx 2 = -P.cx 0 ∧ P.sy 2 = -P.sy 0 := by
  obtain ⟨-, a1, a2, -⟩ := trapezoid_pattern P hall hlt
  obtain ⟨c1, s1⟩ := P.turn_a 0 1 (by decide) a1
  obtain ⟨c2, s2⟩ := P.turn_b 1 2 (by decide) a2
  have hr : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  exact ⟨by rw [c2, c1, s1]; linear_combination (-(P.cx 0) / 4) * hr, by rw [s2, c1, s1]; linear_combination (-(P.sy 0) / 4) * hr⟩

/-! ## What happens without the long-base convention -/

/-- Shorter base on the axis (`2 pi/3` at `v_0, v_1`, `pi/3` at `v_2, v_3`): `Phi(A) = -3 d_4`, the negative of the printed value. -/
theorem phi_trapezoid_short_base (P : ConvPoly 4) (h0 : P.angle 0 = 2 * Real.pi / 3) (h1 : P.angle 1 = 2 * Real.pi / 3)
    (h2 : P.angle 2 = Real.pi / 3) (h3 : P.angle 3 = Real.pi / 3) : P.Phi α hα = -(3 * P.side 3) := by
  have hX := P.closure_x
  have hY := P.closure_y
  rw [Fin.sum_univ_four] at hX hY
  obtain ⟨c1, s1⟩ := P.turn_b 0 1 (by decide) h1
  obtain ⟨c2, s2⟩ := P.turn_a 1 2 (by decide) h2
  obtain ⟨c3, s3⟩ := P.turn_a 2 3 (by decide) h3
  have w0 : (fAlphaAt α hα (P.sideDir 0).angle).weight (P.sideDir 0) = 1 := weight_anchor α hα _ _ rfl
  have w1 := P.weight_step_b α hα (P.sideDir 0).angle 0 1 (by decide) h1
  have w2 := P.weight_step_a α hα (P.sideDir 0).angle 1 2 (by decide) h2
  have w3 := P.weight_step_a α hα (P.sideDir 0).angle 2 3 (by decide) h3
  have hP : P.Phi α hα = P.side 0 - P.side 1 - P.side 2 - P.side 3 := by
    unfold ConvPoly.Phi ConvPoly.flux
    rw [Fin.sum_univ_four]; simp only [smul_eq_mul]
    rw [w3, w2, w1, w0]; ring
  -- side relations from the long-base lemma applied to the rotation by 2
  have hrot := lemma72_four α hα (rotP P 2) (by rw [rotP_angle, show (1 : Fin 4) + 2 = 3 by decide]; exact h3)
    (by rw [rotP_angle, show (2 : Fin 4) + 2 = 0 by decide]; exact h0)
    (by rw [rotP_angle, show (3 : Fin 4) + 2 = 1 by decide]; exact h1)
  obtain ⟨a, b, -⟩ := hrot
  simp only [rotP_side] at a b
  rw [show (1 : Fin 4) + 2 = 3 by decide, show (3 : Fin 4) + 2 = 1 by decide] at a
  rw [show (0 : Fin 4) + 2 = 2 by decide, show (2 : Fin 4) + 2 = 0 by decide, show (3 : Fin 4) + 2 = 1 by decide] at b
  rw [hP]; linarith

/-- On a parallelogram `Phi(A) = 0`, not `3 d_4 > 0` (print excludes parallelograms just before). -/
theorem phi_parallelogram (P : ConvPoly 4) (h1 : P.angle 1 = 2 * Real.pi / 3) (h2 : P.angle 2 = Real.pi / 3)
    (h3 : P.angle 3 = 2 * Real.pi / 3) : P.Phi α hα = 0 := by
  obtain ⟨a, b⟩ := quad_par_sides P h1 h2 h3
  have w0 : (fAlphaAt α hα (P.sideDir 0).angle).weight (P.sideDir 0) = 1 := weight_anchor α hα _ _ rfl
  have w1 := P.weight_step_b α hα (P.sideDir 0).angle 0 1 (by decide) h1
  have w2 := P.weight_step_a α hα (P.sideDir 0).angle 1 2 (by decide) h2
  have w3 := P.weight_step_b α hα (P.sideDir 0).angle 2 3 (by decide) h3
  unfold ConvPoly.Phi ConvPoly.flux
  rw [Fin.sum_univ_four]; simp only [smul_eq_mul]
  rw [w3, w2, w1, w0, a, b]; ring

/-- The witness trapezoid read from its SHORT base: parallel sides 0 and 2, angles in the grid, and `Phi = -3`, not `3 d_4 = 3`. -/
theorem short_base_control :
    Angles3 (rotP trapPoly 2) ∧ (rotP trapPoly 2).side 0 < (rotP trapPoly 2).side 2 ∧
      (rotP trapPoly 2).side 3 = 1 ∧ (rotP trapPoly 2).Phi α hα = -3 := by
  have hpi := Real.pi_pos
  have a0t : trapPoly.angle 0 = Real.pi / 3 := by
    have h := quad_angle_sum trapPoly
    rw [trap_angle1, trap_angle2, trap_angle3] at h
    linarith
  have a0 : (rotP trapPoly 2).angle 0 = 2 * Real.pi / 3 := by
    rw [rotP_angle, show (0 : Fin 4) + 2 = 2 by decide]; exact trap_angle2
  have a1 : (rotP trapPoly 2).angle 1 = 2 * Real.pi / 3 := by
    rw [rotP_angle, show (1 : Fin 4) + 2 = 3 by decide]; exact trap_angle3
  have a2 : (rotP trapPoly 2).angle 2 = Real.pi / 3 := by
    rw [rotP_angle, show (2 : Fin 4) + 2 = 0 by decide]; exact a0t
  have a3 : (rotP trapPoly 2).angle 3 = Real.pi / 3 := by
    rw [rotP_angle, show (3 : Fin 4) + 2 = 1 by decide]; exact trap_angle1
  have s3 : (rotP trapPoly 2).side 3 = 1 := by
    rw [rotP_side, show (3 : Fin 4) + 2 = 1 by decide]; exact trap_side1
  refine ⟨fun i => ?_, ?_, s3, ?_⟩
  · fin_cases i
    · exact Or.inr a0
    · exact Or.inr a1
    · exact Or.inl a2
    · exact Or.inl a3
  · rw [rotP_side, rotP_side, show (0 : Fin 4) + 2 = 2 by decide, show (2 : Fin 4) + 2 = 0 by decide, trap_side2, trap_side0]
    norm_num
  · rw [phi_trapezoid_short_base α hα _ a0 a1 a2 a3, s3]; norm_num

/-- The rhombus with sides 1 and angles `pi/3, 2pi/3`. -/
noncomputable def rhombPoly : ConvPoly 4 where
  v := ![mkPt 0 0, mkPt 1 0, mkPt (3/2) (rr/2), mkPt (1/2) (rr/2)]
  three_le := by norm_num
  left := by
    intro i j hji hji1
    have := rr_pos; have := rr_sq
    fin_cases i <;> fin_cases j <;> first | (exfalso; revert hji hji1; decide) | (simp [cross2, mkPt]; nlinarith)

theorem rhomb_angle1 : rhombPoly.angle 1 = 2 * Real.pi / 3 := by
  have := rr_sq
  unfold ConvPoly.angle cornerAngle
  simp [rhombPoly]
  refine angle_mk _ _ _ _ _ _ 1 1 (-1/2) (2 * Real.pi / 3) ?_ ?_ one_pos one_pos ?_ ?_ ?_ ?_
  all_goals first | nlinarith | (rw [cos_two_pi_third]; norm_num) | positivity | (have := Real.pi_pos; linarith)

theorem rhomb_angle2 : rhombPoly.angle 2 = Real.pi / 3 := by
  have := rr_sq
  unfold ConvPoly.angle cornerAngle
  simp [rhombPoly]
  refine angle_mk _ _ _ _ _ _ 1 1 (1/2) (Real.pi / 3) ?_ ?_ one_pos one_pos ?_ ?_ ?_ ?_
  all_goals first | nlinarith | (rw [Real.cos_pi_div_three]; norm_num) | positivity | (have := Real.pi_pos; linarith)

theorem rhomb_angle3 : rhombPoly.angle 3 = 2 * Real.pi / 3 := by
  have := rr_sq
  unfold ConvPoly.angle cornerAngle
  simp [rhombPoly]
  refine angle_mk _ _ _ _ _ _ 1 1 (-1/2) (2 * Real.pi / 3) ?_ ?_ one_pos one_pos ?_ ?_ ?_ ?_
  all_goals first | nlinarith | (rw [cos_two_pi_third]; norm_num) | positivity | (have := Real.pi_pos; linarith)

/-- Control on a concrete rhombus: parallel sides 0 and 2, `Phi = 0`, while `3 d_4 > 0`. -/
theorem parallelogram_control : rhombPoly.Phi α hα = 0 ∧ 0 < 3 * rhombPoly.side 3 :=
  ⟨phi_parallelogram α hα _ rhomb_angle1 rhomb_angle2 rhomb_angle3, mul_pos three_pos (side_pos _ 3)⟩

/-- Non-vacuity of all four clauses of `lemma72_printed` (regular triangle, trapezoid `2,1,1,1`, pentagon `2,2,1,1,1`, unit hexagon):
the hypotheses hold and the printed values are `3, 3, 3` and `0`. -/
theorem lemma72_printed_witness :
    (Angles3 triPoly ∧ triPoly.Phi α hα = 3) ∧
    (Angles3 trapPoly ∧ trapPoly.side 2 < trapPoly.side 0 ∧ trapPoly.Phi α hα = 3) ∧
    (Angles3 pentPoly ∧ pentPoly.angle 1 = Real.pi / 3 ∧ (∀ i, i ≠ 1 → pentPoly.angle i = 2 * Real.pi / 3) ∧
      pentPoly.Phi α hα = 3) ∧
    (Angles3 hexPoly ∧ hexPoly.Phi α hα = 0) := by
  have hpi := Real.pi_pos
  have a0t : trapPoly.angle 0 = Real.pi / 3 := by
    have h := quad_angle_sum trapPoly
    rw [trap_angle1, trap_angle2, trap_angle3] at h
    linarith
  have a0p : pentPoly.angle 0 = 2 * Real.pi / 3 := by
    have h := poly_angle_sum pentPoly
    rw [Fin.sum_univ_five, pent_angle1, pent_angle2, pent_angle3, pent_angle4] at h
    have e : (((5 - 2 : ℕ)) : ℝ) = 3 := by norm_num
    rw [e] at h; linarith
  refine ⟨⟨fun i => Or.inl (tri_angle i), lemma72_three_witness α hα⟩, ⟨fun i => ?_, ?_, lemma72_four_witness α hα⟩,
    ⟨fun i => ?_, pent_angle1, fun i hi => ?_, lemma72_five_witness α hα⟩, ⟨fun i => Or.inr (hex_angle i), lemma72_six_witness α hα⟩⟩
  · fin_cases i
    · exact Or.inl a0t
    · exact Or.inl trap_angle1
    · exact Or.inr trap_angle2
    · exact Or.inr trap_angle3
  · rw [trap_side2, trap_side0]; norm_num
  · fin_cases i
    · exact Or.inr a0p
    · exact Or.inl pent_angle1
    · exact Or.inr pent_angle2
    · exact Or.inr pent_angle3
    · exact Or.inr pent_angle4
  · fin_cases i
    · exact a0p
    · exact absurd rfl hi
    · exact pent_angle2
    · exact pent_angle3
    · exact pent_angle4

end Erdos634.Draft.LaczFormal.Wk78

#print axioms Erdos634.Draft.LaczFormal.Wk78.lemma72_printed
#print axioms Erdos634.Draft.LaczFormal.Wk78.lemma72_printed_witness
#print axioms Erdos634.Draft.LaczFormal.Wk78.short_base_control
#print axioms Erdos634.Draft.LaczFormal.Wk78.parallelogram_control
#print axioms Erdos634.Draft.LaczFormal.Wk78.lemma72_four_parallel
