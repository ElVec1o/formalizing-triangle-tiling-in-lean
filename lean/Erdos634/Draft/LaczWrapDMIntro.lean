import Mathlib
import Erdos634.Draft.LaczFormalDM140Thm42D5
import Erdos634.Draft.LaczFormalDM140T53d

/-!
# LaczWrap 3: DM 140 (1995), Introduction, claim (i): `s(T) <= 6` for every non-equilateral triangle (2026-11-21)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Laczkovich (Discrete Math. 140 (1995), Introduction (i), Theorems 4.2 and 5.3), Beeson, Beeson-Zhang.
Wrapper over `T42A.thm42` (angles not all rational multiples of pi: `s(T) <= 6`) and `thm53_full_any` (all rational, not
equilateral: `s(T) <= 4`).  Statement-match read: READ_LACZ_DM-Intro_2026-11-21.md.

* `sT_le_six` : for every `Tri` `T` with some angle `<> pi/3` (the angle form of non-equilateral): `(sSet T).Finite` and `sT T <= 6`.
  The `Finite` conjunct is part of the statement (the Lean `ncard` of an infinite set is the junk value 0).
* `sT_le_six_sides` : the same with the printed word "non-equilateral" read as "the three side lengths are not all equal"
  (all angles pi/3 implies all sides equal, via Mathlib's isosceles converse).
* Non-vacuity: `sT_le_six_wit_irrational` (the 143-instance triangle of `T42A.thm42_witness`, angles not all rational multiples of pi),
  and the rational branch is exercised by `Erdos634.Laczkovich9.witness_any`.
NOT done here (named): the other headline claims of the Introduction ((ii) `c(T) = 6`, (iii) `c(equilateral) = infinity`, `c <= s`),
see the read file; they need new mathematics (M) and are not part of this wrapper.
-/

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal.T51i14 (sSet sT)

namespace Erdos634.Draft.LaczWrapDMIntro

open Erdos634.Draft.LaczFormal in
theorem commAngles_of_rational (T : Tri) (h : ∀ k, ∃ q : ℚ, T.angleAt k = q * Real.pi) : CommAngles T := by
  intro i j
  obtain ⟨qi, hi⟩ := h i
  obtain ⟨qj, hj⟩ := h j
  have hpos : 0 < T.angleAt j := Erdos634.MarchFlank.cornerAngle_pos T j
  have hq : (qj : ℝ) ≠ 0 := by
    intro h0; rw [hj, h0] at hpos; simp at hpos
  refine ⟨qi / qj, ?_⟩
  rw [hi, hj]; push_cast
  field_simp

/-- **DM 140, Introduction (i): `s(T) <= 6` for every non-equilateral triangle** (angle form of non-equilateral). -/
theorem sT_le_six (T : Tri) (hne : ∃ k, T.angleAt k ≠ Real.pi / 3) : (sSet T).Finite ∧ sT T ≤ 6 := by
  by_cases hall : ∀ k, ∃ q : ℚ, T.angleAt k = q * Real.pi
  · obtain ⟨a, b, -⟩ := Erdos634.Laczkovich9.thm53_full_any T (commAngles_of_rational T hall) hne
    exact ⟨a, b.trans (by norm_num)⟩
  · exact Erdos634.Draft.LaczFormal.T42A.thm42 T hall

/-- all angles `pi/3` implies all sides equal. -/
theorem sides_eq_of_angles (T : Tri) (h : ∀ k, T.angleAt k = Real.pi / 3) :
    ∀ v : Fin 3, dist (T.pts v) (T.pts (v + 1)) = dist (T.pts 0) (T.pts 1) := by
  have a0 : EuclideanGeometry.angle (V := Plane) (T.pts 1) (T.pts 0) (T.pts 2) = Real.pi / 3 := h 0
  have a1 : EuclideanGeometry.angle (V := Plane) (T.pts 2) (T.pts 1) (T.pts 0) = Real.pi / 3 := h 1
  have a2 : EuclideanGeometry.angle (V := Plane) (T.pts 0) (T.pts 2) (T.pts 1) = Real.pi / 3 := h 2
  have hpi : Real.pi / 3 ≠ Real.pi := by
    have := Real.pi_pos; intro e; linarith
  -- apex 0: angles at 1 and 2 agree
  have e01 : dist (T.pts 0) (T.pts 1) = dist (T.pts 0) (T.pts 2) := by
    apply EuclideanGeometry.dist_eq_of_angle_eq_angle_of_angle_ne_pi
    · rw [EuclideanGeometry.angle_comm, a1, a2]
    · first | (rw [a0]; exact hpi) | (rw [EuclideanGeometry.angle_comm, a0]; exact hpi)
  -- apex 1: angles at 0 and 2 agree
  have e12 : dist (T.pts 1) (T.pts 0) = dist (T.pts 1) (T.pts 2) := by
    apply EuclideanGeometry.dist_eq_of_angle_eq_angle_of_angle_ne_pi
    · rw [a0, EuclideanGeometry.angle_comm, a2]
    · first | (rw [a1]; exact hpi) | (rw [EuclideanGeometry.angle_comm, a1]; exact hpi)
  intro v
  fin_cases v
  · simp
  · show dist (T.pts 1) (T.pts 2) = _
    rw [← e12, dist_comm]
  · show dist (T.pts 2) (T.pts 0) = _
    rw [dist_comm, ← e01]

/-- `s(T) <= 6` for every triangle whose three sides are not all equal. -/
theorem sT_le_six_sides (T : Tri) (hne : ¬ ∀ v : Fin 3, dist (T.pts v) (T.pts (v + 1)) = dist (T.pts 0) (T.pts 1)) :
    (sSet T).Finite ∧ sT T ≤ 6 := by
  apply sT_le_six
  by_contra hcon
  push_neg at hcon
  exact hne (sides_eq_of_angles T hcon)

/-- non-vacuity, irrational branch: a triangle whose angles are not all rational multiples of pi exists (`thm42_witness`). -/
theorem sT_le_six_wit_irrational : ∃ T : Tri, (¬ ∀ k, ∃ q : ℚ, T.angleAt k = q * Real.pi) ∧ (∃ k, T.angleAt k ≠ Real.pi / 3) := by
  obtain ⟨T, hT, -⟩ := Erdos634.Draft.LaczFormal.T42A.thm42_witness
  refine ⟨T, hT, ?_⟩
  by_contra hcon
  push_neg at hcon
  exact hT fun k => ⟨1 / 3, by rw [hcon k]; push_cast; ring⟩

end Erdos634.Draft.LaczWrapDMIntro

#print axioms Erdos634.Draft.LaczWrapDMIntro.commAngles_of_rational
#print axioms Erdos634.Draft.LaczWrapDMIntro.sT_le_six
#print axioms Erdos634.Draft.LaczWrapDMIntro.sides_eq_of_angles
#print axioms Erdos634.Draft.LaczWrapDMIntro.sT_le_six_sides
#print axioms Erdos634.Draft.LaczWrapDMIntro.sT_le_six_wit_irrational
