import Mathlib
import Erdos634.Draft.BeesonOther633F
import Erdos634.Draft.BeesonOther633A
import Erdos634.Draft.BeesonOther633B

/-!
# Beeson-Laczkovich-Zhang, "Solution of Erdos Problem 633" (arXiv 2604.03609 v3): the eight conditions of Theorem 1, controls, and the non-reptile forward direction

NOTE, UNAUDITED.  Credit: Beeson, Laczkovich, Zhang (2604.03609), Laczkovich (1995, Thm 4.1 / 5.3; Thm 5 here is a HYPOTHESIS), Beeson-Zhang (Thm 8, a HYPOTHESIS),
Beeson-Rosu, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

* `C1`..`C8`: the eight conditions of Thm 1 for an ordered angle triple `(A, B, C)`; `ThmOneRHS T` = "some ordering of the angles of `T` satisfies one".
  Printed reading: (2) legs in integer ratio `M/K` is `tan A = M/K`; (4),(5),(8) `sqrt 3 tan (A/2)` rational; (7) `2 sin (A/4) = M/K` with `2K^2 - M^2` not a square.
* Controls (statement tests, proved): `ctl_143_C4` (the 143 tiling: T = (2a, 2b, a+b), a = arccos 13/14: case (4)), `ctl_28_C7` (tile (2,3,4), cos a = 7/8:
  T = (2a, b, a+b), `sin (a/2) = 1/4`, `(M,K) = (1,2)`, `2K^2 - M^2 = 7`: case (7)), `ctl_iso`, `ctl_right_triangle_3_4_5`-type case (2) with (M,K) = (1,2).
* `thm1_forward_nonreptile`: for a dissection of a non-isosceles `T` that is NOT a reptiling, with Thm 5 (`hrat`) and Thm 8 (`hThm8`) as hypotheses, some ordering of the angles
  of `T` satisfies (4), (5), (6), (8) or `C7core` (= (7) WITHOUT the clause "`2K^2 - M^2` not a square", which needs the tile count, Prop 29).
NOT done: the reptile case (Thm 6 of Laczkovich 2012 gives (1)-(3)), the clause of (7), the converse (Section 5 constructions, Props 19-22, 26-28, 30: elliptic curves).
-/

open Real Erdos634.Geometry Erdos634.Draft.BeesonOther633A Erdos634.Draft.BeesonOther633B Erdos634.Draft.BeesonOther633C Erdos634.Draft.BeesonOther633F

namespace Erdos634.Draft.BeesonOther633G

def C1 (A B _C : ℝ) : Prop := A = B
def C2 (A _B C : ℝ) : Prop := C = π / 2 ∧ ∃ M K : ℕ, 0 < M ∧ 0 < K ∧ tan A = (M : ℝ) / K ∧ ¬ IsSquare (M ^ 2 + K ^ 2)
def C3 (A B C : ℝ) : Prop := A = π / 6 ∧ B = π / 2 ∧ C = π / 3
def C4 (A _B C : ℝ) : Prop := C = π / 3 ∧ ∃ r : ℚ, (r : ℝ) = √3 * tan (A / 2)
def C5 (A B _C : ℝ) : Prop := B = 2 * A ∧ ∃ r : ℚ, (r : ℝ) = √3 * tan (A / 2)
def C6 (A B _C : ℝ) : Prop := B = 2 * A ∧ ∃ q : ℚ, (q : ℝ) = sin (A / 2)
def C7core (A B C : ℝ) : Prop := C = A / 2 + B ∧ ∃ M K : ℤ, K ≠ 0 ∧ 2 * sin (A / 4) = (M : ℝ) / K
def C7 (A B C : ℝ) : Prop := C = A / 2 + B ∧ ∃ M K : ℤ, K ≠ 0 ∧ 2 * sin (A / 4) = (M : ℝ) / K ∧ ¬ IsSquare (2 * K ^ 2 - M ^ 2)
def C8 (A _B C : ℝ) : Prop := C = 2 * A + _B / 2 ∧ ∃ r : ℚ, (r : ℝ) = √3 * tan (A / 2)

/-- The right side of Theorem 1: some ordering `(A, B, C)` of the angles of `T` satisfies one of the eight conditions. -/
def ThmOneRHS (T : Tri) : Prop :=
  ∃ A B C : ℝ, [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2] ∧
    (C1 A B C ∨ C2 A B C ∨ C3 A B C ∨ C4 A B C ∨ C5 A B C ∨ C6 A B C ∨ C7 A B C ∨ C8 A B C)

/-- The left side of Theorem 1: `T` (up to similarity: same angles) has a tiling by a non-square number of congruent triangles. -/
def NonSquareTiling (T : Tri) : Prop :=
  ∃ (N : ℕ) (D : CongruentDissection N), ¬ IsSquare N ∧
    [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2]

/-- **Theorem 1** (statement only, as a Prop; NOT proved here). -/
def Thm1Statement : Prop := ∀ T : Tri, NonSquareTiling T ↔ ThmOneRHS T

/-! ### controls -/

theorem ctl_iso (A C : ℝ) : C1 A A C := rfl

theorem ctl_C3 : C3 (π / 6) (π / 2) (π / 3) := ⟨rfl, rfl, rfl⟩

/-- Case (2) control: the right triangle with legs 1, 2 (`tan A = 1/2`), `1 + 4 = 5` not a square. -/
theorem ctl_C2 (A : ℝ) (hA : tan A = 1 / 2) : C2 A (π / 2 - A) (π / 2) :=
  ⟨rfl, 1, 2, by norm_num, by norm_num, by rw [hA]; norm_num, by
    rintro ⟨w, hw⟩
    have : (w * w : ℕ) = 5 := by simpa using hw.symm
    have hw5 : w ≤ 2 := by nlinarith
    interval_cases w <;> omega⟩

/-- Case (7) control, tile (2,3,4) (tilings of 28, 63, 77 type): `a = arccos (7/8)`, `sin (a/2) = 1/4`, `T = (2a, b, a+b)`, `(M,K) = (1,2)`. -/
theorem ctl_C7_arith (a : ℝ) (h : sin (a / 2) = 1 / 4) :
    ∃ M K : ℤ, K ≠ 0 ∧ 2 * sin (2 * a / 4) = (M : ℝ) / K ∧ ¬ IsSquare (2 * K ^ 2 - M ^ 2) := by
  refine ⟨1, 2, by norm_num, ?_, ?_⟩
  · rw [show 2 * a / 4 = a / 2 by ring, h]; norm_num
  · rintro ⟨w, hw⟩
    have : w * w = 7 := by nlinarith
    have h1 : w ≤ 3 := by nlinarith
    have h2 : -3 ≤ w := by nlinarith
    interval_cases w <;> omega

theorem ctl_28_C7 (a b : ℝ) (hrel : 3 * a + 2 * b = π) (h : sin (a / 2) = 1 / 4) : C7 (2 * a) b (a + b) :=
  ⟨by ring, ctl_C7_arith a h⟩

/-- Case (4) control, the 143 tiling: `a = arccos (13/14)`, `sqrt 3 tan a = 9/13`, `T = (2a, 2b, a+b)`, `a + b = pi/3`. -/
theorem ctl_143_C4 : ∃ a b : ℝ, a = arccos (13 / 14) ∧ a + b = π / 3 ∧ C4 (2 * a) (2 * b) (a + b) := by
  refine ⟨arccos (13 / 14), π / 3 - arccos (13 / 14), rfl, by ring, by ring, 9 / 13, ?_⟩
  have hc : cos (arccos (13 / 14 : ℝ)) = 13 / 14 := Real.cos_arccos (by norm_num) (by norm_num)
  have hs : sin (arccos (13 / 14 : ℝ)) = √(1 - (13 / 14) ^ 2) := Real.sin_arccos _
  have h27 : √(1 - (13 / 14 : ℝ) ^ 2) = 3 * √3 / 14 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    have : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  rw [show 2 * arccos (13 / 14 : ℝ) / 2 = arccos (13 / 14) by ring, Real.tan_eq_sin_div_cos, hc, hs, h27]
  have : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  push_cast
  field_simp
  nlinarith



lemma rat_to_MK (s : ℚ) (x : ℝ) (hx : x = s) : ∃ M K : ℤ, K ≠ 0 ∧ x = (M : ℝ) / K := by
  refine ⟨s.num, s.den, by exact_mod_cast s.den_nz, ?_⟩
  rw [hx, Rat.cast_def]; push_cast; rfl

/-- **Theorem 1, forward direction, NON-REPTILE part** (see the header).  Hypotheses: `hrat` is the printed Thm 5, `hThm8` is the printed Thm 8
(the tile has commensurable sides; the form `Comm alpha beta` for every labelling of the tile angles), `hnr` says the tiling is not a reptiling. -/
theorem thm1_forward_nonreptile {N : ℕ} (D : Erdos634.Draft.LaczFormal.RG.SimRD N) (T : Tri) (hreg : D.region = T.carrier)
    (hniso : ∀ i j, i ≠ j → T.angleAt i ≠ T.angleAt j)
    (hrat : (∀ l, ∃ q : ℚ, D.model.angleAt l = q * π) →
      [T.angleAt 0, T.angleAt 1, T.angleAt 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2])
    (hThm8 : ∀ α β : ℝ, [α, β, π - α - β].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] → Comm α β)
    (hnr : ¬ [T.angleAt 0, T.angleAt 1, T.angleAt 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2]) :
    ∃ A B C : ℝ, [A, B, C].Perm [T.angleAt 0, T.angleAt 1, T.angleAt 2] ∧
      (C4 A B C ∨ C5 A B C ∨ C6 A B C ∨ C7core A B C ∨ C8 A B C) := by
  rcases thm11 D T hreg hniso hrat with h | ⟨α, β, hirr, hinc, sh, hp⟩
  · exact absurd h hnr
  have mem : ∀ x ∈ [α, β, π - α - β], 0 < x := by
    intro x hx
    have := hp.subset hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h <;> rw [h] <;> exact Erdos634.MarchFlank.cornerAngle_pos D.model _
  have hα : 0 < α := mem α (by simp)
  have hβ : 0 < β := mem β (by simp)
  have hγ : 0 < π - α - β := mem _ (by simp)
  have hComm := hThm8 α β hp
  rcases sh with ⟨hrel, h | h⟩ | ⟨hrel, h | h | h | h⟩
  · -- Group 1: (alpha, 2 alpha, 2 beta): case (6)
    obtain ⟨⟨q1, h1⟩, ⟨q2, h2⟩⟩ := hComm
    have hsγ : 0 < sin (π - α - β) := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
    have hsa : (q1 : ℝ) * sin (π - α - β) = 1 * sin α := by rw [h1]; field_simp
    have hsb : (q2 : ℝ) * sin (π - α - β) = 1 * sin β := by rw [h2]; field_simp
    obtain ⟨s, hs⟩ := (prop9 hα hβ one_pos hrel hsa hsb).mp ⟨⟨q1, by simp⟩, ⟨q2, by simp⟩⟩
    exact ⟨α, 2 * α, 2 * β, h.symm, Or.inr (Or.inr (Or.inl ⟨rfl, s, hs.symm⟩))⟩
  · obtain ⟨⟨q1, h1⟩, ⟨q2, h2⟩⟩ := hComm
    have hsγ : 0 < sin (π - α - β) := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
    have hsa : (q1 : ℝ) * sin (π - α - β) = 1 * sin α := by rw [h1]; field_simp
    have hsb : (q2 : ℝ) * sin (π - α - β) = 1 * sin β := by rw [h2]; field_simp
    obtain ⟨s, hs⟩ := (prop9 hα hβ one_pos hrel hsa hsb).mp ⟨⟨q1, by simp⟩, ⟨q2, by simp⟩⟩
    obtain ⟨M, K, hK, hMK⟩ := rat_to_MK (2 * s) (2 * sin (2 * α / 4)) (by
      rw [show 2 * α / 4 = α / 2 by ring, hs]; push_cast; ring)
    exact ⟨2 * α, β, α + β, h.symm, Or.inr (Or.inr (Or.inr (Or.inl ⟨by ring, M, K, hK, hMK⟩)))⟩
  all_goals
    have hs3 : α + β = π / 3 := by linarith
    have c1 := (prop10_comm_iff (Or.inl hs3)).mp hComm
    have c2 := (prop10_cond_iff hα (by linarith)).mp c1
  · exact ⟨α, 2 * α, 3 * β, h.symm, Or.inr (Or.inl ⟨rfl, c2⟩)⟩
  · exact ⟨α, 2 * β, 2 * α + β, h.symm, Or.inr (Or.inr (Or.inr (Or.inr ⟨by ring, c2⟩)))⟩
  · exact ⟨α, α + 2 * β, α + β,
      ((List.Perm.cons α (List.Perm.swap (α + β) (α + 2 * β) [])).trans h.symm),
      Or.inl ⟨hs3, c2⟩⟩
  · obtain ⟨⟨p, hpp⟩, ⟨q, hqq⟩⟩ := c1
    refine ⟨2 * α, 2 * β, α + β, h.symm, Or.inl ⟨hs3, p / q, ?_⟩⟩
    rw [show 2 * α / 2 = α by ring, Real.tan_eq_sin_div_cos]
    push_cast
    rw [hpp, hqq, mul_div_assoc]

#print axioms Erdos634.Draft.BeesonOther633G.thm1_forward_nonreptile
#print axioms Erdos634.Draft.BeesonOther633G.ctl_143_C4
#print axioms Erdos634.Draft.BeesonOther633G.ctl_28_C7
#print axioms Erdos634.Draft.BeesonOther633G.ctl_C2

end Erdos634.Draft.BeesonOther633G
