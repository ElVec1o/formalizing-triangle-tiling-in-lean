import Erdos634.Draft.LaczFormalDM140T53e

/-!
# Laczkovich, Discrete Math. 140 (1995), Theorem 5.3, VERBATIM statement

NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.3), Beeson-Zhang, Beeson-Rosu.
Formalization debt, not progress on the /goal outcomes.

Printed (p. 93): "Let the angles of the triangle `T` be rational multiples of `pi`.  If `T` is not equilateral then `s(T) <= 4` and `c(T) <= 2`.
More exactly, if `T` is not isosceles or it is the isosceles right triangle then `c(T) = 1`, and if `T` is isosceles but neither right nor
equilateral then `c(T) = 2`."

`thm53_verbatim` states exactly this: the hypothesis is "every angle is a rational multiple of `pi`" (not the ratio form `CommAngles`),
"not equilateral" is `¬ EquilSides T` (not all three sides equal, a statement about SIDES), "isosceles" is `IsoSides T` (two equal sides),
"right" is `RightTri T`.  Bridges proved here: `commAngles_of_rat`, `equilSides_iff_angles`.  `s(T)`, `c(T)` are `T51i14.sT`, `cT`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal Erdos634.Laczkovich9

namespace Erdos634.Laczkovich9

/-- all three sides equal (every vertex is an apex of two equal sides). -/
def EquilSides (T : Tri) : Prop := ∀ v : Fin 3, dist (T.pts v) (T.pts (v + 1)) = dist (T.pts v) (T.pts (v + 2))

/-- angles that are rational multiples of `pi` (the printed hypothesis). -/
def RatAngles (T : Tri) : Prop := ∀ k : Fin 3, ∃ q : ℚ, T.angleAt k = (q : ℝ) * Real.pi

theorem commAngles_of_rat (T : Tri) (h : RatAngles T) : CommAngles T := by
  intro i j
  obtain ⟨qi, hi⟩ := h i
  obtain ⟨qj, hj⟩ := h j
  have hp := Real.pi_pos
  have pj : 0 < T.angleAt j := Erdos634.MarchFlank.cornerAngle_pos T j
  have hq : (qj : ℝ) ≠ 0 := by
    intro h0; rw [hj, h0] at pj; simp at pj
  have hq' : qj ≠ 0 := by exact_mod_cast hq
  refine ⟨qi / qj, ?_⟩
  rw [hi, hj]; push_cast; field_simp

theorem equilSides_iff_angles (T : Tri) : EquilSides T ↔ ∀ k : Fin 3, T.angleAt k = Real.pi / 3 := by
  have hs := T.angleAt_sum
  have hp := Real.pi_pos
  constructor
  · intro h
    have e : ∀ v : Fin 3, T.angleAt (v + 1) = T.angleAt (v + 2) := fun v => (iso_sides_iff_angles T v).mp (h v)
    have e0 := e 0; have e1 := e 1; have e2 := e 2
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at e0 e1 e2
    intro k
    simp [Fin.sum_univ_three] at hs
    fin_cases k <;> simp <;> linarith
  · intro h v
    refine (iso_sides_iff_angles T v).mpr ?_
    rw [h, h]

/-- **Laczkovich 1995 Thm 5.3, verbatim.** -/
theorem thm53_verbatim (T : Tri) (hrat : RatAngles T) (hneq : ¬ EquilSides T) :
    Erdos634.Draft.LaczFormal.T51i14.sT T ≤ 4 ∧ cT T ≤ 2 ∧
    ((¬ IsoSides T ∨ (IsoSides T ∧ RightTri T)) → cT T = 1) ∧
    ((IsoSides T ∧ ¬ RightTri T) → cT T = 2) := by
  have hne : ∃ k, T.angleAt k ≠ Real.pi / 3 := by
    by_contra hc
    push_neg at hc
    exact hneq ((equilSides_iff_angles T).mpr hc)
  obtain ⟨hs, hc, h1, h2, h3⟩ := thm53_printed T (commAngles_of_rat T hrat) hne
  refine ⟨hs, hc, ?_, fun ⟨hi, hr⟩ => h3 hi hr⟩
  rintro (hn | ⟨hi, hr⟩)
  · exact h1 hn
  · exact h2 hi hr

end Erdos634.Laczkovich9

#print axioms Erdos634.Laczkovich9.commAngles_of_rat
#print axioms Erdos634.Laczkovich9.equilSides_iff_angles
#print axioms Erdos634.Laczkovich9.thm53_verbatim
