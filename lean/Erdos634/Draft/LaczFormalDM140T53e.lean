import Erdos634.Draft.LaczFormalDM140T53d

/-!
# Laczkovich, Discrete Math. 140 (1995), Theorem 5.3, in the printed form (sides, not apex labelling)

NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.3), Beeson-Zhang, Beeson-Rosu.
Formalization debt, not progress on the /goal outcomes.  Register row V24.

Printed: "Let the angles of the triangle `T` be rational multiples of `pi`.  If `T` is not equilateral then `s(T) <= 4` and `c(T) <= 2`.  More exactly, if
`T` is not isosceles or it is the isosceles right triangle then `c(T) = 1`, and if `T` is isosceles but neither right nor equilateral then `c(T) = 2`."
Here "isosceles" is `IsoSides T` (two equal SIDES, any vertex as apex), "right" is `RightTri T`, "not equilateral" is `hne`.
`iso_sides_iff_angles`: equal sides at the apex `v` iff equal angles at the other two vertices (so the earlier angle-based statements agree).
`thm53_printed` is `T53d.thm53_full_any` re-read side-wise; `thm53_printed_wit` instantiates every clause on the (30,30,120) triangle.
NOT done here (recorded): re-pointing `T51i14.thm53_sT_le_four` (via `shape_cases`) from the weaker `thm51_similar` to `thm51_similar_printed`;
`s(T) <= 4` is therefore still the old proof's output (statement identical).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal Erdos634.Laczkovich9

namespace Erdos634.Laczkovich9

/-- two equal sides (some vertex is an apex). -/
def IsoSides (T : Tri) : Prop := ∃ v : Fin 3, dist (T.pts v) (T.pts (v + 1)) = dist (T.pts v) (T.pts (v + 2))

/-- a right angle. -/
def RightTri (T : Tri) : Prop := ∃ k : Fin 3, T.angleAt k = Real.pi / 2

theorem angleAt_lt_pi (T : Tri) (k : Fin 3) : T.angleAt k < Real.pi := by
  have s := T.angleAt_sum
  have p0 : 0 < T.angleAt 0 := Erdos634.MarchFlank.cornerAngle_pos T 0
  have p1 : 0 < T.angleAt 1 := Erdos634.MarchFlank.cornerAngle_pos T 1
  have p2 : 0 < T.angleAt 2 := Erdos634.MarchFlank.cornerAngle_pos T 2
  fin_cases k <;> simp <;> linarith

theorem iso_sides_iff_angles (T : Tri) (v : Fin 3) :
    dist (T.pts v) (T.pts (v + 1)) = dist (T.pts v) (T.pts (v + 2)) ↔ T.angleAt (v + 1) = T.angleAt (v + 2) := by
  have f1 : ∀ k : Fin 3, k + 1 + 1 = k + 2 := by decide
  have f2 : ∀ k : Fin 3, k + 1 + 2 = k := by decide
  have f3 : ∀ k : Fin 3, k + 2 + 1 = k := by decide
  have f4 : ∀ k : Fin 3, k + 2 + 2 = k + 1 := by decide
  have e1 : T.angleAt (v + 1) = EuclideanGeometry.angle (V := Plane) (T.pts v) (T.pts (v + 1)) (T.pts (v + 2)) := by
    unfold Tri.angleAt cornerAngle
    rw [f1, f2]; exact EuclideanGeometry.angle_comm _ _ _
  have e2 : T.angleAt (v + 2) = EuclideanGeometry.angle (V := Plane) (T.pts v) (T.pts (v + 2)) (T.pts (v + 1)) := by
    unfold Tri.angleAt cornerAngle
    rw [f3, f4]
  rw [e1, e2]
  constructor
  · exact EuclideanGeometry.angle_eq_angle_of_dist_eq
  · intro h
    refine EuclideanGeometry.dist_eq_of_angle_eq_angle_of_angle_ne_pi h ?_
    have := angleAt_lt_pi T v
    have e0 : T.angleAt v = EuclideanGeometry.angle (V := Plane) (T.pts (v + 1)) (T.pts v) (T.pts (v + 2)) := rfl
    rw [← e0]; exact this.ne

theorem iso_angles_apex (T : Tri) (i j : Fin 3) (hij : i ≠ j) (h : T.angleAt i = T.angleAt j) : IsoSides T := by
  have key : ∀ i j : Fin 3, i ≠ j → ∃ v : Fin 3, (i = v + 1 ∧ j = v + 2) ∨ (i = v + 2 ∧ j = v + 1) := by decide
  obtain ⟨v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := key i j hij
  · exact ⟨v, (iso_sides_iff_angles T v).mpr h⟩
  · exact ⟨v, (iso_sides_iff_angles T v).mpr h.symm⟩

/-- **Laczkovich 1995 Thm 5.3 as printed** (isosceles = two equal sides). -/
theorem thm53_printed (T : Tri) (hcomm : CommAngles T) (hne : ∃ k, T.angleAt k ≠ Real.pi / 3) :
    Erdos634.Draft.LaczFormal.T51i14.sT T ≤ 4 ∧ cT T ≤ 2 ∧
    (¬ IsoSides T → cT T = 1) ∧ (IsoSides T → RightTri T → cT T = 1) ∧ (IsoSides T → ¬ RightTri T → cT T = 2) := by
  obtain ⟨-, hs, -, hc, hscal, hright, hiso⟩ := thm53_full_any T hcomm hne
  have hp := Real.pi_pos
  have hsum := T.angleAt_sum
  refine ⟨hs, hc, ?_, ?_, ?_⟩
  · intro hn
    apply hscal
    intro i j hij hEq
    exact hn (iso_angles_apex T i j hij hEq)
  · rintro ⟨v, hv⟩ ⟨k, hk⟩
    have hb := (iso_sides_iff_angles T v).mp hv
    apply hright
    have hk3 : k = v ∨ k = v + 1 ∨ k = v + 2 :=
      (by decide : ∀ k v : Fin 3, k = v ∨ k = v + 1 ∨ k = v + 2) k v
    have rot : T.angleAt v + T.angleAt (v + 1) + T.angleAt (v + 2) = Real.pi := by
      have : ∀ v : Fin 3, T.angleAt v + T.angleAt (v + 1) + T.angleAt (v + 2) = Real.pi := by
        intro v
        have := hsum
        fin_cases v <;> simp <;> linarith
      exact this v
    have p1 : 0 < T.angleAt (v + 1) := Erdos634.MarchFlank.cornerAngle_pos T (v + 1)
    have p2 : 0 < T.angleAt (v + 2) := Erdos634.MarchFlank.cornerAngle_pos T (v + 2)
    have p0 : 0 < T.angleAt v := Erdos634.MarchFlank.cornerAngle_pos T v
    refine ⟨Equiv.addRight (v + 1), ?_, ?_, ?_⟩
    · show T.angleAt (0 + (v + 1)) = _
      rw [zero_add]
      rcases hk3 with h | h | h
      · rw [h] at hk; linarith
      · rw [h] at hk; linarith
      · rw [h] at hk; linarith
    · show T.angleAt (1 + (v + 1)) = _
      have : (1 : Fin 3) + (v + 1) = v + 2 := (perm_apex v).2.2
      rw [this]
      rcases hk3 with h | h | h
      · rw [h] at hk; linarith
      · rw [h] at hk; linarith
      · rw [h] at hk; linarith
    · show T.angleAt (2 + (v + 1)) = _
      rw [(perm_apex v).1]
      rcases hk3 with h | h | h
      · rw [h] at hk; linarith
      · rw [h] at hk; linarith
      · rw [h] at hk; linarith
  · rintro ⟨v, hv⟩ hnr
    have hb := (iso_sides_iff_angles T v).mp hv
    have hsum' : T.angleAt v + T.angleAt (v + 1) + T.angleAt (v + 2) = Real.pi := by
      have := T.angleAt_sum
      fin_cases v <;> simp <;> linarith
    refine hiso v hv ?_ ?_
    · intro h4
      apply hnr
      exact ⟨v, by linarith⟩
    · intro h3
      obtain ⟨k, hk⟩ := hne
      apply hk
      have : T.angleAt v = Real.pi / 3 := by linarith
      have hk3 : k = v ∨ k = v + 1 ∨ k = v + 2 :=
        (by decide : ∀ k v : Fin 3, k = v ∨ k = v + 1 ∨ k = v + 2) k v
      rcases hk3 with h | h | h
      · rw [h]; exact this
      · rw [h]; exact h3
      · rw [h, ← hb]; exact h3

theorem not_right_of_iso (T : Tri) (v : Fin 3) (hv : dist (T.pts v) (T.pts (v + 1)) = dist (T.pts v) (T.pts (v + 2)))
    (hb4 : T.angleAt (v + 1) ≠ Real.pi / 4) : ¬ RightTri T := by
  rintro ⟨k, hk⟩
  have hb := (iso_sides_iff_angles T v).mp hv
  have rot : T.angleAt v + T.angleAt (v + 1) + T.angleAt (v + 2) = Real.pi := by
    have := T.angleAt_sum
    fin_cases v <;> simp <;> linarith
  have p1 : 0 < T.angleAt (v + 1) := Erdos634.MarchFlank.cornerAngle_pos T (v + 1)
  have p2 : 0 < T.angleAt (v + 2) := Erdos634.MarchFlank.cornerAngle_pos T (v + 2)
  have p0 : 0 < T.angleAt v := Erdos634.MarchFlank.cornerAngle_pos T v
  have hk3 : k = v ∨ k = v + 1 ∨ k = v + 2 :=
    (by decide : ∀ k v : Fin 3, k = v ∨ k = v + 1 ∨ k = v + 2) k v
  rcases hk3 with h | h | h
  · rw [h] at hk; exact hb4 (by linarith)
  · rw [h] at hk; linarith
  · rw [h] at hk; linarith

/-- **Non-vacuity of the `c(T) = 2` clause of `thm53_printed`**: the (30,30,120) triangle `witTri 0` satisfies every hypothesis
(commensurable angles, not equilateral, two equal sides, not right), and the conclusion `cT = 2` is obtained from `thm53_printed`. -/
theorem thm53_printed_wit :
    (CommAngles (witTri 0) ∧ (∃ k, (witTri 0).angleAt k ≠ Real.pi / 3) ∧ IsoSides (witTri 0) ∧ ¬ RightTri (witTri 0)) ∧
    cT (witTri 0) = 2 := by
  obtain ⟨hiso, hcomm, h4, h3, hc⟩ := witness_any 0
  have hne : ∃ k, (witTri 0).angleAt k ≠ Real.pi / 3 := ⟨0 + 1, h3⟩
  have hIso : IsoSides (witTri 0) := ⟨0, hiso⟩
  have hnr : ¬ RightTri (witTri 0) := not_right_of_iso _ 0 hiso h4
  exact ⟨⟨hcomm, hne, hIso, hnr⟩, (thm53_printed _ hcomm hne).2.2.2.2 hIso hnr⟩

end Erdos634.Laczkovich9

#print axioms Erdos634.Laczkovich9.iso_sides_iff_angles
#print axioms Erdos634.Laczkovich9.thm53_printed
#print axioms Erdos634.Laczkovich9.thm53_printed_wit
