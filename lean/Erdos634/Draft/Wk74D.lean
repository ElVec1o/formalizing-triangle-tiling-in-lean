import Mathlib
import Erdos634.Draft.Wk74C

/-!
# Wk74D: "infinitely many triangles" as infinitely many SIMILARITY CLASSES (Laczkovich DM 140, Theorem 2.6 and Introduction (ii))

NOTE, UNAUDITED beyond the build.  Credit: M. Laczkovich, Discrete Math. 140 (1995) 79-94.
`Wk74.thm26_infinite` gives an infinite set of base angles.  The printed words are "infinitely many isosceles triangles"; the literal
reading is that infinitely many pairwise non-similar ones exist.  Here: the set of similarity classes (`shape` = unordered angle triple) of
isosceles triangles `T` with `c(T) >= 6` (resp. `= 6`) is infinite.  Isosceles is stated on the SIDES.
* `thm26_shapes` (Theorem 2.6), `intro_ii_shapes` (Introduction (ii)).
* control: `shape_family_equilateral_excluded` (no member of the counted family is equilateral).
-/

open scoped Classical
open EuclideanGeometry Erdos634.Geometry Erdos634.LaczL35 Erdos634.Laczkovich9 Erdos634.Laczkovich9x

namespace Erdos634.Draft.Wk74

/-- isosceles, on the sides. -/
def IsIsosceles (T : Tri) : Prop := ∃ v : Fin 3, dist (T.pts v) (T.pts (v + 1)) = dist (T.pts v) (T.pts (v + 2))

theorem vang_eq_angleAt (T : Tri) (i : Fin 3) : vang T i = T.angleAt i := rfl

theorem shape_of_hasAngles (T : Tri) (x y z : ℝ) (h : HasAngles T x y z) : shape T = {x, y, z} := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  rw [shape_perm T σ]
  rw [vang_eq_angleAt] at h0 h1 h2
  rw [h0, h1, h2]

theorem isosceles_of_hasAngles (T : Tri) (a z : ℝ) (ha : a < Real.pi / 2) (h : HasAngles T a a z) : IsIsosceles T := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  have hpi := Real.pi_pos
  have key : ∀ s : Equiv.Perm (Fin 3), (s 0 + 1 = s 1 ∧ s 0 + 2 = s 2) ∨ (s 0 + 1 = s 2 ∧ s 0 + 2 = s 1) := by decide
  have f1 : ∀ x : Fin 3, x + 1 + 2 = x := by decide
  have f2 : ∀ x : Fin 3, x + 2 + 1 = x := by decide
  have f3 : ∀ x : Fin 3, x + 1 + 1 = x + 2 := by decide
  have f4 : ∀ x : Fin 3, x + 2 + 2 = x + 1 := by decide
  -- apex is `σ 2`
  have key2 : (σ 2 + 1 = σ 0 ∧ σ 2 + 2 = σ 1) ∨ (σ 2 + 1 = σ 1 ∧ σ 2 + 2 = σ 0) := by
    have k : ∀ s : Equiv.Perm (Fin 3), (s 2 + 1 = s 0 ∧ s 2 + 2 = s 1) ∨ (s 2 + 1 = s 1 ∧ s 2 + 2 = s 0) := by decide
    exact k σ
  set v := σ 2 with hv
  refine ⟨v, ?_⟩
  have base : T.angleAt (v + 1) = T.angleAt (v + 2) := by
    rcases key2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2, ← vang_eq_angleAt, ← vang_eq_angleAt, h0, h1]
    · rw [e1, e2, ← vang_eq_angleAt, ← vang_eq_angleAt, h0, h1]
  have u1 : T.angleAt (v + 1) = ∠ (T.pts (v + 2)) (T.pts (v + 1)) (T.pts v) := by
    show ∠ (T.pts (v + 1 + 1)) (T.pts (v + 1)) (T.pts (v + 1 + 2)) = _
    rw [f3, f1]
  have u2 : T.angleAt (v + 2) = ∠ (T.pts v) (T.pts (v + 2)) (T.pts (v + 1)) := by
    show ∠ (T.pts (v + 2 + 1)) (T.pts (v + 2)) (T.pts (v + 2 + 2)) = _
    rw [f2, f4]
  rw [u1, u2] at base
  have hlt : T.angleAt v < Real.pi := by
    have hs := angle_sum3 T
    have hpos : ∀ k, 0 < T.angleAt k := fun k => Erdos634.MarchFlank.cornerAngle_pos T k
    have p0 := hpos 0
    have p1 := hpos 1
    have p2 := hpos 2
    have : ∀ w : Fin 3, T.angleAt w < Real.pi := by
      intro w
      fin_cases w
      · show T.angleAt 0 < _; linarith
      · show T.angleAt 1 < _; linarith
      · show T.angleAt 2 < _; linarith
    exact this v
  apply EuclideanGeometry.dist_eq_of_angle_eq_angle_of_angle_ne_pi
  · rw [EuclideanGeometry.angle_comm, base]
  · have u : T.angleAt v = ∠ (T.pts (v + 1)) (T.pts v) (T.pts (v + 2)) := rfl
    rw [← u]
    exact hlt.ne

/-- the shape `{a, a, pi - 2a}` determines `a` for `a < pi/3` (the largest entry is `pi - 2a`). -/
theorem base_inj (a b : ℝ) (ha : a < Real.pi / 3) (hb : b < Real.pi / 3)
    (h : ({a, a, Real.pi - 2 * a} : Multiset ℝ) = {b, b, Real.pi - 2 * b}) : a = b := by
  have h1 : a ∈ ({b, b, Real.pi - 2 * b} : Multiset ℝ) := by rw [← h]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h1
  rcases h1 with h1 | h1 | h1
  · exact h1
  · exact h1
  · have h2 : b ∈ ({a, a, Real.pi - 2 * a} : Multiset ℝ) := by rw [h]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at h2
    rcases h2 with h2 | h2 | h2
    · exact h2.symm
    · exact h2.symm
    · linarith

/-- **Introduction (ii): `c(T) = 6` for infinitely many (pairwise non-similar) isosceles triangles.** -/
theorem intro_ii_shapes :
    {m : Multiset ℝ | ∃ T : Tri, shape T = m ∧ IsIsosceles T ∧ (cSet T).encard = 6}.Infinite := by
  have hinj : Set.InjOn (fun a : ℝ => ({a, a, Real.pi - 2 * a} : Multiset ℝ)) (alphaOf '' {r : ℚ | Adm r}) := by
    intro a ha b hb h
    exact base_inj a b (thm26_infinite.2 a ha).2.1 (thm26_infinite.2 b hb).2.1 h
  refine (thm26_infinite.1.image hinj).mono ?_
  rintro m ⟨a, ha, rfl⟩
  obtain ⟨a0, a1, T, hT, -, hf, h6⟩ := thm26_infinite.2 a ha
  have hpi := Real.pi_pos
  refine ⟨T, shape_of_hasAngles T _ _ _ hT, isosceles_of_hasAngles T a _ (by linarith) hT, ?_⟩
  rw [← hf.cast_ncard_eq]
  have : cT T = (cSet T).ncard := rfl
  rw [this] at h6
  exact_mod_cast h6

/-- **Theorem 2.6: there are infinitely many (pairwise non-similar) isosceles triangles with `c(T) >= 6`.** -/
theorem thm26_shapes :
    {m : Multiset ℝ | ∃ T : Tri, shape T = m ∧ IsIsosceles T ∧ (6 : ℕ∞) ≤ (cSet T).encard}.Infinite := by
  refine intro_ii_shapes.mono ?_
  rintro m ⟨T, h1, h2, h3⟩
  exact ⟨T, h1, h2, h3.ge⟩

/-- control: an equilateral triangle has `c = infinity`, so none is counted by `intro_ii_shapes`. -/
theorem equilateral_not_counted (T : Tri) (h : ∀ k, T.angleAt k = Real.pi / 3) : (cSet T).encard ≠ 6 := by
  rw [dm_intro.2.2.2.2.2.2 T h]
  decide

end Erdos634.Draft.Wk74

#print axioms Erdos634.Draft.Wk74.isosceles_of_hasAngles
#print axioms Erdos634.Draft.Wk74.base_inj
#print axioms Erdos634.Draft.Wk74.intro_ii_shapes
#print axioms Erdos634.Draft.Wk74.thm26_shapes
#print axioms Erdos634.Draft.Wk74.equilateral_not_counted
