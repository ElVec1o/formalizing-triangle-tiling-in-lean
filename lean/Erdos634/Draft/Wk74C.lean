import Mathlib
import Erdos634.Draft.Wk74A
import Erdos634.Draft.Wk74B
import Erdos634.Draft.Wk28SimpleIndep
import Erdos634.Draft.Wk22EquiInf

/-!
# Wk74C: the Introduction of Laczkovich, Discrete Math. 140 (1995), as one theorem (2026-11-28)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: M. Laczkovich, "Tilings of triangles", Discrete Math. 140 (1995) 79-94, section 1.

Printed: "A triangle will be called simple if, whenever we decompose it into finitely many similar triangles, the pieces are always
similar to the original.  For example, if the angles of a triangle are linearly independent over the rationals then it is simple.  On the
other hand, we shall say that a triangle is abundant if it can be dissected into congruent triangles which are not similar to the
original.  For example, every isosceles triangle, except the isosceles right triangle, is abundant.  The isosceles right triangle is
neither abundant nor simple.  ... s(T) ... c(T) ... Obviously, c(T) <= s(T) for every triangle.  The triangle T is simple if s(T) = 1
and is abundant if c(T) > 1.  In this paper we shall prove that (i) s(T) <= 6 for every non-equilateral triangle; (ii) c(T) = 6 for
infinitely many triangles and (iii) c(T) = infinity if T is equilateral."
`s(T)`, `c(T)` are the cardinalities (`Set.encard`, so that `infinity` is a value) of `sSet T`, `cSet T`: the sets of similarity classes
(unordered angle triples) of the triangle `Delta` such that `T` is dissected into finitely many triangles similar to `Delta`, resp. into
finitely many CONGRUENT triangles similar to `Delta`.
`simple_iff`, `abundant_iff` check the two printed definitions against `s(T) = 1` and `c(T) > 1`.
`dm_intro` is the conjunction of the claims.  The sentences about the equilateral triangle (rational triangle with an angle `pi/3` or
`2 pi/3`) are Theorem 3.1 / Lemma 3.2 / Theorem 5.4, formalized elsewhere; the survey sentences about reptiles (cited from [1], [5])
and the "6 k^2" remark are not part of this theorem.
-/

open scoped Classical
open EuclideanGeometry Erdos634.Geometry Erdos634.LaczL35 Erdos634.Laczkovich9 Erdos634.Laczkovich9x
open Erdos634.Draft.LaczFormal.RG (SimRD)
open Erdos634.Draft.LaczFormal.T51i14 (sSet sT)
open Erdos634.Draft.Wk22Abundant (Abundant)

namespace Erdos634.Draft.Wk74

/-- the printed `simple`: `s(T) = 1`. -/
def Simple (T : Tri) : Prop := (sSet T).encard = 1

/-- the printed definition: whenever `T` is decomposed into finitely many similar triangles, the pieces are similar to `T`. -/
theorem simple_iff (T : Tri) :
    Simple T ↔ ∀ (N : ℕ) (D : SimRD N), D.region = T.carrier → shape D.model = shape T := by
  unfold Simple
  rw [Set.encard_eq_one]
  constructor
  · rintro ⟨x, hx⟩ N D hD
    have h1 : shape D.model ∈ sSet T := ⟨N, D, hD, rfl⟩
    have h2 := self_mem_sSet' T
    rw [hx] at h1 h2
    exact (Set.mem_singleton_iff.mp h1).trans (Set.mem_singleton_iff.mp h2).symm
  · intro h
    refine ⟨shape T, Set.eq_singleton_iff_unique_mem.mpr ⟨self_mem_sSet' T, ?_⟩⟩
    rintro m ⟨N, D, hD, rfl⟩
    exact h N D hD

/-- the printed definition: `T` is dissected into congruent triangles which are not similar to `T`. -/
theorem abundant_iff (T : Tri) :
    Abundant T ↔ ∃ (N : ℕ) (D : CongruentDissection N), D.target = T ∧ shape D.model ≠ shape T := by
  unfold Abundant
  rw [Set.one_lt_encard_iff]
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    by_cases h : a = shape T
    · obtain ⟨N, D, hD, hm⟩ := hb
      exact ⟨N, D, hD, by rw [hm, ← h]; exact hab.symm⟩
    · obtain ⟨N, D, hD, hm⟩ := ha
      exact ⟨N, D, hD, by rw [hm]; exact h⟩
  · rintro ⟨N, D, hD, hne⟩
    exact ⟨shape D.model, shape T, ⟨N, D, hD, rfl⟩, self_mem_cSet T, hne⟩

/-- an isosceles triangle (apex `v`) is the isosceles right triangle iff a base angle is `pi/4`. -/
theorem isRightIso_iff_base (T : Tri) (v : Fin 3)
    (hiso : dist (T.pts v) (T.pts (v + 1)) = dist (T.pts v) (T.pts (v + 2))) :
    IsRightIso T ↔ T.angleAt (v + 1) = Real.pi / 4 := by
  have hpi := Real.pi_pos
  have f1 : ∀ x : Fin 3, x + 1 + 2 = x := by decide
  have f2 : ∀ x : Fin 3, x + 2 + 1 = x := by decide
  have f3 : ∀ x : Fin 3, x + 1 + 1 = x + 2 := by decide
  have f4 : ∀ x : Fin 3, x + 2 + 2 = x + 1 := by decide
  have base : T.angleAt (v + 1) = T.angleAt (v + 2) := by
    have h := EuclideanGeometry.angle_eq_angle_of_dist_eq (V := Plane) (P := Plane) hiso
    have u1 : T.angleAt (v + 1) = ∠ (T.pts (v + 2)) (T.pts (v + 1)) (T.pts v) := by
      show ∠ (T.pts (v + 1 + 1)) (T.pts (v + 1)) (T.pts (v + 1 + 2)) = _
      rw [f3, f1]
    have u2 : T.angleAt (v + 2) = ∠ (T.pts v) (T.pts (v + 2)) (T.pts (v + 1)) := by
      show ∠ (T.pts (v + 2 + 1)) (T.pts (v + 2)) (T.pts (v + 2 + 2)) = _
      rw [f2, f4]
    rw [u1, u2, EuclideanGeometry.angle_comm, h]
  have hsum : T.angleAt v + T.angleAt (v + 1) + T.angleAt (v + 2) = Real.pi := by
    have s := angle_sum3 T
    fin_cases v
    · show T.angleAt 0 + T.angleAt 1 + T.angleAt 2 = _; linarith
    · show T.angleAt 1 + T.angleAt 2 + T.angleAt 0 = _; linarith
    · show T.angleAt 2 + T.angleAt 0 + T.angleAt 1 = _; linarith
  have hpos : ∀ k, 0 < T.angleAt k := fun k => Erdos634.MarchFlank.cornerAngle_pos T k
  constructor
  · rintro ⟨k, h0, h1, h2⟩
    have three : ∀ x y : Fin 3, y = x ∨ y = x + 1 ∨ y = x + 2 := by decide
    rcases three k v with h | h | h
    · rw [h]; exact h1
    · -- `v = k + 1`
      have : v + 2 = k := by rw [h]; exact f1 k
      rw [this, h0] at base hsum
      rw [base] at hsum
      have := hpos v
      linarith
    · have : v + 1 = k := by rw [h]; exact f2 k
      rw [this, h0] at base hsum
      rw [← base] at hsum
      have := hpos v
      linarith
  · intro h
    refine ⟨v, ?_, h, by rw [← base]; exact h⟩
    rw [← base, h] at hsum
    linarith

/-- **DM 140, Introduction.** -/
theorem dm_intro :
    -- linearly independent angles imply simple
    (∀ T : Tri, LinearIndependent ℚ T.angleAt → Simple T) ∧
    -- every isosceles triangle except the isosceles right triangle is abundant
    (∀ (T : Tri) (v : Fin 3), dist (T.pts v) (T.pts (v + 1)) = dist (T.pts v) (T.pts (v + 2)) →
      (Abundant T ↔ ¬ IsRightIso T)) ∧
    -- the isosceles right triangle is neither abundant nor simple
    (∀ T : Tri, IsRightIso T → ¬ Abundant T ∧ ¬ Simple T) ∧
    -- c(T) <= s(T)
    (∀ T : Tri, (cSet T).encard ≤ (sSet T).encard) ∧
    -- (i) s(T) <= 6 for every non-equilateral triangle
    (∀ T : Tri, (∃ k, T.angleAt k ≠ Real.pi / 3) → (sSet T).encard ≤ 6) ∧
    -- (ii) c(T) = 6 for infinitely many triangles (pairwise non-similar: distinct base angles in (0, pi/3))
    (∃ S : Set ℝ, S.Infinite ∧ ∀ α ∈ S, 0 < α ∧ α < Real.pi / 3 ∧
      ∃ T : Tri, HasAngles T α α (Real.pi - 2 * α) ∧ (cSet T).encard = 6) ∧
    -- (iii) c(T) = infinity if T is equilateral
    (∀ T : Tri, (∀ k, T.angleAt k = Real.pi / 3) → (cSet T).encard = ⊤) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T h
    unfold Simple
    rw [(Erdos634.Draft.Wk28SimpleIndep.simple_of_linIndep T h).2.1, Set.encard_singleton]
  · intro T v hiso
    rw [Erdos634.Draft.Wk22Abundant.isosceles_abundant_iff_any T v hiso, isRightIso_iff_base T v hiso]
  · intro T h
    obtain ⟨hf, h1⟩ := rightIso_not_simple T h
    refine ⟨rightIso_not_abundant T h, fun hs => ?_⟩
    unfold Simple at hs
    rw [← hf.cast_ncard_eq] at hs
    have e : (sSet T).ncard = 1 := by exact_mod_cast hs
    have : sT T = (sSet T).ncard := rfl
    omega
  · intro T
    exact Set.encard_le_encard (Erdos634.Draft.Wk22CSix.cSet_subset_sSet T)
  · intro T h
    obtain ⟨hf, h6⟩ := Erdos634.Draft.LaczWrapDMIntro.sT_le_six T h
    rw [← hf.cast_ncard_eq]
    have : sT T = (sSet T).ncard := rfl
    rw [this] at h6
    exact_mod_cast h6
  · refine ⟨_, thm26_infinite.1, fun α hα => ?_⟩
    obtain ⟨a0, a1, T, hT, -, hf, h6⟩ := thm26_infinite.2 α hα
    refine ⟨a0, a1, T, hT, ?_⟩
    rw [← hf.cast_ncard_eq]
    have : cT T = (cSet T).ncard := rfl
    rw [this] at h6
    exact_mod_cast h6
  · intro T h
    exact Set.Infinite.encard_eq (Erdos634.Draft.Wk22EquiInf.equilateral_c_infinite T h)

/-- control for `simple_iff` / `abundant_iff`: the definitions separate the two kinds of triangle: there is a simple triangle and a
triangle which is not simple. -/
theorem simple_both : (∃ T : Tri, Simple T) ∧ (∃ T : Tri, ¬ Simple T) := by
  constructor
  · obtain ⟨T, h⟩ := Erdos634.Draft.Wk28SimpleIndep.linIndep_witness
    exact ⟨T, dm_intro.1 T h⟩
  · exact ⟨T0, (dm_intro.2.2.1 T0 isRightIso_T0).2⟩

/-- control for `abundant`: there is an abundant isosceles triangle and a non-abundant one. -/
theorem abundant_both : (∃ T : Tri, Abundant T) ∧ (∃ T : Tri, ¬ Abundant T) := by
  constructor
  · obtain ⟨T, -, h, -⟩ := Erdos634.Draft.Wk22Abundant.abundant_witness
    exact ⟨T, h⟩
  · exact ⟨T0, (dm_intro.2.2.1 T0 isRightIso_T0).1⟩

end Erdos634.Draft.Wk74

#print axioms Erdos634.Draft.Wk74.simple_iff
#print axioms Erdos634.Draft.Wk74.abundant_iff
#print axioms Erdos634.Draft.Wk74.isRightIso_iff_base
#print axioms Erdos634.Draft.Wk74.dm_intro
#print axioms Erdos634.Draft.Wk74.simple_both
#print axioms Erdos634.Draft.Wk74.abundant_both
