import Mathlib
import Erdos634.Draft.LaczFormalDM140T53d
import Erdos634.Draft.LaczFormal32e3
import Erdos634.Draft.LaczFormalL35Print

/-!
# Wk22Abundant: DM 140 (1995), Introduction: "every isosceles triangle except the isosceles right triangle is abundant" (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Laczkovich (Discrete Math. 140 (1995), Introduction and Theorem 5.3), Beeson-Zhang.  Row: DM-Intro-a (the words "abundant" / "isosceles right triangle is not abundant").
`Abundant T` is the printed `c(T) > 1`, stated with `encard` (the Lean `ncard` of an infinite set is `0`).

* `isosceles_two_shapes`: for an isosceles `T` (apex at vertex 2) the classes `shape T` (the triangle itself) and `{alpha, pi/2, pi/2 - alpha}` (its altitude halves)
  lie in `cSet T`.  No rationality of the angles is used (the existing `thm53_cT_isosceles` carries `CommAngles`).
* `isosceles_abundant_iff`: for such `T`: `Abundant T <-> T.angleAt 0 <> pi/4` (the base angle is not `pi/4`, i.e. `T` is not the isosceles right triangle).
  The direction "right isosceles is not abundant" is `thm53_cT_right_isosceles` (`cSet T = {shape T}`).
* `isosceles_abundant_iff_any`: the same with the apex at any vertex `v` (relabelling).
* Witnesses: `abundant_witness` (`witTri 2`, the `(30,30,120)` triangle: isosceles, not right, abundant) and `not_abundant_witness` (the right isosceles triangle `tile1`
  is not abundant): both sides of the iff are inhabited.
NOT done (named): "the isosceles right triangle is not simple" (needs `s(T) >= 2`, a dissection of the right isosceles triangle into similar copies of a triangle of another
shape: Theorem 4.1/5.3 content, not extracted).
-/

open scoped Classical
open EuclideanGeometry Erdos634.Geometry Erdos634.Laczkovich9

namespace Erdos634.Draft.Wk22Abundant

/-- the printed `c(T) > 1`. -/
def Abundant (T : Tri) : Prop := 1 < (cSet T).encard

theorem isosceles_two_shapes (T : Tri) (hiso : dist (T.pts 2) (T.pts 0) = dist (T.pts 2) (T.pts 1)) :
    shape T ∈ cSet T ∧ ({T.angleAt 0, Real.pi / 2, Real.pi / 2 - T.angleAt 0} : Multiset ℝ) ∈ cSet T := by
  refine ⟨self_mem_cSet T, ?_⟩
  obtain ⟨D, hDt, hDm⟩ := isosceles_split T hiso
  obtain ⟨a0, a1, a2⟩ := isosceles_split_angles T hiso
  refine ⟨2, D, hDt, ?_⟩
  show shape D.model = _
  rw [hDm]
  unfold shape
  rw [a0, a1, a2]

theorem isosceles_shapes_ne (T : Tri) (hiso : dist (T.pts 2) (T.pts 0) = dist (T.pts 2) (T.pts 1))
    (hr : T.angleAt 0 ≠ Real.pi / 4) :
    shape T ≠ ({T.angleAt 0, Real.pi / 2, Real.pi / 2 - T.angleAt 0} : Multiset ℝ) := by
  obtain ⟨b1, b2⟩ := iso_base_angles T hiso
  have hpos2 := Erdos634.MarchFlank.cornerAngle_pos T 2
  have hpi := Real.pi_pos
  have hsT : shape T = {T.angleAt 0, T.angleAt 0, Real.pi - 2 * T.angleAt 0} := by
    unfold shape; rw [b1, b2]
  have hlt : T.angleAt 0 < Real.pi / 2 := by
    have : 0 < T.angleAt 2 := hpos2
    rw [b2] at this; linarith
  intro h
  have hmem : Real.pi / 2 ∈ shape T := by
    rw [h]; simp
  rw [hsT] at hmem
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
  rcases hmem with h1 | h1 | h1
  · linarith
  · linarith
  · apply hr; linarith

/-- **`T` isosceles (apex at vertex 2) is abundant iff it is not the isosceles right triangle.** -/
theorem isosceles_abundant_iff (T : Tri) (hiso : dist (T.pts 2) (T.pts 0) = dist (T.pts 2) (T.pts 1)) :
    Abundant T ↔ T.angleAt 0 ≠ Real.pi / 4 := by
  constructor
  · intro hab hq
    obtain ⟨b1, b2⟩ := iso_base_angles T hiso
    have hpi := Real.pi_pos
    have hcomm : Erdos634.Draft.LaczFormal.CommAngles T := by
      rw [Erdos634.Draft.LaczFormal.commAngles_iff]
      intro k
      fin_cases k
      · exact ⟨1 / 4, by show T.angleAt 0 = _; rw [hq]; push_cast; ring⟩
      · exact ⟨1 / 4, by show T.angleAt 1 = _; rw [b1, hq]; push_cast; ring⟩
      · exact ⟨1 / 2, by show T.angleAt 2 = _; rw [b2, hq]; push_cast; ring⟩
    have hset := (thm53_cT_right_isosceles T hcomm ⟨1, by simpa using hq, by simpa using (b1.trans hq),
      by simpa using (by rw [b2, hq]; ring : T.angleAt 2 = Real.pi / 2)⟩).1
    unfold Abundant at hab
    rw [hset, Set.encard_singleton] at hab
    exact lt_irrefl _ hab
  · intro hr
    obtain ⟨h1, h2⟩ := isosceles_two_shapes T hiso
    have hne := isosceles_shapes_ne T hiso hr
    unfold Abundant
    have hpair : ({shape T, ({T.angleAt 0, Real.pi / 2, Real.pi / 2 - T.angleAt 0} : Multiset ℝ)} : Set (Multiset ℝ)).encard = 2 :=
      Set.encard_pair hne
    have hsub : ({shape T, ({T.angleAt 0, Real.pi / 2, Real.pi / 2 - T.angleAt 0} : Multiset ℝ)} : Set (Multiset ℝ)) ⊆ cSet T := by
      intro m hm
      rcases hm with rfl | rfl
      · exact h1
      · exact h2
    have := Set.encard_le_encard hsub
    rw [hpair] at this
    exact lt_of_lt_of_le (by norm_num) this

/-- the same, apex at ANY vertex `v` (relabelling). -/
theorem isosceles_abundant_iff_any (T : Tri) (v : Fin 3)
    (hiso : dist (T.pts v) (T.pts (v + 1)) = dist (T.pts v) (T.pts (v + 2))) :
    Abundant T ↔ T.angleAt (v + 1) ≠ Real.pi / 4 := by
  obtain ⟨h2, h0, h1⟩ := perm_apex v
  set σ : Equiv.Perm (Fin 3) := Equiv.addRight (v + 1) with hσ
  have s2 : σ 2 = v := h2
  have s0 : σ 0 = v + 1 := h0
  have s1 : σ 1 = v + 2 := h1
  have hi' : dist ((T.relabel σ).pts 2) ((T.relabel σ).pts 0) = dist ((T.relabel σ).pts 2) ((T.relabel σ).pts 1) := by
    simp only [Tri.relabel_pts, s2, s0, s1]; exact hiso
  have := isosceles_abundant_iff (T.relabel σ) hi'
  unfold Abundant at this ⊢
  rw [cSet_relabel, aar, s0] at this
  exact this

/-- **Witness, abundant side**: `witTri 2` (the `(30,30,120)` triangle, apex at vertex 2) is an isosceles triangle, not right, and abundant. -/
theorem abundant_witness : ∃ T : Tri, (dist (T.pts 2) (T.pts 0) = dist (T.pts 2) (T.pts 1)) ∧ Abundant T ∧ T.angleAt 0 ≠ Real.pi / 4 := by
  obtain ⟨hiso, hc, hr, he, -⟩ := witness_any 2
  have e1 : (2 : Fin 3) + 1 = 0 := by decide
  have e2 : (2 : Fin 3) + 2 = 1 := by decide
  rw [e1, e2] at hiso
  rw [e1] at hr
  exact ⟨witTri 2, hiso, (isosceles_abundant_iff (witTri 2) hiso).mpr hr, hr⟩

/-- **Witness, non-abundant side**: the right isosceles triangle `tile1` (angles `pi/4, pi/2, pi/4`, apex at vertex 1) is NOT abundant. -/
theorem not_abundant_witness : ∃ T : Tri, ¬ Abundant T := by
  refine ⟨Erdos634.Draft.CaseALemmaHPiFour.tile1, ?_⟩
  have g0 := Erdos634.Draft.LaczFormal.RG.tile1_angleAt0
  have g1 := Erdos634.Draft.LaczFormal.RG.tile1_angleAt1
  have g2 := Erdos634.Draft.LaczFormal.RG.tile1_angleAt2
  have hpi := Real.pi_pos
  have hiso : dist (Erdos634.Draft.CaseALemmaHPiFour.tile1.pts 1) (Erdos634.Draft.CaseALemmaHPiFour.tile1.pts (1 + 1))
      = dist (Erdos634.Draft.CaseALemmaHPiFour.tile1.pts 1) (Erdos634.Draft.CaseALemmaHPiFour.tile1.pts (1 + 2)) := by
    have e1 : (1 : Fin 3) + 1 = 2 := by decide
    have e2 : (1 : Fin 3) + 2 = 0 := by decide
    rw [e1, e2]
    set S := Erdos634.Draft.CaseALemmaHPiFour.tile1 with hS
    have h : ∠ (S.pts 1) (S.pts 2) (S.pts 0) = ∠ (S.pts 1) (S.pts 0) (S.pts 2) := by
      rw [Erdos634.LaczL35.ang2, ← Erdos634.LaczL35.vang0]
      exact (g2.trans g0.symm : S.angleAt 2 = S.angleAt 0)
    have hne : ∠ (S.pts 2) (S.pts 1) (S.pts 0) ≠ Real.pi := by
      have : ∠ (S.pts 2) (S.pts 1) (S.pts 0) = S.angleAt 1 := (Erdos634.LaczL35.vang1 S).symm
      rw [this, g1]; intro h; linarith
    exact EuclideanGeometry.dist_eq_of_angle_eq_angle_of_angle_ne_pi h hne
  have := isosceles_abundant_iff_any Erdos634.Draft.CaseALemmaHPiFour.tile1 1 hiso
  intro hab
  have h2 := this.mp hab
  have e : (1 : Fin 3) + 1 = 2 := by decide
  rw [e, g2] at h2
  exact h2 rfl

end Erdos634.Draft.Wk22Abundant

#print axioms Erdos634.Draft.Wk22Abundant.isosceles_two_shapes
#print axioms Erdos634.Draft.Wk22Abundant.isosceles_shapes_ne
#print axioms Erdos634.Draft.Wk22Abundant.isosceles_abundant_iff
#print axioms Erdos634.Draft.Wk22Abundant.isosceles_abundant_iff_any
#print axioms Erdos634.Draft.Wk22Abundant.abundant_witness
#print axioms Erdos634.Draft.Wk22Abundant.not_abundant_witness
