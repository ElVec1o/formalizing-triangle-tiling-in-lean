import Mathlib
import Erdos634.CertCoord
import Erdos634.Draft.LaczComb2VH
import Erdos634.Draft.L1990Thm1H

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 2 -- witness with an irrational vertex coordinate (G5)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 2), Beeson-Zhang.
Formalization debt, not progress on the /goal outcomes.

Witness: the 30-60-90 right triangle with vertices `(0,0)`, `(0,1)`, `(sqrt 3, 0)` (one tile, `N = 1`).  The two
hypothesis vertices are `(0,0)` and `(0,1)` (coordinates `0, 1`, in every subfield).  The conclusion of
`laczkovich1990_thm2_verbatim` then puts the vertex `(sqrt 3, 0)` in `F_A`.  CAUTION (second audit 2026-10-25, V4):
this conclusion is trivially true, because `sqrt 3 = cot(pi/6)` is the cotangent of the 30-degree corner of the tile
and so lies in `F_A` by the definition of the closure, without any appeal to Theorem 2.  This witness therefore shows
only that the hypotheses of the theorem are satisfiable (with the two vertices `(0,0)`, `(0,1)`) and that a vertex with
an irrational coordinate occurs.  It does NOT show that the theorem does real work; a witness with that property is
`LaczComb2VWE`.  Also `hK` is satisfiable with an irrational coordinate (`(0,0)`, `(sqrt 3, 0)`) once
`sqrt 3 in F_A` is known (again by definition).
-/

namespace Erdos634.Laczkovich.LaczComb2V

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection

noncomputable def s3 : ℝ := Real.sqrt 3

theorem s3_pos : 0 < s3 := Real.sqrt_pos.2 (by norm_num)

theorem det_t30 : det3 0 0 0 1 s3 0 ≠ 0 := by
  simp [det3]; exact s3_pos.ne'

noncomputable def t30 : Tri := mkTri 0 0 0 1 s3 0 det_t30

noncomputable def t30Region : RegionDissection 1 where
  region := t30.carrier
  tile := fun _ => t30
  covers := Set.iUnion_const _
  interiors_disjoint := by
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij

noncomputable def v30 : Fin 3 → Plane := t30.pts

theorem t30Region_hR : t30Region.region = convexHull ℝ (Set.range v30) := rfl

def Bx : Set Plane := {p | 0 ≤ p 0 ∧ p 0 ≤ s3 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1}

theorem hull_v30 : convexHull ℝ (Set.range v30) ⊆ Bx := by
  have hc : Convex ℝ Bx := by
    have : Bx = {p : Plane | 0 ≤ 0 + 1 * p 0 + 0 * p 1} ∩ {p : Plane | 0 ≤ s3 + (-1) * p 0 + 0 * p 1} ∩
        {p : Plane | 0 ≤ 0 + 0 * p 0 + 1 * p 1} ∩ {p : Plane | 0 ≤ 1 + 0 * p 0 + (-1) * p 1} := by
      ext p; simp only [Bx, Set.mem_setOf_eq, Set.mem_inter_iff]; constructor
      · rintro ⟨a, b, c, d⟩; exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩
      · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    rw [this]
    exact (((Erdos634.Laczkovich.L1990T1H.convex_hs _ _ _).inter (Erdos634.Laczkovich.L1990T1H.convex_hs _ _ _)).inter
      (Erdos634.Laczkovich.L1990T1H.convex_hs _ _ _)).inter (Erdos634.Laczkovich.L1990T1H.convex_hs _ _ _)
  apply convexHull_min _ hc
  rintro _ ⟨k, rfl⟩
  have := s3_pos
  fin_cases k <;> simp [v30, t30, Bx, mkTri_pts] <;> linarith

theorem origin_extreme_Bx : (mkPt 0 0 : Plane) ∈ Bx.extremePoints ℝ := by
  have := s3_pos
  refine ⟨by simp [Bx]; linarith, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, h⟩ := hseg
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one] at h0 h1
  obtain ⟨a1, b1, c1, d1⟩ := hx₁
  obtain ⟨a2, b2, c2, d2⟩ := hx₂
  have e10 : x₁ 0 = 0 := by nlinarith [mul_nonneg ha.le a1, mul_nonneg hb.le a2, mul_pos ha hb]
  have e11 : x₁ 1 = 0 := by nlinarith [mul_nonneg ha.le c1, mul_nonneg hb.le c2, mul_pos ha hb]
  ext m; fin_cases m
  · simpa using e10
  · simpa using e11

theorem top_extreme_Bx : (mkPt 0 1 : Plane) ∈ Bx.extremePoints ℝ := by
  have := s3_pos
  refine ⟨by simp [Bx]; linarith, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, h⟩ := hseg
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one] at h0 h1
  obtain ⟨a1, b1, c1, d1⟩ := hx₁
  obtain ⟨a2, b2, c2, d2⟩ := hx₂
  have e10 : x₁ 0 = 0 := by nlinarith [mul_nonneg ha.le a1, mul_nonneg hb.le a2, mul_pos ha hb]
  have e11 : x₁ 1 = 1 := by nlinarith [mul_nonneg ha.le (sub_nonneg.2 d1), mul_nonneg hb.le (sub_nonneg.2 d2), mul_pos ha hb]
  ext m; fin_cases m
  · simpa using e10
  · simpa using e11

theorem right_extreme_Bx : (mkPt s3 0 : Plane) ∈ Bx.extremePoints ℝ := by
  have := s3_pos
  refine ⟨by simp [Bx]; linarith, fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, h⟩ := hseg
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one] at h0 h1
  obtain ⟨a1, b1, c1, d1⟩ := hx₁
  obtain ⟨a2, b2, c2, d2⟩ := hx₂
  have e10 : x₁ 0 = s3 := by nlinarith [mul_nonneg ha.le (sub_nonneg.2 b1), mul_nonneg hb.le (sub_nonneg.2 b2), mul_pos ha hb]
  have e11 : x₁ 1 = 0 := by nlinarith [mul_nonneg ha.le c1, mul_nonneg hb.le c2, mul_pos ha hb]
  ext m; fin_cases m
  · simpa using e10
  · simpa using e11

theorem extreme_of (x y : ℝ) (hx : (mkPt x y : Plane) ∈ convexHull ℝ (Set.range v30))
    (he : (mkPt x y : Plane) ∈ Bx.extremePoints ℝ) :
    (mkPt x y : Plane) ∈ (t30Region.region).extremePoints ℝ :=
  inter_extremePoints_subset_extremePoints_of_subset hull_v30 ⟨hx, he⟩

theorem mem_v30 (k : Fin 3) : v30 k ∈ convexHull ℝ (Set.range v30) := subset_convexHull ℝ _ ⟨k, rfl⟩

theorem origin_ext30 : (mkPt 0 0 : Plane) ∈ (t30Region.region).extremePoints ℝ :=
  extreme_of 0 0 (by simpa [v30, t30] using mem_v30 0) origin_extreme_Bx

theorem top_ext30 : (mkPt 0 1 : Plane) ∈ (t30Region.region).extremePoints ℝ :=
  extreme_of 0 1 (by simpa [v30, t30] using mem_v30 1) top_extreme_Bx

theorem right_ext30 : (mkPt s3 0 : Plane) ∈ (t30Region.region).extremePoints ℝ :=
  extreme_of s3 0 (by simpa [v30, t30] using mem_v30 2) right_extreme_Bx

theorem t30_hK_rational : ∃ p ∈ (t30Region.region).extremePoints ℝ, ∃ q ∈ (t30Region.region).extremePoints ℝ,
    p ≠ q ∧ p 0 ∈ cotFieldA t30Region ∧ p 1 ∈ cotFieldA t30Region ∧
      q 0 ∈ cotFieldA t30Region ∧ q 1 ∈ cotFieldA t30Region := by
  refine ⟨_, origin_ext30, _, top_ext30, ?_, ?_⟩
  · intro h
    have := congrArg (fun v : Plane => v 1) h
    simp at this
  · simp only [mkPt_zero, mkPt_one]
    exact ⟨Subfield.zero_mem _, Subfield.zero_mem _, Subfield.zero_mem _, Subfield.one_mem _⟩

/-- Witness that the hypotheses are satisfiable.  Theorem 2 for the 30-60-90 triangle, hypothesis vertices `(0,0)`,
`(0,1)`.  The conclusion is trivially true here (`sqrt 3 = cot(pi/6)` is in `F_A` by definition); non-trivial content
is in `LaczComb2VWE`. -/
theorem t30_witness_thm2 :
    (∀ w ∈ (t30Region.region).extremePoints ℝ, w 0 ∈ cotFieldA t30Region ∧ w 1 ∈ cotFieldA t30Region) ∧
    (∀ (i : Fin 1) (k : Fin 3), (t30Region.tile i).pts k 0 ∈ cotFieldA t30Region ∧
      (t30Region.tile i).pts k 1 ∈ cotFieldA t30Region) :=
  laczkovich1990_thm2_verbatim t30Region v30 t30Region_hR t30_hK_rational

theorem sqrt3_in_cotField : s3 ∈ cotFieldA t30Region :=
  (t30_witness_thm2.1 _ right_ext30).1 |> fun h => by simpa using h

/-- An irrational vertex coordinate occurs and lies in `F_A`.  Trivial: `sqrt 3 = cot(pi/6)` lies in `F_A` by
definition of the closure; this does not exercise Theorem 2 (second audit V4). -/
theorem t30_irrational_vertex_coordinate :
    Irrational s3 ∧ s3 ∈ cotFieldA t30Region ∧ (mkPt s3 0 : Plane) ∈ (t30Region.region).extremePoints ℝ :=
  ⟨Nat.prime_three.irrational_sqrt, sqrt3_in_cotField, right_ext30⟩

/-- `hK` also holds with a non-rational coordinate among the hypothesis vertices (using `sqrt 3 in F_A`). -/
theorem t30_hK_irrational : ∃ p ∈ (t30Region.region).extremePoints ℝ, ∃ q ∈ (t30Region.region).extremePoints ℝ,
    p ≠ q ∧ p 0 ∈ cotFieldA t30Region ∧ p 1 ∈ cotFieldA t30Region ∧
      q 0 ∈ cotFieldA t30Region ∧ q 1 ∈ cotFieldA t30Region ∧ Irrational (q 0) := by
  refine ⟨_, origin_ext30, _, right_ext30, ?_, ?_⟩
  · intro h
    have := congrArg (fun v : Plane => v 0) h
    simp only [mkPt_zero] at this
    exact s3_pos.ne this
  · simp only [mkPt_zero, mkPt_one]
    exact ⟨Subfield.zero_mem _, Subfield.zero_mem _, sqrt3_in_cotField, Subfield.zero_mem _,
      Nat.prime_three.irrational_sqrt⟩

end Erdos634.Laczkovich.LaczComb2V

#print axioms Erdos634.Laczkovich.LaczComb2V.t30_witness_thm2
#print axioms Erdos634.Laczkovich.LaczComb2V.t30_irrational_vertex_coordinate
#print axioms Erdos634.Laczkovich.LaczComb2V.t30_hK_irrational
