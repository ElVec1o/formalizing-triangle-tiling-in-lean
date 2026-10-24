import Mathlib
import Erdos634.CertCoord
import Erdos634.Draft.LaczComb2VH
import Erdos634.Draft.L1990Thm1H
import Erdos634.Draft.L1990Thm1E

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 2 -- witness whose conclusion is not a tile cotangent

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 2), Beeson-Zhang.
Formalization debt, not progress on the /goal outcomes.

Replacement for the trivial conclusions of `LaczComb2VI` / `LaczComb2VWA` (second audit 2026-10-25, V4).

Region `K`: the triangle `(0,0),(1,0),(0,1)`.  Cevian from the origin to `D = (t, 1-t)` on the hypotenuse, cutting `K`
into two tiles `(0,0),(1,0),D` and `(0,0),D,(0,1)`.  The two hypothesis vertices are `(0,0)` and `(1,0)`
(coordinates `0,1`).  Take `t = sqrt 2 - 1` (irrational).  The tile-angle cotangents (hand/numeric check) are
`1` (45 degrees, twice), `t/(1-t) = 1/sqrt 2`, `(1-t)/t = sqrt 2`, and `1 - 2t = 3 - 2 sqrt 2` (angles at `D`); the
coordinate `t` of the vertex `D` is none of these.  It lies in `F_A` only through field arithmetic on them
(`t = c/(1+c)` with `c = 1/sqrt 2`), and the theorem derives that membership.  What is machine-checked below: the
dissection and its hull equation, the hypotheses, `Irrational t`, and the conclusion `D 0, D 1 in F_A`.  The
statement "t is not itself a tile cotangent" is NOT machine-checked here (numerical check only).
-/

namespace Erdos634.Laczkovich.LaczComb2V

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.Laczkovich.L1990T1H

section generic

variable (t : ℝ) (h0 : 0 < t) (h1 : t < 1)

include h1 in
theorem cev_det1 : det3 0 0 1 0 t (1 - t) ≠ 0 := by
  simp [det3]; linarith
include h0 in
theorem cev_det2 : det3 0 0 t (1 - t) 0 1 ≠ 0 := by
  simp [det3]; exact h0.ne'

noncomputable def ct1 (h0 : 0 < t) (h1 : t < 1) : Tri := mkTri 0 0 1 0 t (1 - t) (cev_det1 t h1)
noncomputable def ct2 (h0 : 0 < t) (h1 : t < 1) : Tri := mkTri 0 0 t (1 - t) 0 1 (cev_det2 t h0)

noncomputable def vK : Fin 3 → Plane := ![mkPt 0 0, mkPt 1 0, mkPt 0 1]

def Tr : Set Plane := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}
def A1 : Set Plane := {p | 0 ≤ p 1 ∧ t * p 1 ≤ (1 - t) * p 0 ∧ p 0 + p 1 ≤ 1}
def A2 : Set Plane := {p | 0 ≤ p 0 ∧ (1 - t) * p 0 ≤ t * p 1 ∧ p 0 + p 1 ≤ 1}

theorem convex_Tr : Convex ℝ Tr := by
  have : Tr = {p : Plane | 0 ≤ 0 + 1 * p 0 + 0 * p 1} ∩ {p : Plane | 0 ≤ 0 + 0 * p 0 + 1 * p 1} ∩
      {p : Plane | 0 ≤ 1 + (-1) * p 0 + (-1) * p 1} := by
    ext p; simp only [Tr, Set.mem_setOf_eq, Set.mem_inter_iff]; constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨by linarith, by linarith, by linarith⟩
  rw [this]; exact ((convex_hs _ _ _).inter (convex_hs _ _ _)).inter (convex_hs _ _ _)

theorem convex_A1 : Convex ℝ (A1 t) := by
  have : A1 t = {p : Plane | 0 ≤ 0 + 0 * p 0 + 1 * p 1} ∩ {p : Plane | 0 ≤ 0 + (1 - t) * p 0 + (-t) * p 1} ∩
      {p : Plane | 0 ≤ 1 + (-1) * p 0 + (-1) * p 1} := by
    ext p; simp only [A1, Set.mem_setOf_eq, Set.mem_inter_iff]; constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨by linarith, by linarith, by linarith⟩
  rw [this]; exact ((convex_hs _ _ _).inter (convex_hs _ _ _)).inter (convex_hs _ _ _)

theorem convex_A2 : Convex ℝ (A2 t) := by
  have : A2 t = {p : Plane | 0 ≤ 0 + 1 * p 0 + 0 * p 1} ∩ {p : Plane | 0 ≤ 0 + (-(1 - t)) * p 0 + t * p 1} ∩
      {p : Plane | 0 ≤ 1 + (-1) * p 0 + (-1) * p 1} := by
    ext p; simp only [A2, Set.mem_setOf_eq, Set.mem_inter_iff]; constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨by linarith, by linarith, by linarith⟩
  rw [this]; exact ((convex_hs _ _ _).inter (convex_hs _ _ _)).inter (convex_hs _ _ _)

theorem carrier_ct1 : (ct1 t h0 h1).carrier = A1 t := by
  have hs : 0 < 1 - t := by linarith
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_A1 t)
    rintro _ ⟨k, rfl⟩
    fin_cases k <;> simp [ct1, A1] <;> (repeat' apply And.intro) <;> nlinarith
  · intro p hp
    obtain ⟨a, b, c⟩ := hp
    have := hull_of_weights (ct1 t h0 h1).pts ![1 - p 0 - p 1,
        p 0 - t * p 1 / (1 - t), p 1 / (1 - t)] (by
      intro k; fin_cases k
      · simp; linarith
      · simp; rw [div_le_iff₀ hs]; linarith
      · simp; positivity)
      (by simp [Fin.sum_univ_three]; field_simp; ring)
    convert this using 1
    ext i; fin_cases i <;> simp [Fin.sum_univ_three, ct1] <;> field_simp <;> ring

theorem carrier_ct2 : (ct2 t h0 h1).carrier = A2 t := by
  have hs : 0 < 1 - t := by linarith
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_A2 t)
    rintro _ ⟨k, rfl⟩
    fin_cases k <;> simp [ct2, A2] <;> (repeat' apply And.intro) <;> nlinarith
  · intro p hp
    obtain ⟨a, b, c⟩ := hp
    have := hull_of_weights (ct2 t h0 h1).pts ![1 - p 0 - p 1,
        p 0 / t, p 1 - (1 - t) * p 0 / t] (by
      intro k; fin_cases k
      · simp; linarith
      · simp; positivity
      · simp; rw [div_le_iff₀ h0]; linarith)
      (by simp [Fin.sum_univ_three]; field_simp; ring)
    convert this using 1
    ext i; fin_cases i <;> simp [Fin.sum_univ_three, ct2] <;> field_simp <;> ring

theorem hull_vK : convexHull ℝ (Set.range vK) ⊆ Tr := by
  apply convexHull_min _ convex_Tr
  rintro _ ⟨k, rfl⟩
  fin_cases k <;> simp [vK, Tr]

theorem Tr_sub : Tr ⊆ convexHull ℝ (Set.range vK) := by
  intro p ⟨a, b, c⟩
  have := hull_of_weights vK ![1 - p 0 - p 1, p 0, p 1] (by intro k; fin_cases k <;> simp <;> linarith)
    (by simp [Fin.sum_univ_three]; ring)
  convert this using 1
  ext i; fin_cases i <;> simp [Fin.sum_univ_three, vK]

theorem Tr_eq : convexHull ℝ (Set.range vK) = Tr := Set.Subset.antisymm hull_vK Tr_sub

noncomputable def cevRegion : RegionDissection 2 where
  region := convexHull ℝ (Set.range vK)
  tile := ![ct1 t h0 h1, ct2 t h0 h1]
  covers := by
    rw [Tr_eq]
    apply Set.Subset.antisymm
    · apply Set.iUnion_subset
      intro i
      fin_cases i
      · show (ct1 t h0 h1).carrier ⊆ Tr
        rw [carrier_ct1]; rintro p ⟨a, b, c⟩
        refine ⟨?_, a, c⟩
        have hs : 0 < 1 - t := by linarith
        nlinarith
      · show (ct2 t h0 h1).carrier ⊆ Tr
        rw [carrier_ct2]; rintro p ⟨a, b, c⟩
        refine ⟨a, ?_, c⟩
        have hs : 0 < 1 - t := by linarith
        nlinarith
    · intro p ⟨a, b, c⟩
      rcases le_total (t * p 1) ((1 - t) * p 0) with h | h
      · exact Set.mem_iUnion.mpr ⟨0, by simpa [carrier_ct1] using (show p ∈ A1 t from ⟨b, h, c⟩)⟩
      · exact Set.mem_iUnion.mpr ⟨1, by simpa [carrier_ct2] using (show p ∈ A2 t from ⟨a, h, c⟩)⟩
  interiors_disjoint := by
    have key : Disjoint (interior (ct1 t h0 h1).carrier) (interior (ct2 t h0 h1).carrier) := by
      rw [Set.disjoint_left]
      intro p hp1 hp2
      have hI : p ∈ interior ((ct1 t h0 h1).carrier ∩ (ct2 t h0 h1).carrier) := by
        rw [interior_inter]; exact ⟨hp1, hp2⟩
      have hp := interior_subset hI
      rw [carrier_ct1, carrier_ct2] at hp
      obtain ⟨⟨_, e1, _⟩, ⟨_, e2, _⟩⟩ := hp
      have hw : (mkPt t (1 - t) : Plane) ≠ 0 := by
        intro h; have := congrArg (fun v : Plane => v 0) h; simp at this; exact h0.ne' this
      refine Erdos634.Laczkovich.L1990T1E.not_mem_interior_of_cross
        ((ct1 t h0 h1).carrier ∩ (ct2 t h0 h1).carrier) (mkPt t (1 - t)) 0 hw ?_ p ?_ hI
      · intro x hx
        rw [carrier_ct1, carrier_ct2] at hx
        obtain ⟨⟨_, f1, _⟩, ⟨_, f2, _⟩⟩ := hx
        simp only [cross, PiLp.sub_apply, mkPt_zero, mkPt_one, PiLp.zero_apply]
        nlinarith
      · simp only [cross, PiLp.sub_apply, mkPt_zero, mkPt_one, PiLp.zero_apply]
        nlinarith
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simpa using key
    · simpa using key.symm
    · exact absurd rfl hij

theorem cevRegion_hR : (cevRegion t h0 h1).region = convexHull ℝ (Set.range vK) := rfl

theorem origin_ext_Tr : (mkPt 0 0 : Plane) ∈ Tr.extremePoints ℝ := by
  refine ⟨by simp [Tr], fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, h⟩ := hseg
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one] at h0 h1
  obtain ⟨a1, b1, c1⟩ := hx₁
  obtain ⟨a2, b2, c2⟩ := hx₂
  have e10 : x₁ 0 = 0 := by nlinarith [mul_nonneg ha.le a1, mul_nonneg hb.le a2, mul_pos ha hb]
  have e11 : x₁ 1 = 0 := by nlinarith [mul_nonneg ha.le b1, mul_nonneg hb.le b2, mul_pos ha hb]
  ext m; fin_cases m
  · simpa using e10
  · simpa using e11

theorem one_ext_Tr : (mkPt 1 0 : Plane) ∈ Tr.extremePoints ℝ := by
  refine ⟨by simp [Tr], fun x₁ hx₁ x₂ hx₂ hseg => ?_⟩
  obtain ⟨a, b, ha, hb, hab, h⟩ := hseg
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one] at h0 h1
  obtain ⟨a1, b1, c1⟩ := hx₁
  obtain ⟨a2, b2, c2⟩ := hx₂
  have e11 : x₁ 1 = 0 := by nlinarith [mul_nonneg ha.le b1, mul_nonneg hb.le b2, mul_pos ha hb]
  have e21 : x₂ 1 = 0 := by nlinarith [mul_nonneg ha.le b1, mul_nonneg hb.le b2, mul_pos ha hb]
  have e10 : x₁ 0 = 1 := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.2 c1), mul_nonneg hb.le (sub_nonneg.2 c2), mul_pos ha hb]
  ext m; fin_cases m
  · simpa using e10
  · simpa using e11

theorem cev_hK : ∃ p ∈ ((cevRegion t h0 h1).region).extremePoints ℝ, ∃ q ∈ ((cevRegion t h0 h1).region).extremePoints ℝ,
    p ≠ q ∧ p 0 ∈ cotFieldA (cevRegion t h0 h1) ∧ p 1 ∈ cotFieldA (cevRegion t h0 h1) ∧
      q 0 ∈ cotFieldA (cevRegion t h0 h1) ∧ q 1 ∈ cotFieldA (cevRegion t h0 h1) := by
  have m00 : (mkPt 0 0 : Plane) ∈ convexHull ℝ (Set.range vK) := subset_convexHull ℝ _ ⟨0, by simp [vK]⟩
  have m10 : (mkPt 1 0 : Plane) ∈ convexHull ℝ (Set.range vK) := subset_convexHull ℝ _ ⟨1, by simp [vK]⟩
  refine ⟨mkPt 0 0, inter_extremePoints_subset_extremePoints_of_subset hull_vK ⟨m00, origin_ext_Tr⟩,
    mkPt 1 0, inter_extremePoints_subset_extremePoints_of_subset hull_vK ⟨m10, one_ext_Tr⟩, ?_, ?_⟩
  · intro h
    have := congrArg (fun v : Plane => v 0) h
    simp at this
  · simp only [mkPt_zero, mkPt_one]
    exact ⟨Subfield.zero_mem _, Subfield.zero_mem _, Subfield.one_mem _, Subfield.zero_mem _⟩

end generic

/-- `t = sqrt 2 - 1`. -/
noncomputable def tt : ℝ := Real.sqrt 2 - 1

theorem sqrt2_gt : 1 < Real.sqrt 2 := by
  rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem sqrt2_lt : Real.sqrt 2 < 2 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem tt_pos : 0 < tt := by unfold tt; linarith [sqrt2_gt]
theorem tt_lt_one : tt < 1 := by unfold tt; linarith [sqrt2_lt]
theorem tt_irrational : Irrational tt := by
  unfold tt
  have := Nat.prime_two.irrational_sqrt
  simpa using this.sub_natCast 1

/-- The cevian dissection of the right isosceles triangle at `D = (sqrt 2 - 1, 2 - sqrt 2)`. -/
noncomputable abbrev cevR : RegionDissection 2 := cevRegion tt tt_pos tt_lt_one

/-- **Non-trivial witness** of Theorem 2: hypothesis vertices `(0,0)`, `(1,0)`; the dissection is a genuine two-tile
dissection of a triangle; the tile vertex `D` has the irrational coordinates `sqrt 2 - 1`, `2 - sqrt 2`, neither of
which is (numerically) a tile cotangent, and Theorem 2 puts them in `F_A`. -/
theorem cev_witness_thm2 :
    (∀ w ∈ (cevR.region).extremePoints ℝ, w 0 ∈ cotFieldA cevR ∧ w 1 ∈ cotFieldA cevR) ∧
    (∀ (i : Fin 2) (k : Fin 3), (cevR.tile i).pts k 0 ∈ cotFieldA cevR ∧
      (cevR.tile i).pts k 1 ∈ cotFieldA cevR) :=
  laczkovich1990_thm2_verbatim cevR vK (cevRegion_hR tt tt_pos tt_lt_one) (cev_hK tt tt_pos tt_lt_one)

/-- The tile vertex `D` has irrational coordinates, both in `F_A`; derived from Theorem 2 (the hypotheses use only
the rational points `(0,0)`, `(1,0)`). -/
theorem cev_irrational_vertex :
    Irrational tt ∧ Irrational (1 - tt) ∧ tt ∈ cotFieldA cevR ∧ (1 - tt) ∈ cotFieldA cevR := by
  have h := cev_witness_thm2.2 0 2
  have e : (cevR.tile 0).pts 2 = mkPt tt (1 - tt) := by
    show (ct1 tt tt_pos tt_lt_one).pts 2 = _
    simp [ct1, mkTri_pts]
  rw [e] at h
  simp only [mkPt_zero, mkPt_one] at h
  exact ⟨tt_irrational, (by rintro ⟨q, hq⟩; exact tt_irrational ⟨1 - q, by push_cast; linarith⟩), h.1, h.2⟩


end Erdos634.Laczkovich.LaczComb2V

#print axioms Erdos634.Laczkovich.LaczComb2V.cev_witness_thm2
#print axioms Erdos634.Laczkovich.LaczComb2V.cev_irrational_vertex
