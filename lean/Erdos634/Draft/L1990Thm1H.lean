import Mathlib
import Erdos634.CertCoord
import Erdos634.Draft.L1990Thm1G

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- part H: a genuine quadrilateral witness

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 1), Beeson-Zhang.  Formalization debt.

Witness for the hypothesis `R.region = convexHull (range v)` of `L1990T1G.laczkovich1990_thm1_convex` with `P` a quadrilateral
(the unit square, `M = 4`), dissected along a diagonal into two right triangles.  (Parts A-D handled only triangle targets.)
-/

namespace Erdos634.Laczkovich.L1990T1H

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection

noncomputable def tri1 : Tri := mkTri 0 0 1 0 1 1 (by simp [det3])
noncomputable def tri2 : Tri := mkTri 0 0 1 1 0 1 (by simp [det3])

noncomputable def vsq : Fin 4 → Plane := ![mkPt 0 0, mkPt 1 0, mkPt 1 1, mkPt 0 1]

theorem convex_hs (c0 c1 c2 : ℝ) : Convex ℝ {p : Plane | 0 ≤ c0 + c1 * p 0 + c2 * p 1} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq] at *
  obtain rfl : b = 1 - a := by linarith
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith [mul_nonneg ha hx, mul_nonneg hb hy]

/-- `S1 = {0 <= y <= x <= 1}` -/
def S1 : Set Plane := {p | 0 ≤ p 1 ∧ p 1 ≤ p 0 ∧ p 0 ≤ 1}
def S2 : Set Plane := {p | 0 ≤ p 0 ∧ p 0 ≤ p 1 ∧ p 1 ≤ 1}
def Sq : Set Plane := {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1}

theorem convex_S1 : Convex ℝ S1 := by
  have : S1 = {p : Plane | 0 ≤ 0 + 0 * p 0 + 1 * p 1} ∩ {p : Plane | 0 ≤ 0 + 1 * p 0 + (-1) * p 1} ∩
      {p : Plane | 0 ≤ 1 + (-1) * p 0 + 0 * p 1} := by
    ext p; simp only [S1, Set.mem_setOf_eq, Set.mem_inter_iff]; constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨by linarith, by linarith, by linarith⟩
  rw [this]; exact ((convex_hs _ _ _).inter (convex_hs _ _ _)).inter (convex_hs _ _ _)

theorem convex_S2 : Convex ℝ S2 := by
  have : S2 = {p : Plane | 0 ≤ 0 + 1 * p 0 + 0 * p 1} ∩ {p : Plane | 0 ≤ 0 + (-1) * p 0 + 1 * p 1} ∩
      {p : Plane | 0 ≤ 1 + 0 * p 0 + (-1) * p 1} := by
    ext p; simp only [S2, Set.mem_setOf_eq, Set.mem_inter_iff]; constructor
    · rintro ⟨a, b, c⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rintro ⟨⟨a, b⟩, c⟩; exact ⟨by linarith, by linarith, by linarith⟩
  rw [this]; exact ((convex_hs _ _ _).inter (convex_hs _ _ _)).inter (convex_hs _ _ _)

theorem convex_Sq : Convex ℝ Sq := by
  have : Sq = {p : Plane | 0 ≤ 0 + 1 * p 0 + 0 * p 1} ∩ {p : Plane | 0 ≤ 1 + (-1) * p 0 + 0 * p 1} ∩
      {p : Plane | 0 ≤ 0 + 0 * p 0 + 1 * p 1} ∩ {p : Plane | 0 ≤ 1 + 0 * p 0 + (-1) * p 1} := by
    ext p; simp only [Sq, Set.mem_setOf_eq, Set.mem_inter_iff]; constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith⟩
    · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  rw [this]
  exact (((convex_hs _ _ _).inter (convex_hs _ _ _)).inter (convex_hs _ _ _)).inter (convex_hs _ _ _)

theorem hull_of_weights (pts : Fin 3 → Plane) (w : Fin 3 → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1) :
    ∑ k, w k • pts k ∈ convexHull ℝ (Set.range pts) :=
  (convex_convexHull ℝ _).sum_mem (fun k _ => hw0 k) hw1 (fun k _ => subset_convexHull ℝ _ (Set.mem_range_self k))

theorem carrier_tri1 : tri1.carrier = S1 := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ convex_S1
    rintro _ ⟨k, rfl⟩
    fin_cases k <;> simp [tri1, S1]
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := hp
    have := hull_of_weights tri1.pts ![1 - p 0, p 0 - p 1, p 1] (by intro k; fin_cases k <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three])
    convert this using 1
    ext i; fin_cases i <;> simp [Fin.sum_univ_three, tri1] <;> ring

theorem carrier_tri2 : tri2.carrier = S2 := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ convex_S2
    rintro _ ⟨k, rfl⟩
    fin_cases k <;> simp [tri2, S2]
  · intro p hp
    obtain ⟨h1, h2, h3⟩ := hp
    have := hull_of_weights tri2.pts ![1 - p 1, p 0, p 1 - p 0] (by intro k; fin_cases k <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three])
    convert this using 1
    ext i; fin_cases i <;> simp [Fin.sum_univ_three, tri2] <;> ring

theorem hull_vsq : convexHull ℝ (Set.range vsq) ⊆ Sq := by
  apply convexHull_min _ convex_Sq
  rintro _ ⟨k, rfl⟩
  fin_cases k <;> simp [vsq, Sq]

theorem Sq_sub : Sq ⊆ S1 ∪ S2 := by
  intro p ⟨a, b, c, d⟩
  rcases le_total (p 1) (p 0) with h | h
  · exact Or.inl ⟨c, h, b⟩
  · exact Or.inr ⟨a, h, d⟩

theorem tri_sub_hull (T : Tri) (hT : ∀ k, T.pts k ∈ Set.range vsq) : T.carrier ⊆ convexHull ℝ (Set.range vsq) :=
  convexHull_min (by rintro _ ⟨k, rfl⟩; exact subset_convexHull ℝ _ (hT k)) (convex_convexHull ℝ _)

noncomputable def squareRegion : RegionDissection 2 where
  region := convexHull ℝ (Set.range vsq)
  tile := ![tri1, tri2]
  covers := by
    apply Set.Subset.antisymm
    · apply Set.iUnion_subset
      intro i
      fin_cases i
      · apply tri_sub_hull
        intro k; fin_cases k
        · exact ⟨0, by simp [vsq, tri1]⟩
        · exact ⟨1, by simp [vsq, tri1]⟩
        · exact ⟨2, by simp [vsq, tri1]⟩
      · apply tri_sub_hull
        intro k; fin_cases k
        · exact ⟨0, by simp [vsq, tri2]⟩
        · exact ⟨2, by simp [vsq, tri2]⟩
        · exact ⟨3, by simp [vsq, tri2]⟩
    · intro p hp
      rcases Sq_sub (hull_vsq hp) with h | h
      · exact Set.mem_iUnion.mpr ⟨0, by simpa [carrier_tri1] using h⟩
      · exact Set.mem_iUnion.mpr ⟨1, by simpa [carrier_tri2] using h⟩
  interiors_disjoint := by
    have key : Disjoint (interior tri1.carrier) (interior tri2.carrier) := by
      rw [Set.disjoint_left]
      intro p h1 h2
      have hI : p ∈ interior (tri1.carrier ∩ tri2.carrier) := by
        rw [interior_inter]; exact ⟨h1, h2⟩
      have hp := interior_subset hI
      rw [carrier_tri1, carrier_tri2] at hp
      obtain ⟨⟨_, e1, _⟩, ⟨_, e2, _⟩⟩ := hp
      have hw : (mkPt 1 1 : Plane) ≠ 0 := by
        intro h; have := congrArg (fun v : Plane => v 0) h; simp at this
      refine Erdos634.Laczkovich.L1990T1E.not_mem_interior_of_cross (tri1.carrier ∩ tri2.carrier)
        (mkPt 1 1) 0 hw ?_ p ?_ hI
      · intro x hx
        rw [carrier_tri1, carrier_tri2] at hx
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

/-- **Witness**: Theorem 1 for a genuine quadrilateral `P` (the unit square): every tile vertex has both coordinates in the
field generated by the vertex coordinates and the tile-angle cotangents. -/
theorem square_witness (i : Fin 2) (k : Fin 3) :
    (squareRegion.tile i).pts k 0 ∈ Erdos634.Laczkovich.L1990T1G.thm1PolyField squareRegion vsq ∧
    (squareRegion.tile i).pts k 1 ∈ Erdos634.Laczkovich.L1990T1G.thm1PolyField squareRegion vsq :=
  (Erdos634.Laczkovich.L1990T1G.laczkovich1990_thm1_convex squareRegion vsq rfl).2 i k

end Erdos634.Laczkovich.L1990T1H

#print axioms Erdos634.Laczkovich.L1990T1H.square_witness
