import Erdos634.Draft.Wk49B
import Erdos634.Draft.LaczFormalIIcWN101
import Erdos634.Draft.LaczFormalIIcWN13
import Erdos634.Draft.LaczFormalDCG19Ear55

/-!
# Wk49C: the region of a two-direction polygon is a finite union of grid cells (DCG 19 Lemma 7, base case, atom BASE1)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
`region_eq_cells`: let `v : Fin N -> Plane` be a closed polygon (no simplicity needed) in a frame `(m1, m2, e, f)` such that every side keeps `<m1,.>` or `<m2,.>` constant
(sides parallel to `f` or to `e`).  Let `A`, `B` be the finite sets of `m1`- and `m2`-values of the vertices.  Then there is a finite set `S` of cells with consecutive
`A`-bounds and `B`-bounds with `closure {z off the polygon, winding != 0} = ⋃ c ∈ S, CC c`.  For a `SimpleLoop` the left side is `loopRegion` (by definition).
Ingredients: the winding number is constant on an open cell (the open cell is convex and misses all sides, `wind_const_segment`), vanishes on the outside of the vertex
range (`wind_zero_of_ray`), and is locally constant off the polygon (`wind_locallyConstant`).
-/

namespace Erdos634.Draft.Wk49

open scoped Classical RealInnerProductSpace Topology
open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk48
open Erdos634.Draft.LaczFormal.WN (edgeSetP windP mem_edgeSetP_iff mem_segment_toC edgeSet wind wind_const_segment
  wind_zero_of_ray wind_locallyConstant)

local notation "tc" => Erdos634.Draft.LaczFormal.WN.toC

variable {N : ℕ} [NeZero N]

/-- the finite set of `m`-values of the vertices -/
noncomputable def grid (m : Plane) (v : Fin N → Plane) : Finset ℝ := Finset.univ.image fun i => ⟪m, v i⟫

theorem mem_grid {m : Plane} {v : Fin N → Plane} (i : Fin N) : ⟪m, v i⟫ ∈ grid m v :=
  Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩

theorem edge_mem {v : Fin N → Plane} {z : Plane} (h : z ∈ edgeSetP v) : ∃ i, z ∈ segment ℝ (v i) (v (i + 1)) :=
  Set.mem_iUnion.1 h

theorem seg_inner {x y z : Plane} (m : Plane) (hz : z ∈ segment ℝ x y) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧ ⟪m, z⟫ = s * ⟪m, x⟫ + t * ⟪m, y⟫ := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  exact ⟨s, t, hs, ht, hst, by simp [inner_add_right, inner_smul_right]⟩

theorem edge_inner_ge {v : Fin N → Plane} {m : Plane} {c : ℝ} (hc : ∀ i, c ≤ ⟪m, v i⟫) {z : Plane}
    (hz : z ∈ edgeSetP v) : c ≤ ⟪m, z⟫ := by
  obtain ⟨i, hi⟩ := edge_mem hz
  obtain ⟨s, t, hs, ht, hst, h⟩ := seg_inner m hi
  rw [h]
  have hcc : c = c * s + c * t := by rw [← mul_add, hst, mul_one]
  nlinarith [hc i, hc (i + 1), mul_nonneg hs (sub_nonneg.2 (hc i)), mul_nonneg ht (sub_nonneg.2 (hc (i + 1)))]

/-- an open cell with consecutive bounds misses every side -/
theorem OC_miss {v : Fin N → Plane} {m1 m2 : Plane}
    (hH : ∀ i, ⟪m1, v (i + 1)⟫ = ⟪m1, v i⟫ ∨ ⟪m2, v (i + 1)⟫ = ⟪m2, v i⟫)
    {a a' b b' : ℝ} (hA : Cons (grid m1 v) a a') (hB : Cons (grid m2 v) b b') {z : Plane}
    (hz : z ∈ OC m1 m2 a a' b b') : z ∉ edgeSetP v := by
  intro hE
  obtain ⟨i, hi⟩ := edge_mem hE
  obtain ⟨z1, z2, z3, z4⟩ := hz
  rcases hH i with h | h
  · obtain ⟨s, t, hs, ht, hst, hh⟩ := seg_inner m1 hi
    rw [h] at hh
    have : ⟪m1, z⟫ = ⟪m1, v i⟫ := by rw [hh, ← add_mul, hst, one_mul]
    exact hA.2.2.2 _ (mem_grid i) ⟨by rw [← this]; exact z1, by rw [← this]; exact z2⟩
  · obtain ⟨s, t, hs, ht, hst, hh⟩ := seg_inner m2 hi
    rw [h] at hh
    have : ⟪m2, z⟫ = ⟪m2, v i⟫ := by rw [hh, ← add_mul, hst, one_mul]
    exact hB.2.2.2 _ (mem_grid i) ⟨by rw [← this]; exact z3, by rw [← this]; exact z4⟩

/-- the winding number is constant on an open cell with consecutive bounds -/
theorem wind_const_OC {v : Fin N → Plane} {m1 m2 : Plane}
    (hH : ∀ i, ⟪m1, v (i + 1)⟫ = ⟪m1, v i⟫ ∨ ⟪m2, v (i + 1)⟫ = ⟪m2, v i⟫)
    {a a' b b' : ℝ} (hA : Cons (grid m1 v) a a') (hB : Cons (grid m2 v) b b') {y y' : Plane}
    (hy : y ∈ OC m1 m2 a a' b b') (hy' : y' ∈ OC m1 m2 a a' b b') : windP v y = windP v y' := by
  unfold windP
  apply wind_const_segment
  intro w hw
  obtain ⟨z, rfl⟩ := LinearIsometryEquiv.surjective tc w
  have hz : z ∈ segment ℝ y y' := (mem_segment_toC _ _ _).2 hw
  have hzOC : z ∈ OC m1 m2 a a' b b' := (OC_convex m1 m2 a a' b b').segment_subset hy hy' hz
  intro hE
  exact OC_miss hH hA hB hzOC ((mem_edgeSetP_iff v z).2 hE)

/-- winding number zero beyond the range of the vertices in the direction `m` -/
theorem windP_zero_out {v : Fin N → Plane} {m w z : Plane} {c : ℝ} (hc : ∀ i, c ≤ ⟪m, v i⟫)
    (hw : ⟪m, w⟫ < 0) (hz : ⟪m, z⟫ ≤ c) (hzE : z ∉ edgeSetP v) : windP v z = 0 := by
  unfold windP
  have hw0 : tc w ≠ 0 := by
    intro h
    have : w = 0 := by simpa using h
    rw [this] at hw; simp at hw
  apply wind_zero_of_ray _ _ (tc w) hw0
  intro t ht hmem
  have h1 : tc z + (t : ℂ) * tc w = tc (z + t • w) := by
    rw [map_add, map_smul, Complex.real_smul]
  rw [h1] at hmem
  have hE := (mem_edgeSetP_iff v (z + t • w)).2 hmem
  have := edge_inner_ge hc hE
  rw [inner_add_right, inner_smul_right] at this
  have ht0 : t = 0 := by nlinarith
  apply hzE
  have : z + t • w = z := by rw [ht0]; simp
  rw [← this]; exact hE

theorem OC_subset_W {v : Fin N → Plane} {m1 m2 : Plane}
    (hH : ∀ i, ⟪m1, v (i + 1)⟫ = ⟪m1, v i⟫ ∨ ⟪m2, v (i + 1)⟫ = ⟪m2, v i⟫)
    {a a' b b' : ℝ} (hA : Cons (grid m1 v) a a') (hB : Cons (grid m2 v) b b') {y0 : Plane}
    (hy0 : y0 ∈ OC m1 m2 a a' b b') (hw : windP v y0 ≠ 0) :
    OC m1 m2 a a' b b' ⊆ {z | z ∉ edgeSetP v ∧ windP v z ≠ 0} := fun z hz =>
  ⟨OC_miss hH hA hB hz, by rw [wind_const_OC hH hA hB hz hy0]; exact hw⟩

/-- the cells with consecutive bounds -/
noncomputable def consPairs (A : Finset ℝ) : Finset (ℝ × ℝ) := (A ×ˢ A).filter fun p => Cons A p.1 p.2

/-- the cells that carry winding number `!= 0` -/
noncomputable def goodCells (v : Fin N → Plane) (m1 m2 : Plane) : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
  (consPairs (grid m1 v) ×ˢ consPairs (grid m2 v)).filter fun c =>
    ∃ y ∈ OC m1 m2 c.1.1 c.1.2 c.2.1 c.2.2, windP v y ≠ 0

theorem mem_goodCells {v : Fin N → Plane} {m1 m2 : Plane} {c : (ℝ × ℝ) × (ℝ × ℝ)} :
    c ∈ goodCells v m1 m2 ↔ Cons (grid m1 v) c.1.1 c.1.2 ∧ Cons (grid m2 v) c.2.1 c.2.2 ∧
      ∃ y ∈ OC m1 m2 c.1.1 c.1.2 c.2.1 c.2.2, windP v y ≠ 0 := by
  unfold goodCells consPairs
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨_, hA⟩, ⟨_, hB⟩⟩, hy⟩
    exact ⟨hA, hB, hy⟩
  · rintro ⟨hA, hB, hy⟩
    exact ⟨⟨⟨⟨hA.1, hA.2.1⟩, hA⟩, ⟨⟨hB.1, hB.2.1⟩, hB⟩⟩, hy⟩

theorem region_eq_cells {v : Fin N → Plane} {m1 m2 e f : Plane} (F : Frame m1 m2 e f)
    (hH : ∀ i, ⟪m1, v (i + 1)⟫ = ⟪m1, v i⟫ ∨ ⟪m2, v (i + 1)⟫ = ⟪m2, v i⟫) :
    closure {z | z ∉ edgeSetP v ∧ windP v z ≠ 0} =
      ⋃ c ∈ goodCells v m1 m2, CC m1 m2 c.1.1 c.1.2 c.2.1 c.2.2 := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ (isClosed_biUnion_finset fun c _ => CC_closed _ _ _ _ _ _)
    intro z ⟨hzE, hzw⟩
    -- the value `⟪m, z⟫` lies strictly inside the range of the vertex values
    have rng : ∀ (m w : Plane), ⟪m, w⟫ < 0 → ∀ s : ℝ, ⟪m, z⟫ ≤ s → (∀ i, s ≤ ⟪m, v i⟫) → False := by
      intro m w hw s hs hall
      exact hzw (windP_zero_out hall hw hs hzE)
    have hlo : ∀ (m e' : Plane), ⟪m, e'⟫ = 1 → ∃ x ∈ grid m v, x < ⟪m, z⟫ := by
      intro m e' he
      by_contra hcon
      push_neg at hcon
      refine rng m (-e') (by rw [inner_neg_right, he]; norm_num) ⟪m, z⟫ le_rfl fun i => ?_
      exact hcon _ (mem_grid i)
    have hhi : ∀ (m e' : Plane), ⟪m, e'⟫ = 1 → ∃ x ∈ grid m v, ⟪m, z⟫ < x := by
      intro m e' he
      by_contra hcon
      push_neg at hcon
      refine rng (-m) e' (by rw [inner_neg_left, he]; norm_num) (-⟪m, z⟫) (by rw [inner_neg_left]) fun i => ?_
      rw [inner_neg_left]
      have := hcon _ (mem_grid i)
      linarith
    obtain ⟨a, a', hA, ha, ha'⟩ := cons_exists (hlo m1 e F.h11) (hhi m1 e F.h11)
    obtain ⟨b, b', hB, hb, hb'⟩ := cons_exists (hlo m2 f F.h22) (hhi m2 f F.h22)
    have hzC : z ∈ CC m1 m2 a a' b b' := ⟨ha, ha'.le, hb, hb'.le⟩
    -- the cell is good: `z` is a limit of points of the open cell, and the winding number is locally constant at `z`
    have hcl := CC_subset_closure_OC F hA.2.2.1 hB.2.2.1 hzC
    obtain ⟨ε, hε, hloc⟩ := wind_locallyConstant (fun i => tc (v i)) (tc z) (fun h => hzE ((mem_edgeSetP_iff v z).2 h))
    obtain ⟨y, hyO, hyd⟩ := Metric.mem_closure_iff.1 hcl ε hε
    have hyw : windP v y = windP v z := by
      have := (hloc (tc y) (by rw [LinearIsometryEquiv.dist_map, dist_comm]; exact hyd)).2
      exact this
    have hgood : (( (a, a'), (b, b')) : (ℝ × ℝ) × (ℝ × ℝ)) ∈ goodCells v m1 m2 :=
      mem_goodCells.2 ⟨hA, hB, y, hyO, by rw [hyw]; exact hzw⟩
    exact Set.mem_biUnion hgood hzC
  · apply Set.iUnion₂_subset
    intro c hc
    obtain ⟨hA, hB, y0, hy0, hw⟩ := mem_goodCells.1 hc
    exact (CC_subset_closure_OC F hA.2.2.1 hB.2.2.1).trans
      (closure_mono (OC_subset_W hH hA hB hy0 hw))

end Erdos634.Draft.Wk49
