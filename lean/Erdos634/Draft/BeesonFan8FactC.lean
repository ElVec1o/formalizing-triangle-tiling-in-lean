import Erdos634.Draft.BeesonFan8Identity
import Erdos634.Draft.BeesonFan8Corner
import Erdos634.Draft.BeesonFan5L8
import Erdos634.WallThird

/-!
# SpokeLabels 8, part 10: fact (C) of Beeson-Rosu Lemma 31, `Q` not a vertex (the chord `QR` cannot have a tile edge across it ending past `R`)

NOTE, UNAUDITED.  Credit: Beeson-Rosu Lemma 31 (C), Beeson 1206.2229 Lemma 8, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

* `frontier_openSegment_coord`: `R` on the frontier of a triangle and in an open segment `QW` of the triangle: some barycentric coordinate vanishes at `Q`, `R`, `W`.
* `vertex_of_two_zero`: a point with two vanishing barycentric coordinates is a vertex.
* `factC_noncorner`: with the hypotheses of `neighbor_identity` and `R` on the frontier, `False`.  (Printed (C): "Tile 1 fills the corner at P, so R is on the boundary; ... no tile edge extends
  beyond R"; for `Q` not a vertex the tile across `QR` has `alpha` at `Q` by `neighbor_identity`, so an edge of it along `QR` passes through `R`, impossible.)
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.SideWall

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem frontier_openSegment_coord (T : Tri) {Q W R : Plane} (hQ : Q ∈ T.carrier) (hW : W ∈ T.carrier)
    (hRfr : R ∈ frontier T.carrier) (hR : R ∈ openSegment ℝ Q W) :
    ∃ m', T.basis.coord m' R = 0 ∧ T.basis.coord m' Q = 0 ∧ T.basis.coord m' W = 0 := by
  have hRc : R ∈ T.carrier := by
    have := hRfr.1; rwa [T.isCompact.isClosed.closure_eq] at this
  have hnot : ¬ ∀ j, 0 < T.basis.coord j R := fun h => hRfr.2 ((T.mem_interior_iff_coord_pos R).mpr h)
  push_neg at hnot
  obtain ⟨m', hm'⟩ := hnot
  have hge : 0 ≤ T.basis.coord m' R := by
    rw [T.carrier_eq_nonneg_coord] at hRc; exact hRc m'
  have hz : T.basis.coord m' R = 0 := le_antisymm hm' hge
  rw [T.carrier_eq_nonneg_coord] at hQ hW
  obtain ⟨a, b, ha, hb, hab, hRe⟩ := hR
  have hl : R = AffineMap.lineMap Q W b := by
    rw [← hRe, AffineMap.lineMap_apply]; have : a = 1 - b := by linarith
    subst this; simp; module
  have hc : T.basis.coord m' R = T.basis.coord m' Q + b * (T.basis.coord m' W - T.basis.coord m' Q) := by
    rw [hl, AffineMap.apply_lineMap]; simp [AffineMap.lineMap_apply]; ring
  have q0 := hQ m'
  have w0 := hW m'
  refine ⟨m', hz, ?_, ?_⟩
  · have : a = 1 - b := by linarith
    subst this; nlinarith [mul_nonneg hb.le w0, mul_nonneg ha.le q0]
  · have : a = 1 - b := by linarith
    subst this; nlinarith [mul_nonneg hb.le w0, mul_nonneg ha.le q0]

theorem three_sum_one : ∀ (m m' i : Fin 3) (c : Fin 3 → ℝ), c 0 + c 1 + c 2 = 1 → m ≠ m' → c m = 0 → c m' = 0 →
    i ≠ m → i ≠ m' → c i = 1 := by
  intro m m' i c hs hne h1 h2 hi1 hi2
  fin_cases m <;> fin_cases m' <;> fin_cases i <;> simp at hne hi1 hi2 h1 h2 ⊢ <;> linarith

theorem vertex_of_two_zero (T : Tri) {Q : Plane} {m m' : Fin 3} (hne : m ≠ m')
    (h1 : T.basis.coord m Q = 0) (h2 : T.basis.coord m' Q = 0) : Q ∈ Set.range T.pts := by
  have hex : ∀ a b : Fin 3, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b := by decide
  obtain ⟨j, hja, hjb⟩ := hex m m' hne
  have hall : ∀ a b c : Fin 3, a ≠ b → c ≠ a → c ≠ b → ∀ i : Fin 3, i = a ∨ i = b ∨ i = c := by decide
  have hsum := T.basis.sum_coord_apply_eq_one Q
  rw [Fin.sum_univ_three] at hsum
  have hj : T.basis.coord j Q = 1 :=
    three_sum_one m m' j (fun i => T.basis.coord i Q) hsum hne h1 h2 hja hjb
  refine ⟨j, ?_⟩
  apply (T.basis.ext_elem)
  intro i
  rcases hall m m' j hne hja hjb i with rfl | rfl | rfl
  · rw [h1]; exact (T.basis.coord_apply_ne hja.symm)
  · rw [h2]; exact (T.basis.coord_apply_ne hjb.symm)
  · rw [hj]; exact (T.basis.coord_apply_eq _)

theorem tile_not_on_coord (D : Dissection N) (i : Fin N) (m : Fin 3)
    (h : ∀ j, D.target.basis.coord m ((D.tile i).pts j) = 0) : False := by
  have hlin := wallFun_linear_ne_zero D.target (m + 1)
  have e' : ∀ x : Fin 3, x + 1 + 2 = x := by decide
  have e := e' m
  apply hlin
  refine Erdos634.BeesonFan5.tri_not_on_line (D.tile i) (wallFun D.target (m + 1)).linear (-(wallFun D.target (m + 1) 0)) (fun j => ?_)
  have h1 : (wallFun D.target (m + 1)).linear ((D.tile i).pts j) = wallFun D.target (m + 1) ((D.tile i).pts j) - wallFun D.target (m + 1) 0 := by
    have := (wallFun D.target (m + 1)).map_vadd 0 ((D.tile i).pts j)
    simp at this; linarith
  rw [h1]
  have : wallFun D.target (m + 1) ((D.tile i).pts j) = 0 := by
    show -(D.target.basis.coord ((m + 1) + 2) ((D.tile i).pts j)) = 0
    rw [e, h j]; simp
  rw [this]; ring

/-- **Fact (C), `Q` not a vertex.**  Hypotheses of `neighbor_identity`, and `R = pts (a+2)` on the frontier: `False`. -/
theorem factC_noncorner (D : CongruentDissection N) (m : Fin 3) (t1 t3 : Fin N) (h13 : t1 ≠ t3) (a pa ra : Fin 3)
    (hpr : (pa = a + 1 ∧ ra = a + 2) ∨ (pa = a + 2 ∧ ra = a + 1))
    (h0 : D.target.basis.coord m ((D.tile t1).pts a) = 0)
    (hpos : ∀ j, j ≠ m → 0 < D.target.basis.coord j ((D.tile t1).pts a))
    (hQfr : (D.tile t1).pts a ∈ frontier D.target.carrier) (hv : (D.tile t1).pts a ∉ Set.range D.target.pts)
    (hP : D.target.basis.coord m ((D.tile t1).pts pa) = 0)
    (b3 : Fin 3) (hP3 : D.target.basis.coord m ((D.tile t3).pts b3) = 0) (hP3Q : (D.tile t3).pts b3 ≠ (D.tile t1).pts a)
    (h1 : (D.tile t1).localAngle ((D.tile t1).pts a) = mA D 1)
    (h3 : (D.tile t3).localAngle ((D.tile t1).pts a) = mA D 2)
    (hγ : Real.pi / 2 < mA D 2) (hirr : ¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1)
    (hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2))
    (hac : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1))
    (hcP : dist ((D.tile t1).pts a) ((D.tile t1).pts pa) = dist (D.model.pts 0) (D.model.pts 1))
    (hRfr : (D.tile t1).pts ra ∈ frontier D.target.carrier) : False := by
  obtain ⟨z, -, -, -, k', m', hk', hm', hseg⟩ :=
    neighbor_identity D m t1 t3 h13 a pa ra hpr h0 hpos hQfr hv hP b3 hP3 hP3Q h1 h3 hγ hirr hab hac hcP
  have hcarr : ∀ (i : Fin N) (k : Fin 3), (D.tile i).pts k ∈ D.target.carrier := by
    intro i k; rw [← D.covers]; exact Set.mem_iUnion.mpr ⟨i, pts_mem_carrier _ k⟩
  obtain ⟨mm, hR0, hQ0, -⟩ := frontier_openSegment_coord D.target (hcarr z k') (hcarr z m') hRfr hseg
  rw [hk'] at hQ0
  by_cases hmm : m = mm
  · subst hmm
    apply tile_not_on_coord D.toDissection t1 m
    intro j
    have hall : ∀ a j : Fin 3, j = a ∨ j = a + 1 ∨ j = a + 2 := by decide
    rcases hall a j with h | h | h
    · rw [h]; exact h0
    · rcases hpr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h, ← h1]; exact hP
      · rw [h, ← h2]; exact hR0
    · rcases hpr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h, ← h2]; exact hR0
      · rw [h, ← h1]; exact hP
  · exact hv (vertex_of_two_zero D.target hmm h0 hQ0)

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.frontier_openSegment_coord
#print axioms Erdos634.Draft.BeesonFan.vertex_of_two_zero
#print axioms Erdos634.Draft.BeesonFan.tile_not_on_coord
#print axioms Erdos634.Draft.BeesonFan.factC_noncorner
