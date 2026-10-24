import Erdos634.Draft.BeesonMap18j
import Erdos634.WallThird

/-!
# VertexFan 3, part 6: Beeson (1206.2229 v4) Lemma 19 for the BOUNDARY edges of the target

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 19), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`BeesonMap18h.lemma19_dirs` covers the oriented edges of the TILES.  Here the sides of the target are added:
* `leftUnit_target_eq`: a tile edge lying on the line of side `k` of the target (both endpoints on `wallFun D.target k = 0`) has the
  same `leftUnit` as that side (both triangles lie on the same, interior, side of the line);
* `lemma19_target`: for a `CongruentDissection` with the hypotheses of `lemma19_dirs`, the direction of every side of the target differs from
  the direction of any tile edge by `n delta + eps pi`; `lemma19_target_target`: the same for two sides of the target.
The covering of side `k` by tile edges is `Dissection.side_walk` (so a tile edge on the side exists).  No corner fan is needed.
-/

open Erdos634.Geometry Erdos634.SideWall Erdos634.Draft.BeesonMap18h

namespace Erdos634.BeesonFan3

theorem unit_smul_of_pos {u v : Plane} {c : ℝ} (hc : 0 < c) (hu : u ≠ 0) (hv : v = c • u) :
    ‖v‖⁻¹ • v = ‖u‖⁻¹ • u := by
  have hun : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu
  subst hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, smul_smul]
  congr 1
  field_simp

theorem leftUnit_target_eq {N : ℕ} (D : Dissection N) (k : Fin 3) (i : Fin N) (l : Fin 3)
    (h0 : wallFun D.target k ((D.tile i).pts l) = 0) (h1 : wallFun D.target k ((D.tile i).pts (l + 1)) = 0) :
    D.target.leftUnit k = (D.tile i).leftUnit l := by
  set g := wallFun D.target k with hg
  have hn : rotVec g.linear ≠ 0 := rotVec_ne_zero (wallFun_linear_ne_zero D.target k)
  have hk0 : g (D.target.pts k) = 0 := wallFun_eq_zero D.target k (left_mem_segment ℝ _ _)
  have hk1 : g (D.target.pts (k + 1)) = 0 := wallFun_eq_zero D.target k (right_mem_segment ℝ _ _)
  have hker : ∀ a b : Plane, g a = 0 → g b = 0 → cross (rotVec g.linear) (a - b) = 0 := by
    intro a b ha hb
    rw [← rotVec_spec]
    have := AffineMap.linearMap_vsub g a b
    simp only [vsub_eq_sub] at this
    rw [this, ha, hb]; simp
  have hneg : ∀ a b : Plane, cross (rotVec g.linear) (a - b) = 0 → cross (rotVec g.linear) (-(a - b)) = 0 := by
    intro a b h
    simp only [cross, PiLp.neg_apply, PiLp.sub_apply] at h ⊢
    linarith
  have hu0 : cross (rotVec g.linear) (D.target.leftDir k) = 0 := by
    rcases D.target.leftDir_eq_or k with h | h
    · rw [h]; exact hker _ _ hk1 hk0
    · rw [h]; exact hneg _ _ (hker _ _ hk1 hk0)
  have hv0 : cross (rotVec g.linear) ((D.tile i).leftDir l) = 0 := by
    rcases (D.tile i).leftDir_eq_or l with h | h
    · rw [h]; exact hker _ _ h1 h0
    · rw [h]; exact hneg _ _ (hker _ _ h1 h0)
  have hcross := cross_eq_zero_of_common_ker hn hu0 hv0
  obtain ⟨τ, hτ⟩ := parallel_of_cross_eq_zero (D.target.leftDir_ne_zero k) hcross
  obtain ⟨y, hy⟩ := (D.tile i).interior_nonempty
  have hyT := (D.tile i).interior_coord_pos hy
  have hyD : y ∈ interior D.target.carrier := interior_mono (tile_subset_target D i) hy
  have hyD' := D.target.interior_coord_pos hyD
  have c1 := (D.tile i).interior_left_of_leftDir l hyT
  have c2 := D.target.interior_left_of_leftDir k hyD'
  have hpar : cross (D.target.leftDir k) ((D.tile i).pts l - D.target.pts k) = 0 :=
    cross_eq_zero_of_common_ker hn hu0 (hker _ _ h0 hk0)
  have hτpos : 0 < τ := by
    rw [hτ] at c1
    have e : cross (τ • D.target.leftDir k) (y - (D.tile i).pts l) =
        τ * cross (D.target.leftDir k) (y - D.target.pts k) := by
      simp only [cross, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hpar ⊢
      linear_combination (-τ) * hpar
    rw [e] at c1
    by_contra hnot
    push Not at hnot
    nlinarith
  apply Subtype.ext
  exact (unit_smul_of_pos hτpos (D.target.leftDir_ne_zero k) hτ).symm

/-- A tile edge lying on side `k` of the target exists (the side is covered by tile edges). -/
theorem wall_tile_edge {N : ℕ} (D : Dissection N) (k : Fin 3) :
    ∃ (i : Fin N) (l : Fin 3), wallFun D.target k ((D.tile i).pts l) = 0 ∧
      wallFun D.target k ((D.tile i).pts (l + 1)) = 0 := by
  obtain ⟨part, hcov, -, -⟩ := D.side_walk k
  have hmem : D.target.pts k ∈ segment ℝ (D.target.pts k) (D.target.pts (k + 1)) := left_mem_segment ℝ _ _
  rw [← hcov] at hmem
  obtain ⟨e, he, hx⟩ := Set.mem_iUnion₂.mp hmem
  have hseg : ∀ y ∈ (D.tile e.1).edge e.2, wallFun D.target k y = 0 := by
    intro y hy
    apply wallFun_eq_zero D.target k
    rw [Tri.edge, ← hcov]
    exact Set.mem_iUnion₂.mpr ⟨e, he, hy⟩
  exact ⟨e.1, e.2, hseg _ (left_mem_segment ℝ _ _), hseg _ (right_mem_segment ℝ _ _)⟩

/-- **Beeson Lemma 19, target sides vs tile edges.** -/
theorem lemma19_target {N : ℕ} (D : CongruentDissection N) {α β δ : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hδ : δ = α + β)
    (hang : ∀ m, D.model.angleAt m = α ∨ D.model.angleAt m = β ∨ D.model.angleAt m = Real.pi - α - β)
    (k : Fin 3) (j : Fin N) (l : Fin 3) :
    ∃ n ε : ℤ, (D.target.leftUnit k).angle - ((D.tile j).leftUnit l).angle
      = n • ((δ : ℝ) : Real.Angle) + ε • ((Real.pi : ℝ) : Real.Angle) := by
  obtain ⟨i, l0, h0, h1⟩ := wall_tile_edge D.toDissection k
  rw [leftUnit_target_eq D.toDissection k i l0 h0 h1]
  exact lemma19_dirs D hrel hδ hang i j l0 l

/-- **Beeson Lemma 19, two sides of the target.** -/
theorem lemma19_target_target {N : ℕ} (D : CongruentDissection N) {α β δ : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hδ : δ = α + β)
    (hang : ∀ m, D.model.angleAt m = α ∨ D.model.angleAt m = β ∨ D.model.angleAt m = Real.pi - α - β)
    (k k' : Fin 3) :
    ∃ n ε : ℤ, (D.target.leftUnit k).angle - (D.target.leftUnit k').angle
      = n • ((δ : ℝ) : Real.Angle) + ε • ((Real.pi : ℝ) : Real.Angle) := by
  obtain ⟨i, l0, h0, h1⟩ := wall_tile_edge D.toDissection k'
  rw [leftUnit_target_eq D.toDissection k' i l0 h0 h1]
  exact lemma19_target D hrel hδ hang k i l0

end Erdos634.BeesonFan3

#print axioms Erdos634.BeesonFan3.leftUnit_target_eq
#print axioms Erdos634.BeesonFan3.wall_tile_edge
#print axioms Erdos634.BeesonFan3.lemma19_target
#print axioms Erdos634.BeesonFan3.lemma19_target_target
