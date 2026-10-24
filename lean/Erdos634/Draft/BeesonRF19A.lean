import Erdos634.Draft.BeesonL83A

/-!
# Beeson 1206.2229 v4, Lemma 14: no link of `Gamma_a` terminates at a point of the boundary of `ABC`

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Definition 4, Lemma 14; Laczkovich's graph `Gamma_a`), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed Lemma 14: "No link of `Gamma_a` terminates at a point of the boundary of `ABC`."  Printed proof: if `XY` is a link and `Y` lies on the boundary,
`XY` is an internal segment, so it meets the interior of `ABC`; `ABC` is convex, so the extension of `XY` past `Y` lies outside `ABC`; hence no tile is
supported by it, contrary to clause (iii).

The link relation of `Gamma_a` is the corpus relation `BeesonL71.LinkC D a` (and the printed-(ii) variant `LinkCPrint D a`) with the edge length `a` as the parameter
(Definition 4 is Definition 6.1 of 1206.1974 with `a` for `c`; the corpus reading of clause (iii) is recorded in `BeesonL71D`).
* `head_interior_of_beyond`: the convexity core, for any convex `K`.
* `linkC_head_interior`, `linkCPrint_head_interior`: the head `Y` of a link is an interior point of the target; in particular not on the boundary (`..._notMem_frontier`).
* `core_witness`: the hypotheses of the core are satisfiable on every triangle (vertex, midpoint to the centroid-like interior point, and the point beyond).
-/

namespace Erdos634.Draft.BeesonRF19

open Erdos634.Geometry Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL83

variable {N : ℕ}

theorem head_interior_of_beyond {K : Set Plane} (hK : Convex ℝ K) {X Y : Plane}
    (hseg : openSegment ℝ X Y ⊆ interior K) {t : ℝ} (ht : 0 < t) (hZ : Y + t • (Y - X) ∈ K) :
    Y ∈ interior K := by
  have hM : (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y ∈ interior K :=
    hseg ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hcl : Y + t • (Y - X) ∈ closure K := subset_closure hZ
  have hsub := hK.openSegment_interior_closure_subset_interior hM hcl
  refine hsub ?_
  have hs : (0 : ℝ) < 1 + 2 * t := by linarith
  refine ⟨1 - 1 / (1 + 2 * t), 1 / (1 + 2 * t), ?_, by positivity, by ring, ?_⟩
  · have : 1 / (1 + 2 * t) < 1 := by
      rw [div_lt_one hs]; linarith
    linarith
  · match_scalars <;> field_simp <;> ring

theorem linkC_head_interior (D : Dissection N) {c : ℝ} {X Y : Plane} (h : LinkC D c X Y) :
    Y ∈ interior D.target.carrier := by
  obtain ⟨hint, -, σ, -, -, -, -, -, ⟨i, m, -, -, hY⟩, -⟩ := h
  have hsub := tile_subset_target D i
  rcases hY with ⟨-, t, ht, hm⟩ | ⟨-, t, ht, hm⟩
  · exact head_interior_of_beyond D.target.convex hint.2.2.2.2 ht
      (hsub (by rw [← hm]; exact subset_convexHull ℝ _ ⟨_, rfl⟩))
  · exact head_interior_of_beyond D.target.convex hint.2.2.2.2 ht
      (hsub (by rw [← hm]; exact subset_convexHull ℝ _ ⟨_, rfl⟩))

theorem linkC_head_notMem_frontier (D : Dissection N) {c : ℝ} {X Y : Plane} (h : LinkC D c X Y) :
    Y ∉ frontier D.target.carrier := fun hf => hf.2 (linkC_head_interior D h)

theorem linkCPrint_head_interior (D : Dissection N) {c : ℝ} {X Y : Plane} (h : LinkCPrint D c X Y) :
    Y ∈ interior D.target.carrier := by
  obtain ⟨hint, -, σ, -, -, -, -, -, ⟨i, m, -, -, hY⟩, -⟩ := h
  have hsub := tile_subset_target D i
  rcases hY with ⟨-, t, ht, hm⟩ | ⟨-, t, ht, hm⟩
  · exact head_interior_of_beyond D.target.convex hint.2.2.2.2 ht
      (hsub (by rw [← hm]; exact subset_convexHull ℝ _ ⟨_, rfl⟩))
  · exact head_interior_of_beyond D.target.convex hint.2.2.2.2 ht
      (hsub (by rw [← hm]; exact subset_convexHull ℝ _ ⟨_, rfl⟩))

theorem linkCPrint_head_notMem_frontier (D : Dissection N) {c : ℝ} {X Y : Plane} (h : LinkCPrint D c X Y) :
    Y ∉ frontier D.target.carrier := fun hf => hf.2 (linkCPrint_head_interior D h)

/-- Satisfiability of the hypotheses of the core on every triangle `T`: `X` a vertex, `Y` the midpoint of `X` and an interior point `G`,
`openSegment X Y ⊆ interior`, and `Z = Y + 1 (Y - X) = G` lies in `T`; the conclusion `Y ∈ interior` then holds. -/
theorem core_witness (T : Tri) :
    ∃ X Y : Plane, X ≠ Y ∧ openSegment ℝ X Y ⊆ interior T.carrier ∧ ∃ t : ℝ, 0 < t ∧ Y + t • (Y - X) ∈ T.carrier ∧
      Y ∈ interior T.carrier := by
  obtain ⟨G, hG⟩ := T.interior_nonempty
  have hXc : T.pts 0 ∈ closure T.carrier := subset_closure (subset_convexHull ℝ _ ⟨0, rfl⟩)
  have hne : T.pts 0 ≠ G := by
    intro h
    exact T.notMem_interior_of_mem_edge (j := 0) (x := T.pts 0) (left_mem_segment ℝ _ _) (h ▸ hG)
  have hne' : T.pts 0 ≠ (1 / 2 : ℝ) • T.pts 0 + (1 / 2 : ℝ) • G := by
    intro h
    apply hne
    have h2 : G - T.pts 0 = (2 : ℝ) • ((1 / 2 : ℝ) • T.pts 0 + (1 / 2 : ℝ) • G - T.pts 0) := by module
    rw [← h, sub_self, smul_zero] at h2
    exact (sub_eq_zero.mp h2).symm
  have hopen : openSegment ℝ G (T.pts 0) ⊆ interior T.carrier :=
    T.convex.openSegment_interior_closure_subset_interior hG hXc
  refine ⟨T.pts 0, (1 / 2 : ℝ) • T.pts 0 + (1 / 2 : ℝ) • G, hne', ?_, 1, one_pos, ?_, ?_⟩
  · rintro z ⟨a, b, ha, hb, hab, rfl⟩
    apply hopen
    exact ⟨b / 2, a + b / 2, by positivity, by positivity, by linarith, by module⟩
  · have : (1 / 2 : ℝ) • T.pts 0 + (1 / 2 : ℝ) • G + (1 : ℝ) • ((1 / 2 : ℝ) • T.pts 0 + (1 / 2 : ℝ) • G - T.pts 0) = G := by
      module
    rw [this]; exact interior_subset hG
  · exact hopen ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩

end Erdos634.Draft.BeesonRF19

#print axioms Erdos634.Draft.BeesonRF19.head_interior_of_beyond
#print axioms Erdos634.Draft.BeesonRF19.linkC_head_interior
#print axioms Erdos634.Draft.BeesonRF19.linkCPrint_head_interior
#print axioms Erdos634.Draft.BeesonRF19.core_witness
