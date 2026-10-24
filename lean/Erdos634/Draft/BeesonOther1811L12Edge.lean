import Mathlib
import Erdos634.EdgeChain
import Erdos634.WallChain
import Erdos634.Draft.BeesonOther1811L12Corr

/-!
# Beeson 1811.09723 Lemma 12: hypothesis (H3) "at most two tiles per joining edge" derived from a real `Dissection`

NOTE, UNAUDITED.  Credit: Michael Beeson (1811.09723, Lemma 12), Beeson-Rosu, Zhang, Laczkovich, Herdt.
Formalization debt, not progress on the /goal outcomes.

The geometric fact "two triangles sharing an edge on the same side of its line have overlapping interiors" is ALREADY in the repo
(`EdgeDisjoint.interiors_meet_of_same_side`, `Geometry.Dissection.no_second_tile_same_side`); it is reused, not re-proved.  (Note it needs no
congruence of the two triangles.)  This file adds the counting step:

* `HasEdge T p q`: the segment `pq` is an edge of `T` (either orientation).
* `edge_tiles_card_le_two`: in a `Dissection`, at most two tiles have the edge `pq` (`p ≠ q`): the two sides of the line each carry at most one.
* `lemma12_hfib_of_dissection`, `lemma12_corrected_count_dissection`: hypothesis (H3) of `lemma12_corrected_count` is discharged for a real dissection.
  (H1 and H2 remain hypotheses: H2 is the geometric content of Beeson's printed case analysis.)
-/

namespace Erdos634.Draft.BeesonOther1811L12Edge

open Erdos634.Geometry
open scoped Classical

/-- The segment `pq` is an edge of `T`. -/
def HasEdge (T : Tri) (p q : Plane) : Prop :=
  ∃ k : Fin 3, (T.pts k = p ∧ T.pts (k + 1) = q) ∨ (T.pts k = q ∧ T.pts (k + 1) = p)

theorem HasEdge.symm {T : Tri} {p q : Plane} (h : HasEdge T p q) : HasEdge T q p := by
  obtain ⟨k, hk | hk⟩ := h
  · exact ⟨k, Or.inr hk⟩
  · exact ⟨k, Or.inl hk⟩

/-- All vertices of `T` lie on the closed side `cross (q-p) (y-p) ≤ 0` of the line `pq`. -/
def Lside (T : Tri) (p q : Plane) : Prop := ∀ m : Fin 3, cross (q - p) (T.pts m - p) ≤ 0

theorem cross_swap (p q y : Plane) : cross (p - q) (y - q) = - cross (q - p) (y - p) := by
  simp only [cross, PiLp.sub_apply]; ring

theorem cross_pp (p q : Plane) : cross (q - p) (p - p) = 0 := by
  simp [cross]

theorem cross_qp (p q : Plane) : cross (q - p) (q - p) = 0 := cross_self _

theorem vert_cases (T : Tri) (p q : Plane) (k : Fin 3)
    (hk : (T.pts k = p ∧ T.pts (k + 1) = q) ∨ (T.pts k = q ∧ T.pts (k + 1) = p)) (m : Fin 3) :
    T.pts m = p ∨ T.pts m = q ∨ m = k + 2 := by
  have hfin : ∀ k m : Fin 3, m = k ∨ m = k + 1 ∨ m = k + 2 := by decide
  rcases hfin k m with h | h | h
  · subst h; rcases hk with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · subst h; rcases hk with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inl h2
  · exact Or.inr (Or.inr h)

/-- Every tile with edge `pq` lies on one closed side of the line. -/
theorem HasEdge.side {T : Tri} {p q : Plane} (h : HasEdge T p q) : Lside T p q ∨ Lside T q p := by
  obtain ⟨k, hk⟩ := h
  by_cases hw : cross (q - p) (T.pts (k + 2) - p) ≤ 0
  · left
    intro m
    rcases vert_cases T p q k hk m with h | h | h
    · rw [h]; exact (cross_pp p q).le
    · rw [h]; exact (cross_qp p q).le
    · rw [h]; exact hw
  · right
    have hw := not_le.mp hw
    intro m
    rcases vert_cases T p q k hk m with h | h | h
    · rw [h]; rw [show cross (p - q) (p - q) = 0 from cross_self _]
    · rw [h]; simp [cross]
    · rw [h, cross_swap]; linarith

theorem Tri.coord_mid {T : Tri} {p q : Plane} (hpq : p ≠ q) (h : HasEdge T p q) :
    ∃ m : Fin 3, T.basis.coord m (((1:ℝ)/2) • p + ((1:ℝ)/2) • q) = 0 ∧
      ∀ j, j ≠ m → 0 < T.basis.coord j (((1:ℝ)/2) • p + ((1:ℝ)/2) • q) := by
  obtain ⟨k, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · obtain ⟨hm, hn1, hn2⟩ := mem_ne_ends_of_avg hpq (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
    have hedge : ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ∈ T.edge k := by
      rw [Tri.edge, h1, h2]; exact hm
    exact ⟨k + 2, T.onEdge_param hedge (by rw [h1]; exact hn1) (by rw [h2]; exact hn2)⟩
  · obtain ⟨hm, hn1, hn2⟩ := mem_ne_ends_of_avg (A := q) (B := p) hpq
      (right_mem_segment ℝ q p) (left_mem_segment ℝ q p)
    have hedge : ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ∈ T.edge k := by
      rw [Tri.edge, h1, h2]; exact hm
    exact ⟨k + 2, T.onEdge_param hedge (by rw [h1]; exact hn1) (by rw [h2]; exact hn2)⟩

/-- Two distinct tiles of a dissection cannot both have edge `pq` and lie on the same closed side. -/
theorem same_side_false {N : ℕ} (D : Dissection N) {i j : Fin N} (hij : i ≠ j) {p q : Plane}
    (hpq : p ≠ q) (hi : HasEdge (D.tile i) p q) (hj : HasEdge (D.tile j) p q)
    (Li : Lside (D.tile i) p q) (Lj : Lside (D.tile j) p q) : False := by
  have hu : q - p ≠ 0 := sub_ne_zero.mpr (Ne.symm hpq)
  obtain ⟨m₁, hm₁, ho₁⟩ := Tri.coord_mid hpq hi
  obtain ⟨m₂, hm₂, ho₂⟩ := Tri.coord_mid hpq hj
  have hle : ∀ T : Tri, Lside T p q → ∀ y ∈ T.carrier, crossL (q - p) y ≤ cross (q - p) p := by
    intro T LT
    refine Tri.carrier_subset_halfplane T (crossL (q - p)) (cross (q - p) p) (fun m => ?_)
    have := LT m
    rw [crossL_apply]
    rw [cross_sub_right] at this
    linarith
  have hfx : crossL (q - p) (((1:ℝ)/2) • p + ((1:ℝ)/2) • q) = cross (q - p) p := by
    have hq : cross (q - p) q = cross (q - p) p := by
      have := cross_qp p q
      rw [cross_sub_right] at this
      linarith
    rw [crossL_apply, cross_add_right, cross_smul_right, cross_smul_right, hq]; ring
  exact Dissection.no_second_tile_same_side D hij (crossL (q - p)) (cross (q - p) p)
    (crossL_ne_zero hu) (hle _ Li) (hle _ Lj) hfx hm₁ ho₁ hm₂ ho₂

/-- **At most two tiles of a dissection have a given edge `pq`** (one on each side of its line). -/
theorem edge_tiles_card_le_two {N : ℕ} (D : Dissection N) {p q : Plane} (hpq : p ≠ q) :
    (Finset.univ.filter (fun i : Fin N => HasEdge (D.tile i) p q)).card ≤ 2 := by
  have hmap : ∀ i ∈ Finset.univ.filter (fun i : Fin N => HasEdge (D.tile i) p q),
      (fun i => decide (Lside (D.tile i) p q)) i ∈ (Finset.univ : Finset Bool) := fun _ _ => Finset.mem_univ _
  have hinj : Set.InjOn (fun i => decide (Lside (D.tile i) p q))
      (Finset.univ.filter (fun i : Fin N => HasEdge (D.tile i) p q) : Set (Fin N)) := by
    intro i hi j hj hσ
    by_contra hij
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi hj
    simp only at hσ
    by_cases hLi : Lside (D.tile i) p q
    · have hLj : Lside (D.tile j) p q := by
        by_contra h
        simp [hLi, h] at hσ
      exact same_side_false D hij hpq hi hj hLi hLj
    · have hLj : ¬ Lside (D.tile j) p q := by
        intro h
        simp [hLi, h] at hσ
      have Ri := (hi.side).resolve_left hLi
      have Rj := (hj.side).resolve_left hLj
      exact same_side_false D hij (Ne.symm hpq) hi.symm hj.symm Ri Rj
  calc _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card_of_injOn _ hmap hinj
    _ = 2 := by simp

/-- Hypothesis (H3) of `lemma12_corrected_count` for a real dissection: `e x` names the corner whose joining edge
`edgeP (e x) edgeQ (e x)` the join tile `x` carries. -/
theorem lemma12_hfib_of_dissection {N : ℕ} (D : Dissection N) (J : Finset (Fin N))
    (edgeP edgeQ : Fin 3 → Plane) (hne : ∀ i, edgeP i ≠ edgeQ i) (e : Fin N → Fin 3)
    (hJ : ∀ x ∈ J, HasEdge (D.tile x) (edgeP (e x)) (edgeQ (e x))) :
    ∀ i, (J.filter (fun x => e x = i)).card ≤ 2 := by
  intro i
  refine le_trans (Finset.card_le_card (t := Finset.univ.filter (fun y : Fin N => HasEdge (D.tile y) (edgeP i) (edgeQ i))) ?_) (edge_tiles_card_le_two D (hne i))
  intro x hx
  rw [Finset.mem_filter] at hx
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  have := hJ x hx.1
  rw [hx.2] at this
  exact this

/-- `lemma12_corrected_count` with (H3) discharged from a real `Dissection`. -/
theorem lemma12_corrected_count_dissection {N : ℕ} (D : Dissection N) (J : Finset (Fin N))
    (c : Fin 3 → Fin N) (e : Fin N → Fin 3) (edgeP edgeQ : Fin 3 → Plane) (hne : ∀ i, edgeP i ≠ edgeQ i)
    (hJ : ∀ x ∈ J, HasEdge (D.tile x) (edgeP (e x)) (edgeQ (e x)))
    (hcJ : ∀ i, c i ∈ J) (hcinj : Function.Injective c) (hce : ∀ i, e (c i) = i) :
    3 ≤ J.card ∧ J.card ≤ 6 :=
  Erdos634.Draft.BeesonOther1811L12Corr.lemma12_corrected_count J c e hcJ hcinj hce
    (lemma12_hfib_of_dissection D J edgeP edgeQ hne e hJ)

/-- Non-vacuity of the edge hypothesis: every tile has the edge `pts 0 pts 1`. -/
theorem hasEdge_witness (T : Tri) : HasEdge T (T.pts 0) (T.pts 1) := ⟨0, Or.inl ⟨rfl, rfl⟩⟩

end Erdos634.Draft.BeesonOther1811L12Edge

#print axioms Erdos634.Draft.BeesonOther1811L12Edge.edge_tiles_card_le_two
#print axioms Erdos634.Draft.BeesonOther1811L12Edge.lemma12_corrected_count_dissection
