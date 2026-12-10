import Erdos634.Draft.Wk58E

/-!
# Wk58F: gluing a list of labelled pieces; zero total defect is regularity (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335: "In this way we decomposed A into nonoverlapping triangles ... It is easy to see that the tiling obtained is regular").

`LD.closed`: the region of an `LD` is closed.  `ld_list`: a list of `LD` pieces with pairwise disjoint interiors glues to `LD M0 (union) (sum of defects)`.
`ld_regular_of_sum_zero`: if the summed defect vanishes at every point, there is a `RegularPQ` congruent region dissection of the union with model `M0`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.Wk36

namespace Erdos634.Draft.Wk58

theorem LD.closed {M0 : Tri} {R : Set Plane} {d : Plane → ℤ} (h : LD M0 R d) : IsClosed R := by
  obtain ⟨N, C, idx, m, r, a, c⟩ := h
  rw [← r, ← C.covers]
  exact isClosed_iUnion_of_finite (fun i => (C.tile i).isCompact.isClosed)

theorem disj_biUnion_sets (A : Set Plane) (L : List (Set Plane × (Plane → ℤ))) (hc : ∀ p ∈ L, IsClosed p.1)
    (h : ∀ p ∈ L, Disjoint (interior p.1) (interior A)) :
    Disjoint (interior (⋃ p ∈ L, p.1)) (interior A) := by
  induction L with
  | nil => simp
  | cons p0 L ih =>
    have e : (⋃ p ∈ p0 :: L, p.1) = p0.1 ∪ ⋃ p ∈ L, p.1 := by
      ext x; simp
    rw [e]
    have hcl : IsClosed (⋃ p ∈ L, p.1) :=
      (L.finite_toSet).isClosed_biUnion (fun p hp => hc p (List.mem_cons_of_mem _ hp))
    exact interior_union_disj (hc p0 (List.mem_cons_self ..)) hcl (h p0 (List.mem_cons_self ..))
      (ih (fun p hp => hc p (List.mem_cons_of_mem _ hp)) (fun p hp => h p (List.mem_cons_of_mem _ hp)))

theorem ld_list (M0 : Tri) (L : List (Set Plane × (Plane → ℤ))) (h : ∀ p ∈ L, LD M0 p.1 p.2)
    (hp : L.Pairwise (fun p p' => Disjoint (interior p.1) (interior p'.1))) :
    LD M0 (⋃ p ∈ L, p.1) (fun X => (L.map (fun p => p.2 X)).sum) := by
  induction L with
  | nil =>
    refine LD.congr_R (LD.empty M0) ?_
    simp
  | cons p0 L ih =>
    obtain ⟨hh0, hh1⟩ := List.pairwise_cons.mp hp
    have h2 := ih (fun p hp' => h p (List.mem_cons_of_mem _ hp')) hh1
    have hd : Disjoint (interior p0.1) (interior (⋃ p ∈ L, p.1)) :=
      (disj_biUnion_sets p0.1 L (fun p hp' => (h p (List.mem_cons_of_mem _ hp')).closed)
        (fun p hp' => (hh0 p hp').symm)).symm
    have h3 := LD.union (h p0 (List.mem_cons_self ..)) h2 hd
    refine LD.congr_d (LD.congr_R h3 ?_) ?_
    · ext x; simp
    · intro X; simp

theorem ld_regular_of_sum_zero (M0 : Tri) (L : List (Set Plane × (Plane → ℤ))) (h : ∀ p ∈ L, LD M0 p.1 p.2)
    (hp : L.Pairwise (fun p p' => Disjoint (interior p.1) (interior p'.1)))
    (hz : ∀ X, (L.map (fun p => p.2 X)).sum = 0) :
    ∃ (N : ℕ) (C : CongruentRegionDissection N), C.model = M0 ∧ C.region = (⋃ p ∈ L, p.1) ∧ RegularPQ C :=
  LD.regular (LD.congr_d (ld_list M0 L h hp) (fun X => hz X))

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.ld_list
#print axioms Erdos634.Draft.Wk58.ld_regular_of_sum_zero
