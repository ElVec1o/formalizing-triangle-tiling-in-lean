import Erdos634.Draft.BeesonRF19A
import Erdos634.Draft.BeesonL85G
import Erdos634.Draft.BeesonL85B
import Erdos634.Draft.BeesonFan5Gamma

/-!
# Beeson 1206.2229 v4, Lemma 15 (propagation in `Gamma_a`), degree part, conditional on the propagation step

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Definition 4, Lemmas 14 and 15; Laczkovich's graph `Gamma_a`), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed Lemma 15 has three bullets for a tiling with no `a`-relation: (1) `Gamma_a` propagates links (`PQ` a link gives a link `QR`); (2) in-degree and out-degree of every node
are 1; (3) no link can start on the boundary of `ABC`.  The printed proof of (1) is a vertex-type argument (`Q` has type `(1,1,1)` or `(3,2,0)`, hence an outgoing `a/c` or `a/b` edge).
That geometric step is NOT formalized here (it is the hypothesis `hnext`).  What is proved, on a real `Dissection`, for the corpus link relation `LinkCPrint D a` (Definition 4 with the
printed-(ii) reading):
* `lemma15_indeg`: in-degree at most 1 (`BeesonL85G.tail_unique`, no hypothesis);
* `lemma15_degrees` (bullet 2): from `hnext`, every node that is a head or a tail has exactly one incoming and exactly one outgoing link (finite degree count, `BeesonFan5.degree_balance`);
* `lemma15_no_boundary_start` (bullet 3): from `hnext` and Lemma 14 (`BeesonRF19A`), no link starts at a point outside the interior of the target (pigeonhole `BeesonL85.no_boundary_chain`).
-/

namespace Erdos634.Draft.BeesonRF19

open Erdos634.Geometry Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL83 Erdos634.Draft.BeesonL85

variable {N : ℕ}

theorem lemma15_indeg (D : Dissection N) (a : ℝ) {X X' Y : Plane} (h : LinkCPrint D a X Y)
    (h' : LinkCPrint D a X' Y) : X = X' := tail_unique D a h h'

theorem lemma15_no_boundary_start (D : Dissection N) (a : ℝ)
    (hnext : ∀ X Y, LinkCPrint D a X Y → ∃ R, LinkCPrint D a Y R)
    {q : Plane} (hq : q ∉ interior D.target.carrier) (hstart : ∃ r, LinkCPrint D a q r) : False := by
  have hF : {Y : Plane | IsVert D Y}.Finite :=
    (Set.finite_range (fun p : Fin N × Fin 3 => (D.tile p.1).pts p.2)).subset
      (fun Y ⟨i, k, h⟩ => ⟨(i, k), h⟩)
  refine no_boundary_chain (fun x y => LinkCPrint D a x y) {Y : Plane | IsVert D Y} hF
    (fun y => y ∉ interior D.target.carrier) hnext ?_ ?_ hq hstart
  · intro x x' y h h'
    exact tail_unique D a h h'
  · intro x y h
    exact ⟨h.1.2.2.1, not_not.mpr (linkCPrint_head_interior D h)⟩

theorem lemma15_degrees (D : Dissection N) (a : ℝ)
    (hnext : ∀ X Y, LinkCPrint D a X Y → ∃ R, LinkCPrint D a Y R) (v : Plane)
    (hv : (∃ X, LinkCPrint D a X v) ∨ (∃ R, LinkCPrint D a v R)) :
    (∃! X, LinkCPrint D a X v) ∧ (∃! R, LinkCPrint D a v R) := by
  classical
  have hfin : {p : Plane × Plane | LinkCPrint D a p.1 p.2}.Finite := by
    have hV : {Y : Plane | IsVert D Y}.Finite :=
      (Set.finite_range (fun p : Fin N × Fin 3 => (D.tile p.1).pts p.2)).subset
        (fun Y ⟨i, k, h⟩ => ⟨(i, k), h⟩)
    exact (hV.prod hV).subset (fun p hp => ⟨hp.1.2.1, hp.1.2.2.1⟩)
  set L : Finset (Plane × Plane) := hfin.toFinset with hL
  have hmem : ∀ p, p ∈ L ↔ LinkCPrint D a p.1 p.2 := fun p => by simp [hL]
  have hin : ∀ w, (L.filter (fun l => l.2 = w)).card ≤ 1 := by
    intro w
    rw [Finset.card_le_one]
    intro l hl l' hl'
    simp only [Finset.mem_filter, hmem] at hl hl'
    have h2 : LinkCPrint D a l'.1 l.2 := by
      have := hl'.1
      rwa [hl'.2.trans hl.2.symm] at this
    exact Prod.ext (tail_unique D a hl.1 h2) (hl.2.trans hl'.2.symm)
  have hout : ∀ w, 0 < (L.filter (fun l => l.2 = w)).card → 0 < (L.filter (fun l => l.1 = w)).card := by
    intro w hw
    obtain ⟨l, hl⟩ := Finset.card_pos.mp hw
    simp only [Finset.mem_filter, hmem] at hl
    obtain ⟨R, hR⟩ := hnext _ _ hl.1
    refine Finset.card_pos.mpr ⟨(w, R), Finset.mem_filter.mpr ⟨(hmem _).mpr ?_, rfl⟩⟩
    show LinkCPrint D a w R
    rw [← hl.2]; exact hR
  have h1 := Erdos634.BeesonFan5.lemma72_ii_of_i L hin hout v (by
    rcases hv with ⟨X, hX⟩ | ⟨R, hR⟩
    · left; exact Finset.card_pos.mpr ⟨(X, v), Finset.mem_filter.mpr ⟨(hmem _).mpr hX, rfl⟩⟩
    · right; exact Finset.card_pos.mpr ⟨(v, R), Finset.mem_filter.mpr ⟨(hmem _).mpr hR, rfl⟩⟩)
  obtain ⟨hi, ho⟩ := h1
  constructor
  · obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hi
    have hl' : l ∈ L.filter (fun l => l.2 = v) := by rw [hl]; simp
    simp only [Finset.mem_filter, hmem] at hl'
    refine ⟨l.1, hl'.2 ▸ hl'.1, fun X hX => ?_⟩
    exact tail_unique D a hX (hl'.2 ▸ hl'.1)
  · obtain ⟨l, hl⟩ := Finset.card_eq_one.mp ho
    have hl' : l ∈ L.filter (fun l => l.1 = v) := by rw [hl]; simp
    simp only [Finset.mem_filter, hmem] at hl'
    refine ⟨l.2, hl'.2 ▸ hl'.1, fun R hR => ?_⟩
    have hm : (v, R) ∈ L.filter (fun l => l.1 = v) := Finset.mem_filter.mpr ⟨(hmem _).mpr hR, rfl⟩
    rw [hl] at hm
    have : (v, R) = l := by simpa using hm
    rw [← this]

end Erdos634.Draft.BeesonRF19

#print axioms Erdos634.Draft.BeesonRF19.lemma15_indeg
#print axioms Erdos634.Draft.BeesonRF19.lemma15_no_boundary_start
#print axioms Erdos634.Draft.BeesonRF19.lemma15_degrees
