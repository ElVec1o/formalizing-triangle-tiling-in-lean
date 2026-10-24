import Erdos634.Draft.BeesonColoring2Unc
import Erdos634.Draft.BeesonColoringConn

/-!
# Beeson (arXiv 1206.2229v4) Lemma 12 as printed: existence AND uniqueness of the black/white colouring, normalised at the tile at vertex B

NOTE, UNAUDITED (depends on the unaudited `lacz51_all`).  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 12), Laczkovich
(DCG 48 (2012); Discrete Math. 140 (1995)), Beeson-Zhang.  Formalization debt.

Printed Lemma 12: if `ABC` is `N`-tiled by a tile with `3 alpha + 2 beta = pi` and `ABC` is not similar to the tile, the tiles
can be coloured black/white so that tiles on opposite sides of each interior edge get opposite colours, "and the color of one
tile at vertex B is specified to be black".  Here: `lemma12_printed_h1unc`: for every tile `i0` there is exactly one proper
colouring with `i0` black (existence: flux route `exists_signs1_h1unc`, Lemma 1 from `lemma1_unconditional`; uniqueness up to
swapping: `Dissection.colouring_unique'`, connectivity of the adjacency graph, `BeesonColoringConn`); each vertex of the target
lies in some tile (so "the tile at B" exists).  NOT here: Beeson's path-parity proof (see PROGRESS_COLOR.md).
-/

open scoped Classical

namespace Erdos634.BeesonColoring2

open Erdos634.Geometry Erdos634.BeesonColoring Erdos634.BeesonH1 Erdos634.Draft.FluxGridWitness

variable {N : ℕ}

theorem properColouring_neg {D : Dissection N} {ε : Fin N → ℤ} (h : D.ProperColouring ε) :
    D.ProperColouring (fun i => - ε i) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rcases h.1 i with a | a <;> simp [a]
  · have := h.2 i j hij; simp [this]

theorem colouring_unique_normalised (D : Dissection N) {ε ε' : Fin N → ℤ} (h : D.ProperColouring ε)
    (h' : D.ProperColouring ε') (i0 : Fin N) (h0 : ε i0 = ε' i0) : ε' = ε := by
  rcases D.colouring_unique' h h' with e | e
  · exact e
  · exfalso
    have := congrFun e i0
    simp only at this
    rcases h.1 i0 with a | a <;> omega

/-- **Beeson Lemma 12** (printed, normalised): for every tile `i0` there is exactly one proper colouring making `i0` black. -/
theorem lemma12_printed_h1unc (D : CongruentDissection N) {α β a b c : ℝ}
    (hrel : 3 * α + 2 * β = Real.pi) (h : D.model.ThreeAlphaData α β a b c)
    (hns : ¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β)) :
    (∀ i0 : Fin N, ∃! ε : Fin N → ℤ, D.toDissection.ProperColouring ε ∧ ε i0 = 1) ∧
    (∀ k : Fin 3, ∃ i : Fin N, D.target.pts k ∈ (D.tile i).carrier) := by
  refine ⟨fun i0 => ?_, fun k => ?_⟩
  · obtain ⟨ε, -, hε⟩ := exists_signs1_h1unc D hrel h hns
    rcases hε.1 i0 with a | a
    · exact ⟨ε, ⟨hε, a⟩, fun ε' ⟨h', e'⟩ =>
        colouring_unique_normalised D.toDissection hε h' i0 (by rw [a, e'])⟩
    · refine ⟨fun i => - ε i, ⟨properColouring_neg hε, by simp [a]⟩, fun ε' ⟨h', e'⟩ => ?_⟩
      exact colouring_unique_normalised D.toDissection (properColouring_neg hε) h' i0 (by simp [a, e'])
  · have hm : D.target.pts k ∈ D.target.carrier := subset_convexHull ℝ _ ⟨k, rfl⟩
    rw [← D.covers] at hm
    simpa using hm

/-- Witness: at Beeson's 77-tiling both halves hold (the colouring with a prescribed black tile exists and is unique). -/
theorem lemma12_wit77 : ∃ D : CongruentDissection 77,
    D.model.ThreeAlphaData α44 β44 2 3 4 ∧
    (¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α44 β44 (2 * α44 + β44)) ∧
    (∀ i0 : Fin 77, ∃! ε : Fin 77 → ℤ, D.toDissection.ProperColouring ε ∧ ε i0 = 1) ∧
    (∀ k : Fin 3, ∃ i : Fin 77, D.target.pts k ∈ (D.tile i).carrier) := by
  obtain ⟨D, h, -, -, -, hns, -⟩ := wit77
  exact ⟨D, h, hns, lemma12_printed_h1unc D three_α_two_β h hns⟩

end Erdos634.BeesonColoring2

#print axioms Erdos634.BeesonColoring2.colouring_unique_normalised
#print axioms Erdos634.BeesonColoring2.lemma12_printed_h1unc
#print axioms Erdos634.BeesonColoring2.lemma12_wit77
