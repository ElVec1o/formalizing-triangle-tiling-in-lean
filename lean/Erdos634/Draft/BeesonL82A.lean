import Erdos634.Draft.BeesonL81E
import Erdos634.Draft.BeesonL72E

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP M1a: chain edges of the wall functional  <->  `Supp` / `OnSide` tiles of `LinkC'`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Def. 6.1, Lemma 7.2 (i)), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

For a wall `[X, R]` the wall functional is `g = g0 + eps * cross (R - X) (. - X)` (`eps = 1`: `crossL (R-X)`, near chain `lineChain f c0`, tiles with `crX <= 0`, `OnSide false`;
`eps = -1`: the far chain `lineChain (-f) (-c0)`, `OnSide true`).  `chain_supp` / `supp_chain` translate between `e in lineChain g g0` with `edge e subset [X,R]` and the
`Supp D X R i m` / `OnSide` data of `LinkC'` (edge `e` = edge `(e.2)` = the edge opposite vertex `m = e.2 + 2`).
-/

open Erdos634.Geometry Erdos634.Draft.BeesonL71

namespace Erdos634.Draft.BeesonL82

variable {N : ℕ}

theorem fin3_a (a : Fin 3) : a + 2 + 1 = a := by revert a; decide
theorem fin3_b (a : Fin 3) : a + 2 + 2 = a + 1 := by revert a; decide
theorem fin3_c (a : Fin 3) : a + 1 + 1 = a + 2 := by revert a; decide
theorem fin3_d (a : Fin 3) : a + 1 + 2 = a := by revert a; decide

theorem crX_eq (X Y Z : Plane) : crX X Y Z = cross (Y - X) (Z - X) := rfl

theorem cross_sub_eq (u X y : Plane) : cross u (y - X) = cross u y - cross u X := by
  simp only [cross, PiLp.sub_apply]; ring

/-- The third vertex of a chain tile is strictly off the line. -/
theorem third_off (T : Tri) (g : Plane →ₗ[ℝ] ℝ) (g0 : ℝ) (hg : g ≠ 0) (k : Fin 3) (h1 : g (T.pts k) = g0)
    (h2 : g (T.pts (k + 1)) = g0) : g (T.pts (k + 2)) ≠ g0 := by
  intro h3
  refine two_vertices_on_line T g g0 hg (fun i => ?_)
  have h : ∀ i k : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  rcases h i k with rfl | rfl | rfl
  · exact h1
  · exact h2
  · exact h3

/-- Chain edge inside the wall `[X, R]`  =>  `Supp` and the strict sign of the opposite vertex. -/
theorem chain_supp (D : Dissection N) {X R : Plane} (g : Plane →ₗ[ℝ] ℝ) (g0 eps : ℝ) (hg : g ≠ 0)
    (hgf : ∀ y, g y = g0 + eps * cross (R - X) (y - X)) {e : Fin N × Fin 3} (he : e ∈ D.lineChain g g0)
    (hsub : (D.tile e.1).edge e.2 ⊆ segment ℝ X R) :
    Supp D X R e.1 (e.2 + 2) ∧ eps * crX X R ((D.tile e.1).pts (e.2 + 2)) < 0 := by
  obtain ⟨h1, h2, h3⟩ := Dissection.mem_lineChain.mp he
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [fin3_a]; exact hsub (left_mem_segment _ _ _)
  · rw [fin3_b]; exact hsub (right_mem_segment _ _ _)
  · have hle := h3 (e.2 + 2)
    have hne := third_off (D.tile e.1) g g0 hg e.2 h1 h2
    rw [crX_eq]
    have := hgf ((D.tile e.1).pts (e.2 + 2))
    rcases lt_or_eq_of_le hle with h | h
    · linarith
    · exact absurd h hne

/-- `Supp` and the strict sign  =>  chain edge `(i, m+1)` inside the wall. -/
theorem supp_chain (D : Dissection N) {X R : Plane} (g : Plane →ₗ[ℝ] ℝ) (g0 eps : ℝ)
    (hgf : ∀ y, g y = g0 + eps * cross (R - X) (y - X)) (hg0 : g X = g0) {i : Fin N} {m : Fin 3}
    (hS : Supp D X R i m) (hsgn : eps * crX X R ((D.tile i).pts m) < 0)
    (hline : ∀ y ∈ segment ℝ X R, g y = g0) :
    (i, m + 1) ∈ D.lineChain g g0 ∧ (D.tile (i, m + 1).1).edge (i, m + 1).2 ⊆ segment ℝ X R := by
  obtain ⟨hA, hB⟩ := hS
  refine ⟨Dissection.mem_lineChain.mpr ⟨hline _ hA, ?_, ?_⟩, ?_⟩
  · show g ((D.tile i).pts (m + 1 + 1)) = g0
    rw [fin3_c]; exact hline _ hB
  · intro j
    have h : ∀ j m : Fin 3, j = m ∨ j = m + 1 ∨ j = m + 2 := by decide
    rcases h j m with rfl | rfl | rfl
    · rw [hgf, crX_eq] at *; linarith
    · exact (hline _ hA).le
    · exact (hline _ hB).le
  · show segment ℝ ((D.tile i).pts (m + 1)) ((D.tile i).pts (m + 1 + 1)) ⊆ _
    rw [fin3_c]
    exact (convex_segment X R).segment_subset hA hB

theorem celen (D : CongruentDissection N) (c : ℝ) (i : Fin N) (m : Fin 3) :
    CEdge D.toDissection c i m ↔ Erdos634.Draft.BeesonFan9.elen D (i, m + 1) = c := by
  unfold CEdge Erdos634.Draft.BeesonFan9.elen
  rw [fin3_c]

end Erdos634.Draft.BeesonL82

#print axioms Erdos634.Draft.BeesonL82.chain_supp
#print axioms Erdos634.Draft.BeesonL82.supp_chain
#print axioms Erdos634.Draft.BeesonL82.celen
