import Erdos634.Draft.LaczPathParityC5

/-!
# Path parity, Lemma 4 phase 3, chunk C6: crossing-parity potential gives the two-colouring (NOTE, UNAUDITED)

Credit: Michael Beeson (Lemma 12), Laczkovich (DCG 48 (2012)), Beeson-Zhang.  Formalization debt, not progress on /goal.
No geometry.  `CrossingParity D G cr`: a Z/2 function `cr` on pairs of points of the generic sets `G i` (inside tile `i`) satisfying
(K) cocycle, (S) vanishing inside one tile, (A) value 1 across each dual edge.  Then the dual graph is bipartite.  The residual
geometric content (construct `cr`, prove (K)) is the straight-path triangle lemma, NOT proved here.
-/

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry Erdos634.Draft.LaczPathParityB

structure CrossingParity {N : ℕ} (D : Dissection N) (G : Fin N → Set Plane) (cr : Plane → Plane → ZMod 2) : Prop where
  nonempty : ∀ i, (G i).Nonempty
  cocycle : ∀ i j k, ∀ x ∈ G i, ∀ y ∈ G j, ∀ z ∈ G k, cr x y + cr y z = cr x z
  same : ∀ i, ∀ x ∈ G i, ∀ y ∈ G i, cr x y = 0
  across : ∀ i j, DualAdj D i j → ∃ x ∈ G i, ∃ y ∈ G j, cr x y = 1

theorem dualBipartite_of_crossingParity {N : ℕ} (D : Dissection N) (G : Fin N → Set Plane) (cr : Plane → Plane → ZMod 2)
    (h : CrossingParity D G cr) : DualBipartite D := by
  classical
  choose r hr using h.nonempty
  by_cases hN : N = 0
  · subst hN; exact ⟨fun _ => 0, fun i => i.elim0⟩
  have i0 : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
  refine ⟨fun i => cr (r i0) (r i), fun i j hij => ?_⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := h.across i j hij
  have e1 : cr (r i) x = 0 := h.same i _ (hr i) _ hx
  have e2 : cr y (r j) = 0 := h.same j _ hy _ (hr j)
  have c1 : cr (r i) x + cr x y = cr (r i) y := h.cocycle i i j _ (hr i) _ hx _ hy
  have c2 : cr (r i) y + cr y (r j) = cr (r i) (r j) := h.cocycle i j j _ (hr i) _ hy _ (hr j)
  have c3 : cr (r i0) (r i) + cr (r i) (r j) = cr (r i0) (r j) := h.cocycle i0 i j _ (hr i0) _ (hr i) _ (hr j)
  have hij1 : cr (r i) (r j) = 1 := by rw [← c2, ← c1, e1, hxy, e2]; norm_num
  intro heq
  rw [hij1] at c3
  have heq' : cr (r i0) (r i) = cr (r i0) (r j) := heq
  have : cr (r i0) (r i) + 1 = cr (r i0) (r i) := by rw [heq'] at c3 ⊢; exact c3
  have h2 : (1 : ZMod 2) = 0 := by
    have := congrArg (fun t => t - cr (r i0) (r i)) this
    simpa using this
  exact absurd h2 (by decide)

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.dualBipartite_of_crossingParity
