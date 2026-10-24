import Erdos634.Draft.LaczPathParityC2
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Path parity, missing lemma 5: all closed dual walks even implies the dual graph is bipartite (NOTE, UNAUDITED)

Credit: Michael Beeson (Lemma 12), Laczkovich (DCG 48 (2012)), Beeson-Zhang.  Formalization debt, not progress on /goal.
Pure graph theory: Mathlib `SimpleGraph.two_colorable_iff_forall_loop_even` applied to the dual graph `dualGraph D`; the translation
from `Walk u u` to a cyclic list is `List.ofFn getVert`.  No connectedness of the dual graph is needed (components coloured separately).
-/

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry Erdos634.Draft.LaczPathParityB

theorem dualAdj_symm {N : ℕ} (D : Dissection N) {i j : Fin N} (h : DualAdj D i j) : DualAdj D j i := by
  obtain ⟨hne, P, Q, hPQ, hs⟩ := h
  exact ⟨hne.symm, Q, P, hPQ.symm, by rw [segment_symm, Set.inter_comm]; exact hs⟩

/-- the dual graph of a dissection. -/
def dualGraph {N : ℕ} (D : Dissection N) : SimpleGraph (Fin N) where
  Adj := DualAdj D
  symm := fun _ _ h => dualAdj_symm D h
  loopless := ⟨fun i h => h.1 rfl⟩

theorem walk_to_closedDualWalk {N : ℕ} (D : Dissection N) {u : Fin N} (p : (dualGraph D).Walk u u) (hp : 0 < p.length) :
    ∃ w, ClosedDualWalk D w ∧ w.length = p.length := by
  refine ⟨List.ofFn (fun j : Fin p.length => p.getVert j), ⟨?_, ?_⟩, by simp⟩
  · intro h; have := congrArg List.length h; rw [List.length_ofFn, List.length_nil] at this; omega
  · intro j hj
    have hjn : j < p.length := by simpa using hj
    simp only [List.get_eq_getElem, List.getElem_ofFn, List.length_ofFn]
    have hadj := p.adj_getVert_succ hjn
    by_cases hl : j + 1 < p.length
    · rw [Nat.mod_eq_of_lt hl]; exact hadj
    · have : j + 1 = p.length := by omega
      rw [this, Nat.mod_self]
      have e1 : p.getVert (j + 1) = p.getVert 0 := by
        rw [this, SimpleGraph.Walk.getVert_length, SimpleGraph.Walk.getVert_zero]
      rw [e1] at hadj
      exact hadj

/-- **Missing lemma 5.**  If every closed dual walk has even length, the dual graph is two-colourable. -/
theorem dualBipartite_of_closed_even {N : ℕ} (D : Dissection N) (h : ∀ w, ClosedDualWalk D w → Even w.length) :
    DualBipartite D := by
  have h2 : (dualGraph D).Colorable 2 := by
    rw [SimpleGraph.two_colorable_iff_forall_loop_even]
    intro u p
    rcases Nat.eq_zero_or_pos p.length with h0 | hpos
    · rw [h0]; exact ⟨0, rfl⟩
    · obtain ⟨w, hw, hl⟩ := walk_to_closedDualWalk D p hpos
      rw [← hl]; exact h w hw
  obtain ⟨c⟩ := h2
  exact ⟨fun i => (c i : ZMod 2), fun i j hij => fun heq => c.valid hij (by simpa using heq)⟩

/-- the printed route, now a theorem: even interior fans + `VertexCyclesGenerate` (missing lemma P1) give the two-colouring. -/
theorem pathParityRoute {N : ℕ} (D : Dissection N) (hF : InteriorFansEven D) (hP : VertexCyclesGenerate D) :
    DualBipartite D :=
  dualBipartite_of_closed_even D (fun w hw => hP hF w hw)

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.pathParityRoute
