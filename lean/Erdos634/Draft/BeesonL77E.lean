import Erdos634.Draft.BeesonL77D

/-!
# Beeson 1206.1974 v7, Lemma 7.2 (i): the `hNS` hypothesis of `interior_segment_walk`, or a straddling edge (`hNS_or_straddle`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 (i) and Def. 6.1 (iv)), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

For a wall `[X, Y]` on the line `{crossL (Y - X) = cross (Y - X) X}` and a finite set `S` of tile edges with both endpoints on that line (e.g. a `lineChain` for `f` or `-f`):
either the `hNS` hypothesis (`(edge cap [X,Y]).Subsingleton or edge subset [X,Y]`) holds for every edge of `S`, or some edge of `S` has `X` or `Y` in the OPEN interior of its endpoints
(the strengthened (iv), `PivStrong`, at that endpoint).
-/

open Erdos634.Geometry

namespace Erdos634.Draft.BeesonL77

variable {N : ℕ}

theorem hNS_or_straddle (D : Dissection N) {X Y : Plane} (hXY : X ≠ Y) (S : Finset (Fin N × Fin 3))
    (hS : ∀ e ∈ S, cross (Y - X) ((D.tile e.1).pts e.2 - X) = 0 ∧ cross (Y - X) ((D.tile e.1).pts (e.2 + 1) - X) = 0) :
    (∀ e ∈ S, ((D.tile e.1).edge e.2 ∩ segment ℝ X Y).Subsingleton ∨ (D.tile e.1).edge e.2 ⊆ segment ℝ X Y) ∨
      ∃ e ∈ S, X ∈ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) ∨
        Y ∈ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) := by
  by_cases hex : ∃ e ∈ S, X ∈ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) ∨
      Y ∈ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))
  · exact Or.inr hex
  · left
    intro e he
    have hne : (D.tile e.1).pts e.2 ≠ (D.tile e.1).pts (e.2 + 1) := fun h =>
      (by decide : ∀ m : Fin 3, m ≠ m + 1) e.2 ((D.tile e.1).indep.injective h)
    rcases straddle_dichotomy hXY (hS e he).1 (hS e he).2 hne with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd ⟨e, he, Or.inl h⟩ hex
    · exact absurd ⟨e, he, Or.inr h⟩ hex

end Erdos634.Draft.BeesonL77

#print axioms Erdos634.Draft.BeesonL77.hNS_or_straddle
