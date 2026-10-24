import Erdos634.Draft.BeesonSegWalkB

/-!
# Interior segment walk, chunk C: the tiles along an interior wall of a `Dissection` form a chain

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 8: tiles on each side of an interior segment `PR`, west/east
adjacency), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`interior_segment_walk`: for a segment `[X, Y]` in the line `f = c`, with open interior inside the target and meeting no tile
interior (a wall), and `hNS` (no chain edge on the line straddles `X` or `Y`; derived from the printed vertex hypothesis by
`BeesonFan5.hNS_of_vertex`), the tile edges on the line with the tile on the `f ≤ c` side that lie inside `[X, Y]`
(a) exactly partition it (lengths sum to `dist X Y`, pairwise meet in at most a point) and
(b) form a chain: every edge endpoint other than `X`, `Y` is an endpoint of a different edge of the family.
Proof: `interior_wall_part` + `seg_chain_adj`.  Applied with `(-f, -c)` it gives the other side.
-/

open Erdos634.Geometry MeasureTheory Set Erdos634.BeesonFan5

namespace Erdos634.BeesonSegWalk

variable {N : ℕ}

theorem interior_segment_walk (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0) {X Y : Plane}
    (hXY : X ≠ Y) (hS : segment ℝ X Y ⊆ {y | f y = c})
    (hint : openSegment ℝ X Y ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ X Y, ∀ i, y ∉ interior (D.tile i).carrier)
    (hNS : ∀ e ∈ D.lineChain f c, ((D.tile e.1).edge e.2 ∩ segment ℝ X Y).Subsingleton ∨
      (D.tile e.1).edge e.2 ⊆ segment ℝ X Y) :
    ∃ part : Finset (Fin N × Fin 3), part ⊆ D.lineChain f c ∧
      (∀ e ∈ part, (D.tile e.1).edge e.2 ⊆ segment ℝ X Y) ∧
      (∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ →
        ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton) ∧
      ∑ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = dist X Y ∧
      ∀ e ∈ part, ∀ Z, (Z = (D.tile e.1).pts e.2 ∨ Z = (D.tile e.1).pts (e.2 + 1)) → Z ≠ X → Z ≠ Y →
        ∃ e' ∈ part, e' ≠ e ∧ (Z = (D.tile e'.1).pts e'.2 ∨ Z = (D.tile e'.1).pts (e'.2 + 1)) := by
  classical
  obtain ⟨part, hpl, hin, hdis, hsum⟩ := interior_wall_part D f c hf hXY hS hint hwall hNS
  refine ⟨part, hpl, hin, hdis, hsum, ?_⟩
  refine seg_chain_adj hXY part (fun e => (D.tile e.1).pts e.2) (fun e => (D.tile e.1).pts (e.2 + 1))
    (fun e he => hin e he (left_mem_segment _ _ _)) (fun e he => hin e he (right_mem_segment _ _ _))
    ?_ ?_ hsum
  · intro e _ h
    have h1 : e.2 = e.2 + 1 := (D.tile e.1).indep.injective h
    have h2 : ∀ m : Fin 3, m ≠ m + 1 := by decide
    exact h2 _ h1
  · intro e₁ h₁ e₂ h₂ hne
    exact hdis e₁ h₁ e₂ h₂ hne

end Erdos634.BeesonSegWalk

#print axioms Erdos634.BeesonSegWalk.interior_segment_walk
