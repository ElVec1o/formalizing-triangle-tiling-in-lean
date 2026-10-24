import Erdos634.Draft.BeesonSegWalkC
import Erdos634.Draft.BeesonFan5Wit

/-!
# Interior segment walk: witness (all hypotheses of `interior_segment_walk` are satisfiable, and the family is nonempty)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 8), Beeson-Rosu, Zhang, Laczkovich, Paliy.
On the altitude 2-split of the equilateral triangle (`BeesonFan5.interior_wall_witness`) the hypotheses hold, so the conclusion
of `interior_segment_walk` is obtained for a real `CongruentDissection 2`, with a nonempty family of edges.
-/

open Erdos634.Geometry Set

namespace Erdos634.BeesonSegWalk

theorem interior_segment_walk_witness :
    ∃ (D : CongruentDissection 2) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (X Y : Plane), f ≠ 0 ∧ X ≠ Y ∧
      ∃ part : Finset (Fin 2 × Fin 3), part.Nonempty ∧ part ⊆ D.lineChain f c ∧
        ∑ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = dist X Y ∧
        ∀ e ∈ part, ∀ Z, (Z = (D.tile e.1).pts e.2 ∨ Z = (D.tile e.1).pts (e.2 + 1)) → Z ≠ X → Z ≠ Y →
          ∃ e' ∈ part, e' ≠ e ∧ (Z = (D.tile e'.1).pts e'.2 ∨ Z = (D.tile e'.1).pts (e'.2 + 1)) := by
  obtain ⟨D, f, c, X, Y, hf, hXY, hS, hint, hwall, hNS, -, -⟩ := Erdos634.BeesonFan5.interior_wall_witness
  obtain ⟨part, hpl, -, -, hsum, hadj⟩ :=
    interior_segment_walk D.toDissection f c hf hXY hS hint hwall hNS
  refine ⟨D, f, c, X, Y, hf, hXY, part, ?_, hpl, hsum, hadj⟩
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  simp at hsum
  exact hXY hsum

end Erdos634.BeesonSegWalk

#print axioms Erdos634.BeesonSegWalk.interior_segment_walk_witness
