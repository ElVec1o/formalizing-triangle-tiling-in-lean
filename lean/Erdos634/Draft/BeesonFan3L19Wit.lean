import Erdos634.Draft.BeesonFan3L19
import Erdos634.Draft.BeesonMap18hWit

/-!
# VertexFan 3, part 7: witness for `lemma19_target`

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 19), Laczkovich, Beeson-Zhang.
The hypotheses of `lemma19_target` hold for the one-tile dissection by an equilateral triangle (`alpha = pi/3`, `beta = 0`, `delta = pi/3`),
the witness already used for `lemma19_dirs_sim` (`BeesonMap18j.witDiss`).  Degenerate (`beta = 0`) but satisfiable; a genuine
`3 alpha + 2 beta = pi` tiling with `alpha, beta > 0` is not in the corpus.
-/

namespace Erdos634.BeesonFan3

open Erdos634.Draft.BeesonMap18h

theorem lemma19_target_witness :
    ∀ (k : Fin 3) (j : Fin 1) (l : Fin 3), ∃ n ε : ℤ,
      (witDiss.target.leftUnit k).angle - ((witDiss.tile j).leftUnit l).angle
        = n • ((Real.pi / 3 : ℝ) : Real.Angle) + ε • ((Real.pi : ℝ) : Real.Angle) :=
  fun k j l => lemma19_target witDiss (α := Real.pi / 3) (β := 0) (δ := Real.pi / 3) (by ring) (by ring)
    (fun m => Or.inl (by
      show (Erdos634.Laczkovich9z.qM).angleAt m = _
      exact Erdos634.Laczkovich9z.model_angle m)) k j l

end Erdos634.BeesonFan3

#print axioms Erdos634.BeesonFan3.lemma19_target_witness
