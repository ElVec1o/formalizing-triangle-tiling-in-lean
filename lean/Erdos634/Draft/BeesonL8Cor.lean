import Erdos634.Draft.BeesonL8E
import Erdos634.Draft.BeesonFan8Full

/-!
# Beeson (1206.2229 v4) Lemma 8 as a corollary of the Beeson-Rosu Lemma 31 formalization

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 8), Beeson-Rosu Lemma 31, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Beeson-Rosu Lemma 31 is Lemma 8 with the extra printed hypothesis (v) (side `AC` is not a single tile edge), formalized by an earlier work stream as
`BeesonFan8Full.lemma31_two_c_edges`.  Here the printed Lemma 8 hypothesis (iii) ("every angle of ABC is less than gamma") is turned into the
`hnoA`, `hnoC` of that theorem (a tile's angle at a point is at most the target's, `BeesonL8E.tile_angle_le_target`), and `b < c` is DERIVED from
`gamma > pi/2` (`BeesonFan5.model_b_lt_c`).  Still hypotheses: printed (v) (`NotSingleEdge`, not in Lemma 8 as printed) and `a < b` (the printed
"without loss of generality alpha < beta, then a < b by the law of sines" step; not derived here).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.SideWall

namespace Erdos634.BeesonL8Cor

variable {N : ℕ}

theorem lemma8_two_c_edges (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3) (hγ : Real.pi / 2 < mA D 2)
    (hirr : ¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1)
    (hiii : ∀ j : Fin 3, D.target.localAngle (D.target.pts j) < mA D 2)
    (hv5 : Erdos634.Draft.BeesonFan.NotSingleEdge D.toDissection k) (hiv4 : Erdos634.Draft.BeesonFan.Hyp4 D k)
    (hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2)) :
    ∃ (i i' : Fin N) (a a' : Fin 3), (i, a) ≠ (i', a') ∧
      wallFun D.target k ((D.tile i).pts a) = 0 ∧ wallFun D.target k ((D.tile i).pts (a + 1)) = 0 ∧
      dist ((D.tile i).pts a) ((D.tile i).pts (a + 1)) = dist (D.model.pts 0) (D.model.pts 1) ∧
      wallFun D.target k ((D.tile i').pts a') = 0 ∧ wallFun D.target k ((D.tile i').pts (a' + 1)) = 0 ∧
      dist ((D.tile i').pts a') ((D.tile i').pts (a' + 1)) = dist (D.model.pts 0) (D.model.pts 1) := by
  refine Erdos634.Draft.BeesonFan.lemma31_two_c_edges hN D k hγ hirr ?_ ?_ hv5 hiv4 hab
    (Erdos634.BeesonFan5.model_b_lt_c D hγ)
  · intro i h
    have := Erdos634.BeesonL8E.tile_angle_le_target D.toDissection i (D.target.pts k)
    have h2 := hiii k
    rw [h] at this; linarith
  · intro i h
    have := Erdos634.BeesonL8E.tile_angle_le_target D.toDissection i (D.target.pts (k + 1))
    have h2 := hiii (k + 1)
    rw [h] at this; linarith

#print axioms Erdos634.BeesonL8Cor.lemma8_two_c_edges

end Erdos634.BeesonL8Cor
