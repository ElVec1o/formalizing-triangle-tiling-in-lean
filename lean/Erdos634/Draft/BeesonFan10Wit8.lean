import Erdos634.Draft.BeesonFan9Wit31
import Erdos634.Draft.BeesonL8Cor

/-!
# FAN10 audit witness: the hypotheses of `lemma8_two_c_edges` (Beeson 1206.2229 v4, Lemma 8) hold on a real dissection

NOTE, UNAUDITED.  Credit: Michael Beeson (Lemma 8), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.
The kernel-checked 143-tiling of `(39,49,55)` by `(3,5,7)` (see `BeesonFan9Wit31`) satisfies all hypotheses of `BeesonL8Cor.lemma8_two_c_edges`
including printed (iii) (every target angle `< gamma`), (v) `NotSingleEdge`, and `a < b`, for every side `k`; so Lemma 8 is NOT vacuous.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.SideWall

namespace Erdos634.Draft.BeesonFan10

theorem lemma8_applies_on_143 :
    ∃ D : CongruentDissection 143, ∀ k : Fin 3, ∃ (i i' : Fin 143) (a a' : Fin 3), (i, a) ≠ (i', a') ∧
      wallFun D.target k ((D.tile i).pts a) = 0 ∧ wallFun D.target k ((D.tile i).pts (a + 1)) = 0 ∧
      dist ((D.tile i).pts a) ((D.tile i).pts (a + 1)) = dist (D.model.pts 0) (D.model.pts 1) ∧
      wallFun D.target k ((D.tile i').pts a') = 0 ∧ wallFun D.target k ((D.tile i').pts (a' + 1)) = 0 ∧
      dist ((D.tile i').pts a') ((D.tile i').pts (a' + 1)) = dist (D.model.pts 0) (D.model.pts 1) := by
  obtain ⟨D, hγ, hirr, hk, hab, -, hiii⟩ := Erdos634.Draft.BeesonFan9.lemma31_hyps_witness
  refine ⟨D, fun k => ?_⟩
  obtain ⟨-, -, h5, h4⟩ := hk k
  exact Erdos634.BeesonL8Cor.lemma8_two_c_edges (by norm_num) D k hγ hirr hiii h5 h4 hab

#print axioms lemma8_applies_on_143

end Erdos634.Draft.BeesonFan10
