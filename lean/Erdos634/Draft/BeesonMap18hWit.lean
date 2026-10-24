import Mathlib
import Erdos634.Draft.BeesonMap18h
import Erdos634.Draft.LaczFormal9z

/-!
# Witness for the hypotheses of `BeesonMap18h.lemma19_dirs` (Beeson Lemma 19)

NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.2229 v4, Lemma 19), Beeson-Rosu, Laczkovich (the equilateral model `qM` of
`Laczkovich9z`), Zhang, Paliy.  A one-tile `CongruentDissection` by an equilateral triangle: `alpha = pi/3`, `beta = 0`,
`3 alpha + 2 beta = pi`, `delta = pi/3`; every model angle is `pi/3 = alpha`.
-/

namespace Erdos634.Draft.BeesonMap18h
open Erdos634.Geometry

noncomputable def witDiss : CongruentDissection 1 where
  target := Erdos634.Laczkovich9z.qM
  tile := fun _ => Erdos634.Laczkovich9z.qM
  covers := Set.iUnion_const _
  interiors_disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
  model := Erdos634.Laczkovich9z.qM
  tiles_congruent := fun _ => Tri.Congruent.refl _

theorem lemma19_witness :
    ∀ i j : Fin 1, ∀ k l : Fin 3, ∃ n ε : ℤ,
      ((witDiss.tile i).leftUnit k).angle - ((witDiss.tile j).leftUnit l).angle
        = n • ((Real.pi / 3 : ℝ) : Real.Angle) + ε • ((Real.pi : ℝ) : Real.Angle) :=
  fun i j k l => lemma19_dirs witDiss (α := Real.pi / 3) (β := 0) (δ := Real.pi / 3)
    (by ring) (by ring)
    (fun m => Or.inl (Erdos634.Laczkovich9z.model_angle m)) i j k l

#print axioms lemma19_dirs
#print axioms lemma19_witness
end Erdos634.Draft.BeesonMap18h
