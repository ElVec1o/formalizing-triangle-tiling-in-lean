import Mathlib
import Erdos634.Draft.BeesonOther633I
import Erdos634.Draft.LaczFormalL2b

/-!
# B633NL11: printed Theorem 5, hypothesis on the TARGET (audit gap G5)

NOTE, UNAUDITED.  Credit: Beeson, Laczkovich, Zhang (Thm 5); Laczkovich (Lemma 1b / DM 140 Lemma 4); Beeson-Rosu, Bonfioli, Paliy, Herdt.
`thm5_bridge` assumes the TILE (model) angles are rational multiples of `pi`; the printed theorem assumes the target `T` is commensurable
(`CommAngles D.target`).  Equivalent because a non-equilateral target commensurable forces a commensurable tile (`lemma1b`), as already used in `B633NL3`.
-/

open Real Erdos634.Geometry Erdos634.Draft.LaczFormal Erdos634.Draft.BeesonOther633I Erdos634.Draft.TheoremPConditional

namespace Erdos634.Draft.B633NL11

theorem thm5_printed {N : ℕ} (D : CongruentDissection N)
    (hniso : ∀ i j, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j)
    (hcomm : CommAngles D.target) :
    [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := by
  have hne : ¬ Equilateral D := fun hE => hniso 0 1 (by decide) ((hE 0).trans (hE 1).symm)
  exact thm5_bridge D hniso ((commAngles_iff _).1 (lemma1b D hne hcomm))

end Erdos634.Draft.B633NL11

#print axioms Erdos634.Draft.B633NL11.thm5_printed
