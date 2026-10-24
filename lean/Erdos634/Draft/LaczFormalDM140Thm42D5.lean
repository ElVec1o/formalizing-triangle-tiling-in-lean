import Erdos634.Draft.LaczFormalDM140Thm42D4

/-!
# Laczkovich DM 140 Thm 4.2, chunk D5: witness for the hypothesis of `thm42`.
The model triangle `(3,5,7)` of the certified 143-tiling has an angle (with cosine `13/14`) that is not a rational multiple of `pi`, so the hypothesis of
`thm42` is satisfiable, and the conclusion applies to it.  NOTE, UNAUDITED.  Credit: Laczkovich (DM 140 Thm 4.2), Beeson-Zhang.  Register V22.
-/

namespace Erdos634.Draft.LaczFormal.T42A
open Erdos634.Geometry

theorem thm42_witness : ∃ T : Tri, (¬ ∀ k, ∃ q : ℚ, T.angleAt k = q * Real.pi) ∧
    (Erdos634.Draft.LaczFormal.T51i14.sSet T).Finite ∧ Erdos634.Draft.LaczFormal.T51i14.sT T ≤ 6 := by
  obtain ⟨D, T, -, hnot, -⟩ := Erdos634.Draft.LaczFormal4.thm41_witness
  exact ⟨D.model, hnot, thm42 D.model hnot⟩

end Erdos634.Draft.LaczFormal.T42A

#print axioms Erdos634.Draft.LaczFormal.T42A.thm42_witness
