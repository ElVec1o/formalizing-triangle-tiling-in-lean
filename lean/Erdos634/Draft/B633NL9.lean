import Mathlib
import Erdos634.Draft.B633NL1

/-!
# B633NL9: Propositions 14, 15, 16, 17 of Beeson-Laczkovich-Zhang as four standalone printed-name theorems (audit gap G3)

NOTE, UNAUDITED.  Credit: Beeson, Laczkovich, Zhang (Props 14-17); Laczkovich (DM 140 Thm 4.1); Beeson-Rosu, Bonfioli, Paliy, Herdt.
Each is the corresponding conjunct of the Prop 13 table `B633NL1.Prop13Concl` (proved by `B633NL1.prop13`), same hypotheses
(non-isosceles target, non-reptile, `(A,B,C)` a labelling of the target angles):
* `prop14`: `C = pi/3` gives (row 1) or (row 2);  * `prop15`: `B = 2A` gives (row 3) or (row 4);
* `prop16`: `C = A/2 + B` gives row 5;  * `prop17`: `C = 2A + B/2` gives row 6.
(Placed in a new file rather than appended to B633NL1 so that no dependent is rebuilt; statements unchanged.)
-/

open Real Erdos634.Geometry Erdos634.Draft.B633NL1
open Erdos634.Draft.BeesonOther633A Erdos634.Draft.BeesonOther633B Erdos634.Draft.BeesonOther633C Erdos634.Draft.BeesonOther633F
  Erdos634.Draft.BeesonOther633I Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal

namespace Erdos634.Draft.B633NL9

variable {N : ℕ}

/-- printed Prop 14 -/
theorem prop14 (D : CongruentDissection N)
    (hniso : ∀ i j, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j) (hnr : ¬ SimilarTM D)
    (A B C : ℝ) (hP : [A, B, C].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2]) (hC : C = π / 3) :
    ((∃ q : ℚ, (q : ℝ) = √3 * tan (A / 4)) ∧ ∃ α β : ℝ, TileAngles D α β (2 * π / 3) ∧
      [A, B, C].Perm [2 * α, 2 * β, α + β]) ∨
    ((∃ q : ℚ, (q : ℝ) = √3 * tan (A / 2)) ∧ ∃ α β : ℝ, TileAngles D α β (2 * π / 3) ∧
      [A, B, C].Perm [α, α + 2 * β, α + β]) :=
  (prop13 D hniso hnr A B C hP).1 hC

/-- printed Prop 15 -/
theorem prop15 (D : CongruentDissection N)
    (hniso : ∀ i j, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j) (hnr : ¬ SimilarTM D)
    (A B C : ℝ) (hP : [A, B, C].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2]) (hB : B = 2 * A) :
    ((∃ q : ℚ, (q : ℝ) = √3 * tan (A / 2)) ∧ ∃ α β : ℝ, TileAngles D α β (2 * π / 3) ∧
      [A, B, C].Perm [α, 2 * α, 3 * β]) ∨
    ((∃ q : ℚ, sin (A / 2) = q) ∧ ∃ α β : ℝ, 3 * α + 2 * β = π ∧ TileAngles D α β (2 * α + β) ∧
      [A, B, C].Perm [α, 2 * α, 2 * β]) :=
  (prop13 D hniso hnr A B C hP).2.1 hB

/-- printed Prop 16 -/
theorem prop16 (D : CongruentDissection N)
    (hniso : ∀ i j, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j) (hnr : ¬ SimilarTM D)
    (A B C : ℝ) (hP : [A, B, C].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2]) (hC : C = A / 2 + B) :
    (∃ q : ℚ, sin (A / 4) = q) ∧ ∃ α β : ℝ, 3 * α + 2 * β = π ∧ TileAngles D α β (2 * α + β) ∧
      [A, B, C].Perm [2 * α, β, α + β] :=
  (prop13 D hniso hnr A B C hP).2.2.1 hC

/-- printed Prop 17 -/
theorem prop17 (D : CongruentDissection N)
    (hniso : ∀ i j, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j) (hnr : ¬ SimilarTM D)
    (A B C : ℝ) (hP : [A, B, C].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2]) (hC : C = 2 * A + B / 2) :
    (∃ q : ℚ, (q : ℝ) = √3 * tan (A / 2)) ∧ ∃ α β : ℝ, TileAngles D α β (2 * π / 3) ∧
      [A, B, C].Perm [α, 2 * β, 2 * α + β] :=
  (prop13 D hniso hnr A B C hP).2.2.2 hC

end Erdos634.Draft.B633NL9

#print axioms Erdos634.Draft.B633NL9.prop14
#print axioms Erdos634.Draft.B633NL9.prop15
#print axioms Erdos634.Draft.B633NL9.prop16
#print axioms Erdos634.Draft.B633NL9.prop17
