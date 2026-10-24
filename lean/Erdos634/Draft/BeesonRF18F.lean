import Erdos634.Draft.BeesonRF18A
import Erdos634.Draft.BeesonL88C

/-!
# Beeson 1206.1974 v7, Corollary 7.3: witness for `BeesonRF18.cor73_real`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Cor 7.3), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.
The real 10-tile dissection of `ISO sqrt5 (2 sqrt5)` by the (1, 2, sqrt5) right tile (witness of another work stream, `BeesonL88.witness_instance`, which also gives `NoRelation`)
satisfies every hypothesis of `cor73_real`; the conclusion is the printed dichotomy of Corollary 7.3 on that tiling.
-/

open Erdos634.Geometry Erdos634.EdgeWordConversion Erdos634.Draft.BeesonL77 Erdos634.BeesonMap22a Erdos634.BeesonFan4 Erdos634.Draft.BeesonFan9
  Erdos634.SideWall Erdos634.Draft.TheoremPConditional Erdos634.Draft.BeesonL88

namespace Erdos634.Draft.BeesonRF18

theorem cor73_real_witness : ∃ (D : CongruentDissection N10),
    dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2) ∧
    D.target.angleAt 0 = D.model.angleAt 0 ∧ D.model.angleAt 1 = Real.pi / 2 ∧ IrrPi (D.model.angleAt 2) ∧ NoRelation D ∧
    (((∀ e, OnSide D 2 e → elen D e = sideLen D 2) ∧ (∀ e, OnSide D 0 e → elen D e ≠ sideLen D 2) ∧
      (∀ e, OnSide D 1 e → elen D e ≠ sideLen D 2)) ∨
    ((∀ e, OnSide D 0 e → elen D e = sideLen D 2) ∧ (∀ e, OnSide D 1 e → elen D e = sideLen D 2) ∧
      (∀ e, OnSide D 2 e → elen D e ≠ sideLen D 2))) := by
  obtain ⟨D, lam, -, -, -, -, -, hiso, hang, hright, hirr, -, -, -, -, hno, -⟩ := witness_instance
  exact ⟨D, hiso, hang, hright, hirr, hno, cor73_real D hiso hang hright hirr hno⟩

end Erdos634.Draft.BeesonRF18

#print axioms Erdos634.Draft.BeesonRF18.cor73_real_witness
