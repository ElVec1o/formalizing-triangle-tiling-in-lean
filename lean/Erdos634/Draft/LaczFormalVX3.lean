-- Draft/LaczFormalVX3.lean -- CT13: the LITERAL instantiation `iicNoKites_proved 204 8 genTiling idx ...` on the 204-tile octagon (Laczkovich, DCG 48 (2012), Lemma 6.2),
--   with every hypothesis of the printed block discharged by the GenWit lemmas (CaseC, angle 2 < pi/2, /= pi/3, Comm, not Comm, AngGen, corner counts); conclusion `kiteB genTiling.C idx = empty`.
--   Compare `genDiss_kiteB` (GenWitK), proved directly: this one goes through the general theorem.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Sect. 6.3), Beeson-Zhang.
import Erdos634.Draft.LaczFormalIIcWN127
import Erdos634.Draft.LaczFormalIIcGenWitK

namespace Erdos634.Draft.LaczFormal.GenWit
open Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.Graph Erdos634.RegionDissection

open scoped Classical in
theorem ct13_literal : kiteB genTiling.C idx = ∅ :=
  iicNoKites_proved 204 8 genTiling idx genDiss_caseC genDiss_angle2_lt genDiss_angle2_ne genDiss_comm genDiss_notComm
    genDiss_angGen genDiss_hcor

end Erdos634.Draft.LaczFormal.GenWit
#print axioms Erdos634.Draft.LaczFormal.GenWit.ct13_literal
