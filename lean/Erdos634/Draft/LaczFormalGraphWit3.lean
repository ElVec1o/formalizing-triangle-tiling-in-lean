-- Draft/LaczFormalGraphWit3.lean -- the `NotComb (sqrt 3) 1 2` instance (30-60-90 tile, a = long leg) announced in the header of LaczFormalGraphWit2 (audit item H9).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Sect. 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalGraphWit2

namespace Erdos634.Draft.LaczFormal.Graph

theorem notComb_sqrt3 : NotComb (Real.sqrt 3) 1 2 := by
  have := notComb_sqrt 3 2 (by exact_mod_cast (Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 3)))
  simpa using this

#print axioms notComb_sqrt3

end Erdos634.Draft.LaczFormal.Graph
