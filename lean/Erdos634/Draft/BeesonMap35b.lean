import Erdos634.Draft.BeesonMap35a
import Erdos634.Draft.TheoremP6

/-!
# R-C8: the hypothesis set of Corollary 8 is empty (consequence of `theoremP_6`)

NOTE, UNAUDITED.  Credit: Beeson-Rosu (Cor. 8), Bonfioli (theoremP_6, internal audit only), Paliy.  Formalization debt.
`theoremP_6` (any `CongruentDissection N`, `N` prime, `N = 3 mod 4`, `N > 3`: False) makes the hypotheses of printed Corollary 8
unsatisfiable, so `cor8` (35a, proved line by line WITHOUT theoremP_6) is true here also for the trivial reason.  Recorded so that `cor8`
is not mistaken for a theorem with a witness: it has none (and, by `theoremP_6`, can have none).
-/

namespace Erdos634.BeesonMap35

open Erdos634.Geometry

theorem cor8_hyps_empty {N : ℕ} (D : CongruentDissection N) (hN : N.Prime) (h3 : 3 < N) (h4 : N % 4 = 3) : False :=
  Erdos634.Draft.TheoremP6.theoremP_6 N D hN h4 h3

end Erdos634.BeesonMap35

#print axioms Erdos634.BeesonMap35.cor8_hyps_empty
