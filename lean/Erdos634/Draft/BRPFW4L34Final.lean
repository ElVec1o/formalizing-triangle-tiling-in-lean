import Mathlib
import Erdos634.Draft.BRPFW4Case3P
import Erdos634.Draft.BRPFW4L34c7

/-!
Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemma 34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4: PRINTED Lemma 34  (NOTE/UNAUDITED)
`printedL34 : PrintedL34` (BRPFW4Def: the printed statement with the end hypothesis at both ends of the side), from `BRPFW4Case1P.l34Case1`, `BRPFW4Case3P.l34Case3` and `BRPFW4L34c7.printedL34_of_cases`.
-/

namespace Erdos634.Draft.BRPFW4

theorem printedL34 : PrintedL34 := printedL34_of_cases l34Case1 l34Case3

end Erdos634.Draft.BRPFW4
