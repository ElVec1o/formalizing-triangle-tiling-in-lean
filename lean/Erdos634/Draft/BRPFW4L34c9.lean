import Mathlib
import Erdos634.Draft.BRPFW4L34c8
import Erdos634.Draft.BRPFW4S7Wit
import Erdos634.Draft.BRPFW4Case1P

/-!
Credit: Michael Beeson and Rosu (Lemma 34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, Lemma 34 helper pieces c9: the standing hypotheses on a real dissection, and `PrintedL34` from Case 3 alone  (NOTE/UNAUDITED)
* `l34Hyp_witness`: `L34Hyp` (all standing hypotheses of `PrintedL34` except the two end hypotheses) holds on the real dissection `D99s` (the 99-tiling scaled by 1/16, tile `(2,3,4)`, `k = 2`, `m = 1`) for its base `[(0,0), (33,0)]`.
  The two end hypotheses `L34EndW`, `L34EndE` are NOT witnessed (they need the vertex figure at the base corners of the 99-tiling).
* `printedL34_of_case3`: with the build's `BRPFW4Case1P.l34Case1`, only `L34Case3` remains for `PrintedL34`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Erdos634.BaseBetaTargetCoord Erdos634.Draft.BRPFW4S7

namespace Erdos634.Draft.BRPFW4

theorem l34Hyp_witness : L34Hyp D99s 2 1 (mkPt 0 0) eU 33 := by
  refine ⟨hasSides_model, hirr, hnoG, norm_eU, ⟨0, D99s_target0⟩, ⟨1, ?_⟩, by norm_num, hside 0⟩
  rw [D99s_target1]
  apply s7_ext <;> simp [eU, mkPt]

theorem printedL34_of_case3 (H3 : L34Case3) : PrintedL34 := printedL34_of_cases l34Case1 H3

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.l34Hyp_witness
#print axioms Erdos634.Draft.BRPFW4.printedL34_of_case3
