import Mathlib
import Erdos634.Draft.BRPFW4Case3P
import Erdos634.Draft.BRPFW4L34d2
import Erdos634.Draft.BRPFW4L34d4

/-!
# BRPF W4, S7 (module Unc): unconditional corollaries of the applied printed Lemma 34 instances

NOTE, UNAUDITED.  Credit: Beeson-Rosu (arXiv 2607.23453 v3, Section 11, Lemma 34), Beeson, Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.
`L34_applied_D99s` and `L34_applied_126` take `H3 : L34Case3` as a hypothesis; `l34Case3` (BRPFW4Case3P) is now a theorem, so the instances are unconditional.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun
open Erdos634.Draft.BRPFW4S7 (eU D99s)
open Erdos634.Draft.BRPFW4S7K3 (D126s)

namespace Erdos634.Draft.BRPFW4

theorem L34_applied_D99s' : ∃ (u : ℝ) (n : ℕ), 0 ≤ u ∧ u + (n : ℝ) * ((2 : ℕ) : ℝ) ^ 2 ≤ 33 ∧ 2 ≤ n ∧
    CRun D99s (((2 : ℕ) : ℝ) ^ 2) (mkPt 0 0 + u • eU) eU n :=
  L34_applied_D99s l34Case3

theorem L34_applied_126' : ∃ (u : ℝ) (n : ℕ), 0 ≤ u ∧ u + (n : ℝ) * ((3 : ℕ) : ℝ) ^ 2 ≤ 84 ∧ 3 ≤ n ∧
    CRun D126s (((3 : ℕ) : ℝ) ^ 2) (mkPt 45 0 + u • eB) eB n :=
  L34_applied_126 l34Case3

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.L34_applied_D99s'
#print axioms Erdos634.Draft.BRPFW4.L34_applied_126'
