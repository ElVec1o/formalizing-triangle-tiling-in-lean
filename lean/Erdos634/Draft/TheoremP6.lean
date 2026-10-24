-- Draft/TheoremP6.lean — Theorem P with ALL nine conditional hypotheses of
-- `TheoremPConditional.theoremP_conditional` discharged by Lean theorems (0 sorry):
-- S1 (ScaleBaseBeta), S2 (R-4), C3 (LemmaP), C9 (R8+reduction), C10 (ThmIso),
-- C8 (F1Free, 2026-09-29), C1+C2 (LemmaC, 2026-09-30), S4 (R-W) and S5 (R-A) (2026-09-30).
-- `theoremP_6` therefore takes no hypotheses.  Not an audited result: see PAPER_MAP row.
--
-- This is debt clearance, not /goal progress.  No sorry, no native_decide.
-- Imported into All.lean (header updated 2026-10-01).
import Erdos634.Draft.TheoremPConditional
import Erdos634.Draft.ScaleBaseBetaFull
import Erdos634.Draft.RMinus4Full
import Erdos634.Draft.LemmaPProof
import Erdos634.Draft.ThmIsoFull
import Erdos634.Draft.R8F2to4Bridge
import Erdos634.Draft.F1FreeProof
import Erdos634.Draft.LemmaCFinal
import Erdos634.Draft.RWStatementProof
import Erdos634.Draft.RAStatementProof

open scoped Classical

namespace Erdos634.Draft.TheoremP6

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.TheoremPConditional

theorem theoremP_6 :
    ∀ (N : ℕ) (D : CongruentDissection N), N.Prime → N % 4 = 3 → 3 < N → False :=
  theoremP_conditional
    Erdos634.Draft.LemmaCFinal.lemmaCStatement
    Erdos634.Draft.LemmaPProof.lemmaPStatement
    Erdos634.Draft.ThmIsoFull.thmIso
    Erdos634.Draft.F1FreeProof.f1_free_statement
    Erdos634.Draft.R8F2to4Bridge.r8_reduction_statement
    Erdos634.Draft.ScaleBaseBetaFull.scaleBaseBeta
    Erdos634.Geometry.rMinus4
    Erdos634.Draft.RWStatementProof.rwStatement
    Erdos634.Draft.RAStatementProof.raStatement

end Erdos634.Draft.TheoremP6

#print axioms Erdos634.Draft.TheoremP6.theoremP_6
