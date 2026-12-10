/- GA2OC chunk: rows a0 in [20, 30) of allCert 75 (single `decide +kernel`; see internal working notes). -/
import Mathlib
import Erdos634.Draft.GA2OCDefs

namespace Erdos634.GA2OC

theorem rows_75c : rowsOK 75 20 10 = true := by decide +kernel

end Erdos634.GA2OC

#print axioms Erdos634.GA2OC.rows_75c
