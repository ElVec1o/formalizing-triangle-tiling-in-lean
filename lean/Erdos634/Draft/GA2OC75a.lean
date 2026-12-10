/- GA2OC chunk: rows a0 in [0, 10) of allCert 75 (single `decide +kernel`; see internal working notes). -/
import Mathlib
import Erdos634.Draft.GA2OCDefs

namespace Erdos634.GA2OC

theorem rows_75a : rowsOK 75 0 10 = true := by decide +kernel

end Erdos634.GA2OC

#print axioms Erdos634.GA2OC.rows_75a
