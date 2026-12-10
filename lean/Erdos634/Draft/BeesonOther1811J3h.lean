import Erdos634.Draft.BeesonOther1811J3h1
import Erdos634.Draft.BeesonOther1811J3h2
import Erdos634.Draft.BeesonOther1811J3h3

/-!
# Beeson 1811.09723 v5, Lemma 14: N = 70, gamma = pi/3, slice p in all (empty allowed list)

NOTE, UNAUDITED.  Credit: Michael Beeson (Lemma 14, Table 5, Fig. 24), Laczkovich, Zhang, Herdt, Rosu, Paliy.  Certificate: `internal working notes`.
-/

namespace Erdos634.Draft.BeesonOther1811J


/-- printed Table 5 row 70, gamma = pi/3: the exact box is EMPTY (squaring artifact in the printed code: the squared quartic (13) has a rational root but the unsquared equation has T < 0). -/
theorem box70_empty : BoxOK [] 70 (-1) :=
  boxOK_of_cover _ (by intro p hp; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; omega)
    (boxOKr_append (boxOKr_append slice_J3h1 slice_J3h2) slice_J3h3)
#print axioms box70_empty

end Erdos634.Draft.BeesonOther1811J
