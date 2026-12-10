import Erdos634.Draft.BeesonOther1811J1

/-!
# Beeson 1811.09723 v5, Lemma 14: controls (N = 40, gamma = pi/3: the table is needed)

NOTE, UNAUDITED.  Credit: Michael Beeson (Lemma 14, Table 5, Fig. 24), Laczkovich, Zhang, Herdt, Rosu, Paliy.  Certificate (Rust: rational roots and an independent brute force agree):
`internal working notes`.
-/

namespace Erdos634.Draft.BeesonOther1811J

/-- control: at N = 40, gamma = pi/3 the box is NOT empty (the tile (5,8,7), printed Table 5 row 40), and the allowed list `[(5,8,7)]` suffices -/
theorem box40_not_empty : ¬ BoxOK [] 40 (-1) := by decide +kernel
theorem box40_tile : BoxOK [(5,8,7)] 40 (-1) := by decide +kernel
#print axioms box40_not_empty
#print axioms box40_tile

end Erdos634.Draft.BeesonOther1811J
