import Erdos634.Draft.BeesonOther1811J1

/-!
# Beeson 1811.09723 v5, Lemma 14: kernel check of the finite box for N in 40 (control) and 65, 70 (printed Table 5 rows, gamma = pi/3), empty allowed list (no rational tile)

NOTE, UNAUDITED.  Credit: Michael Beeson (Lemma 14, Fig. 24), Laczkovich, Zhang, Herdt, Rosu, Paliy.  Certificate (Rust: rational roots and an independent brute force agree):
`internal working notes`.  Chunked to stay under 7 GB per `lean` process.
-/

namespace Erdos634.Draft.BeesonOther1811J

/-- control: at N = 40, gamma = pi/3 the box is NOT empty (the tile (5,8,7), printed Table 5 row 40), and the allowed list `[(5,8,7)]` suffices -/
theorem box40_not_empty : ¬ BoxOK [] 40 (-1) := by decide +kernel
theorem box40_tile : BoxOK [(5,8,7)] 40 (-1) := by decide +kernel
/-- printed Table 5 row 65 (9,65,61), gamma = pi/3: the exact box is EMPTY.  The squared quartic (13) has the rational root s = 9/65 (cell (5,1,5)) but the
unsquared equation has T < 0; the printed code has no sign test. -/
theorem box65_empty : BoxOK [] 65 (-1) := by decide +kernel
/-- printed Table 5 row 70 (7,40,37), gamma = pi/3: the exact box is EMPTY (squaring artifact at s = 7/40, cell (2,5,2)). -/
theorem box70_empty : BoxOK [] 70 (-1) := by decide +kernel

#print axioms box40_not_empty
#print axioms box40_tile
#print axioms box65_empty
#print axioms box70_empty

end Erdos634.Draft.BeesonOther1811J
