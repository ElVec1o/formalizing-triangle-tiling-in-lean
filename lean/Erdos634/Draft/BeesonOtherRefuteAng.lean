/-!
# BeesonOtherRefuteAng -- NOTE / UNAUDITED

Helpers for the corner-cosine refutation files `BeesonOtherRefute6..11` (Beeson, Triangle Tiling II and V).
A cosine is an integer fraction `(num, den)`; equality is cross-multiplication.  `cosC x y z` is the cosine
of the angle between sides `x`, `y` opposite side `z` (law of cosines).  `dbl`, `tri` are the exact
double and triple angle formulas.  Angles in `(0,pi)` are determined by their cosines; that step (cos is
injective on `[0,pi]`) is the only non-arithmetic ingredient left implicit in the downstream files.
Credit: Beeson (statements), Laczkovich, Beeson-Zhang, Herdt, Rosu, Paliy.
-/
namespace Erdos634.BeesonOtherRefuteAng
abbrev Fr := Int × Int
def eqF (a b : Fr) : Bool := a.1 * b.2 == b.1 * a.2
def cosC (x y z : Int) : Fr := (x*x + y*y - z*z, 2*x*y)
def dbl (c : Fr) : Fr := (2*c.1*c.1 - c.2*c.2, c.2*c.2)
def tri (c : Fr) : Fr := (4*c.1*c.1*c.1 - 3*c.1*c.2*c.2, c.2*c.2*c.2)
def neg (c : Fr) : Fr := (-c.1, c.2)
end Erdos634.BeesonOtherRefuteAng
