import Erdos634.R143Tiling
import Erdos634.Draft.BeesonOtherRefuteAng

/-!
# BeesonOtherRefute10 -- NOTE / UNAUDITED

Erdős #634, N = 143, certificate `R143Tiling` (tile (3,5,7), target sides (39,49,55) in tile units, scale 14).
Refutes (cosine level): TT-II Corollary 2 (N coprime to 6: no non-similar tiling), literally; (the tile has a 120 degree angle, non-isosceles; N=77 refutes Cor. 2 without it).
The target side lengths are proved from the certificate (`sides`); the rest is exact integer
arithmetic on law-of-cosines fractions (`BeesonOtherRefuteAng`).
Corner cosines: tile is the 120 degree tile (cos gamma = -1/2); target not similar to it.
Left implicit (standard, not checked here): an angle in (0,pi) is determined by its cosine.
Credit: Beeson (statements), Laczkovich, Beeson-Zhang, Herdt, Rosu, Paliy.
-/
namespace Erdos634.BeesonOtherRefute10
open R143Tiling Erdos634.BeesonOtherRefuteAng

theorem sides :
    dist2 (t1 target) (t2 target) = ((546:Int)*546, 0) ∧ dist2 (t1 target) (t3 target) = ((770:Int)*770, 0) ∧
    dist2 (t2 target) (t3 target) = ((686:Int)*686, 0) := by decide +kernel

/-- tile angle cosines: alpha opposite 3, beta opposite 5, gamma opposite 7. -/
def cA : Fr := cosC 5 7 3
def cB : Fr := cosC 3 7 5
def cG : Fr := cosC 3 5 7
/-- target corner cosines at t1, t2, t3. -/
def k1 : Fr := cosC 546 770 686
def k2 : Fr := cosC 546 686 770
def k3 : Fr := cosC 770 686 546
theorem tile_is_120 : eqF cG (-1,2) = true := by decide
theorem not_similar_to_tile : (39*5 != 49*3 : Bool) = true := by decide
theorem coprime_to_6 : (Nat.gcd 143 6 == 1 : Bool) = true := by decide

#print axioms Erdos634.BeesonOtherRefute10.tile_is_120
#print axioms Erdos634.BeesonOtherRefute10.sides
end Erdos634.BeesonOtherRefute10
