import Erdos634.R264Tiling
import Erdos634.Draft.BeesonOtherRefuteAng

/-!
# BeesonOtherRefute11 -- NOTE / UNAUDITED

Erdős #634, N = 264, certificate `R264Tiling` (tile (3,5,7), target sides (49,72,77) up to order in tile units, scale 98).
Refutes (cosine level): TT-V Thm 8(iv) (N >= 479 if ABC has an alpha angle and an angle 2alpha) -- literally, for alpha = the tile angle with cos 11/14 (the larger of the two non-120 angles); NOT refuted if alpha<beta is intended.
The target side lengths are proved from the certificate (`sides`); the rest is exact integer
arithmetic on law-of-cosines fractions (`BeesonOtherRefuteAng`).
Corner cosines: with x the tile angle of cos 11/14 (opposite side 5): t3: x, t1: 2x, t2: pi-3x (= 3 * the other angle, TT-V Thm 6).
Left implicit (standard, not checked here): an angle in (0,pi) is determined by its cosine.
Credit: Beeson (statements), Laczkovich, Beeson-Zhang, Herdt, Rosu, Paliy.
-/
namespace Erdos634.BeesonOtherRefute11
open R264Tiling Erdos634.BeesonOtherRefuteAng

theorem sides :
    dist2 (t1 target) (t2 target) = ((4802:Int)*4802, 0) ∧ dist2 (t1 target) (t3 target) = ((7056:Int)*7056, 0) ∧
    dist2 (t2 target) (t3 target) = ((7546:Int)*7546, 0) := by decide +kernel

/-- tile angle cosines: alpha opposite 3, beta opposite 5, gamma opposite 7. -/
def cA : Fr := cosC 5 7 3
def cB : Fr := cosC 3 7 5
def cG : Fr := cosC 3 5 7
/-- target corner cosines at t1, t2, t3. -/
def k1 : Fr := cosC 4802 7056 7546
def k2 : Fr := cosC 4802 7546 7056
def k3 : Fr := cosC 7056 7546 4802
theorem t3_is_x : eqF k3 cB = true := by decide
theorem t1_is_2x : eqF k1 (dbl cB) = true := by decide
theorem t2_is_pi_minus_3x : eqF k2 (neg (tri cB)) = true := by decide
theorem tile_is_120 : eqF cG (-1,2) = true := by decide
theorem not_similar_to_tile : (49*5 != 77*3 : Bool) = true := by decide
theorem thm6_formula : (3*1*(5+2*3)*(5+3) = 264 ∧ 1*7*7 = 49 ∧ 1*7*(5+2*3) = 77 ∧ 3*1*3*(5+3) = 72 : Bool) = true := by decide

#print axioms Erdos634.BeesonOtherRefute11.t3_is_x
#print axioms Erdos634.BeesonOtherRefute11.sides
end Erdos634.BeesonOtherRefute11
