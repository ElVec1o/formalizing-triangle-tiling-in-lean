import Erdos634.Tiling99
import Erdos634.Draft.BeesonOtherRefuteAng

/-!
# BeesonOtherRefute7 -- NOTE / UNAUDITED

Erdős #634, N = 99, certificate `Tiling99` (tile (2,3,4), target sides (33,24,24) in tile units, scale 16).
Refutes (cosine level): TT-II Thm 1(iii), Thm 2 (Main) (ii) and TT-V Thm 9(ii): target (beta,beta,3alpha) is neither (2alpha,beta,alpha+beta) nor contains 2alpha.
The target side lengths are proved from the certificate (`sides`); the rest is exact integer
arithmetic on law-of-cosines fractions (`BeesonOtherRefuteAng`).
Corner cosines: t1,t2: beta; t3: 3alpha (= pi-2beta).
Left implicit (standard, not checked here): an angle in (0,pi) is determined by its cosine.
Credit: Beeson (statements), Laczkovich, Beeson-Zhang, Herdt, Rosu, Paliy.
-/
namespace Erdos634.BeesonOtherRefute7
open Tiling99 Erdos634.BeesonOtherRefuteAng

theorem sides :
    dist2 (t1 target) (t2 target) = ((528:Int)*528, 0) ∧ dist2 (t1 target) (t3 target) = ((384:Int)*384, 0) ∧
    dist2 (t2 target) (t3 target) = ((384:Int)*384, 0) := by decide +kernel

/-- tile angle cosines: alpha opposite 2, beta opposite 3, gamma opposite 4. -/
def cA : Fr := cosC 3 4 2
def cB : Fr := cosC 2 4 3
def cG : Fr := cosC 2 3 4
/-- target corner cosines at t1, t2, t3. -/
def k1 : Fr := cosC 528 384 384
def k2 : Fr := cosC 528 384 384
def k3 : Fr := cosC 384 384 528
theorem k1_is_beta : eqF k1 cB = true := by decide
theorem k2_is_beta : eqF k2 cB = true := by decide
theorem k3_is_3alpha : eqF k3 (tri cA) = true := by decide
theorem relation_3a_2b : eqF (tri cA) (neg (dbl cB)) = true := by decide
theorem tile_not_120 : eqF cG (-1,2) = false := by decide
theorem tile_not_right : eqF cG (0,1) = false := by decide
theorem no_corner_2alpha : (eqF k1 (dbl cA) || eqF k2 (dbl cA) || eqF k3 (dbl cA)) = false := by decide
theorem iii_cosines_distinct : (eqF (dbl cA) cB || eqF (dbl cA) (neg cG) || eqF cB (neg cG)) = false := by decide
theorem not_similar_to_tile : (24*3 != 33*2 : Bool) = true := by decide

#print axioms Erdos634.BeesonOtherRefute7.k1_is_beta
#print axioms Erdos634.BeesonOtherRefute7.sides
end Erdos634.BeesonOtherRefute7
