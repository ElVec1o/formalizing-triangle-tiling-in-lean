import Erdos634.R189Tiling
import Erdos634.Draft.BeesonOtherRefuteAng

/-!
# BeesonOtherRefute9 -- NOTE / UNAUDITED

Erdős #634, N = 189, certificate `R189Tiling` (tile (2,3,4), target sides (63,36,36) in tile units, scale 8).
Refutes (cosine level): TT-II Thm 1(iii), Thm 2 (Main) (ii), TT-V Thm 9(ii): target (alpha,alpha,alpha+2beta).
The target side lengths are proved from the certificate (`sides`); the rest is exact integer
arithmetic on law-of-cosines fractions (`BeesonOtherRefuteAng`).
Corner cosines: t1,t2: alpha; t3: pi-2alpha = alpha+2beta.
Left implicit (standard, not checked here): an angle in (0,pi) is determined by its cosine.
Credit: Beeson (statements), Laczkovich, Beeson-Zhang, Herdt, Rosu, Paliy.
-/
namespace Erdos634.BeesonOtherRefute9
open R189Tiling Erdos634.BeesonOtherRefuteAng

theorem sides :
    dist2 (t1 target) (t2 target) = ((504:Int)*504, 0) ∧ dist2 (t1 target) (t3 target) = ((288:Int)*288, 0) ∧
    dist2 (t2 target) (t3 target) = ((288:Int)*288, 0) := by decide +kernel

/-- tile angle cosines: alpha opposite 2, beta opposite 3, gamma opposite 4. -/
def cA : Fr := cosC 3 4 2
def cB : Fr := cosC 2 4 3
def cG : Fr := cosC 2 3 4
/-- target corner cosines at t1, t2, t3. -/
def k1 : Fr := cosC 504 288 288
def k2 : Fr := cosC 504 288 288
def k3 : Fr := cosC 288 288 504
theorem k1_is_alpha : eqF k1 cA = true := by decide
theorem k2_is_alpha : eqF k2 cA = true := by decide
theorem k3_is_pi_minus_2alpha : eqF k3 (neg (dbl cA)) = true := by decide
theorem relation_3a_2b : eqF (tri cA) (neg (dbl cB)) = true := by decide
theorem tile_not_120 : eqF cG (-1,2) = false := by decide
theorem tile_not_right : eqF cG (0,1) = false := by decide
theorem no_corner_2alpha : (eqF k1 (dbl cA) || eqF k2 (dbl cA) || eqF k3 (dbl cA)) = false := by decide
theorem no_corner_beta : (eqF k1 cB || eqF k2 cB || eqF k3 cB) = false := by decide
theorem iii_cosines_distinct : (eqF (dbl cA) cB || eqF (dbl cA) (neg cG) || eqF cB (neg cG)) = false := by decide
theorem not_similar_to_tile : (36*3 != 63*2 : Bool) = true := by decide

#print axioms Erdos634.BeesonOtherRefute9.k1_is_alpha
#print axioms Erdos634.BeesonOtherRefute9.sides
end Erdos634.BeesonOtherRefute9
