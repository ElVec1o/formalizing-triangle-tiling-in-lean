import Erdos634.Tiling77
import Erdos634.Draft.BeesonOtherRefuteAng

/-!
# BeesonOtherRefute6 -- NOTE / UNAUDITED

Erdős #634, N = 77, certificate `Tiling77` (tile (2,3,4), target sides (33,16,28) in tile units, scale 16).
Refutes (cosine level): TT-II Lemma 11 (angles alpha,2alpha,2beta, exactly two tiles at the 2beta corner: no tiling); TT-II Corollary 2 (N coprime to 6 gives no non-similar tiling); TT-II Thm 1(iii) and Thm 2(ii) (target shape list).
The target side lengths are proved from the certificate (`sides`); the rest is exact integer
arithmetic on law-of-cosines fractions (`BeesonOtherRefuteAng`).
Corner cosines: t1: 2alpha, t2: alpha, t3: 2beta, with 3alpha+2beta=pi (cos 3alpha = -cos 2beta).
Left implicit (standard, not checked here): an angle in (0,pi) is determined by its cosine.
Credit: Beeson (statements), Laczkovich, Beeson-Zhang, Herdt, Rosu, Paliy.
-/
namespace Erdos634.BeesonOtherRefute6
open Tiling77 Erdos634.BeesonOtherRefuteAng

theorem sides :
    dist2 (t1 target) (t2 target) = ((528:Int)*528, 0) ∧ dist2 (t1 target) (t3 target) = ((256:Int)*256, 0) ∧
    dist2 (t2 target) (t3 target) = ((448:Int)*448, 0) := by decide +kernel

/-- tile angle cosines: alpha opposite 2, beta opposite 3, gamma opposite 4. -/
def cA : Fr := cosC 3 4 2
def cB : Fr := cosC 2 4 3
def cG : Fr := cosC 2 3 4
/-- target corner cosines at t1, t2, t3. -/
def k1 : Fr := cosC 528 256 448
def k2 : Fr := cosC 528 448 256
def k3 : Fr := cosC 256 448 528
theorem k1_is_2alpha : eqF k1 (dbl cA) = true := by decide
theorem k2_is_alpha : eqF k2 cA = true := by decide
theorem k3_is_2beta : eqF k3 (dbl cB) = true := by decide
theorem relation_3a_2b : eqF (tri cA) (neg (dbl cB)) = true := by decide
theorem three_a_lt_pi_half : ((tri cA).1 > 0 ∧ (tri cA).2 > 0) := by decide
theorem tile_not_120 : eqF cG (-1,2) = false := by decide
theorem tile_not_right : eqF cG (0,1) = false := by decide
theorem k2_not_2alpha : eqF k2 (dbl cA) = false := by decide
theorem k2_not_beta : eqF k2 cB = false := by decide
theorem k2_not_alpha_plus_beta : eqF k2 (neg cG) = false := by decide
theorem not_similar_to_tile : (16*3 != 28*2 : Bool) = true := by decide
theorem coprime_to_6 : (Nat.gcd 77 6 == 1 : Bool) = true := by decide

/-- tiles having the vertex `t3 target` (the 2beta corner), with the squared lengths of their two edges there. -/
def atV3 : List ((Int × Int) × (Int × Int)) :=
  tiles.filterMap (fun t =>
    if t1 t == t3 target then some (dist2 (t1 t) (t2 t), dist2 (t1 t) (t3 t))
    else if t2 t == t3 target then some (dist2 (t2 t) (t1 t), dist2 (t2 t) (t3 t))
    else if t3 t == t3 target then some (dist2 (t3 t) (t1 t), dist2 (t3 t) (t2 t))
    else none)

/-- **Exactly two tiles meet at the 2beta corner**, each with edges of squared length 1024, 4096
(so the tile angle there is opposite the side of squared length 2304 = (16*3)^2, i.e. beta). -/
theorem two_tiles_at_2beta :
    atV3.length = 2 ∧ ∀ x ∈ atV3, x = ((1024,0),(4096,0)) ∨ x = ((4096,0),(1024,0)) := by decide +kernel

#print axioms Erdos634.BeesonOtherRefute6.k1_is_2alpha
#print axioms Erdos634.BeesonOtherRefute6.sides
end Erdos634.BeesonOtherRefute6
