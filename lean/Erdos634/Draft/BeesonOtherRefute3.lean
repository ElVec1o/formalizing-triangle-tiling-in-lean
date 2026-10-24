import Erdos634.R264Tiling

/-!
# BeesonOtherRefute3 -- NOTE / UNAUDITED

Erdős #634. Kernel-checked refutation data for Beeson, *Triangle Tiling V* (arXiv 1206.2228v2),
Theorem 1 ("every row of the d matrix has a zero"), against the `R264Tiling` certificate (N = 264,
tile (3,5,7), scale 98).  `sideSqs` = squared lengths of those tile edges whose two endpoints are
collinear with the target side `t3 target, t1 target` (side of length 72 tile-units); since every tile lies in
the closed target (`insideOK`, part of the certificate) these are exactly the edges lying on that side.
Proved: the multiset of squared lengths has counts (6, 1, 7) for the three tile lengths (86436, 240100, 470596),
and nothing else; with 6*3 + 1*5 + 7*7 = 72.  So the d-matrix row of this side has NO zero.
Not restated here: that the edges tile the side without overlap (interiors-disjoint is in the
bridge; the sum equals the side length by the arithmetic below).
Credit: Beeson (statement), Laczkovich, Beeson-Zhang, Herdt, Rosu, Paliy.
-/
namespace Erdos634.BeesonOtherRefute3
open R264Tiling

def sideSqs : List (Int × Int) :=
  tiles.flatMap (fun t =>
    [0,1,2].filterMap (fun e =>
      let pq := edgeOf t e
      if cross (R264Tiling.t3 target) (R264Tiling.t1 target) pq.1 == (0,0) && cross (R264Tiling.t3 target) (R264Tiling.t1 target) pq.2 == (0,0)
      then some (dist2 pq.1 pq.2) else none))

theorem count1 : sideSqs.count ((86436:Int),(0:Int)) = 6 := by decide +kernel
theorem count2 : sideSqs.count ((240100:Int),(0:Int)) = 1 := by decide +kernel
theorem count3 : sideSqs.count ((470596:Int),(0:Int)) = 7 := by decide +kernel
theorem total : sideSqs.length = 14 := by decide +kernel
/-- the side length: `6*3+1*5+7*7 = 72` and `(98*72)^2 = 49787136`. -/
theorem arith : 6*3+1*5+7*7 = 72 ∧ (98*72)*(98*72) = 49787136 := by decide
theorem sideLen : dist2 (R264Tiling.t3 target) (R264Tiling.t1 target) = ((49787136:Int),(0:Int)) := by decide +kernel

/-- **TT-V Thm 1 fails at N=264**: this side carries edges of all three tile lengths. -/
theorem tt5_thm1_row_has_no_zero :
    sideSqs.count ((86436:Int),(0:Int)) = 6 ∧ sideSqs.count ((240100:Int),(0:Int)) = 1 ∧
    sideSqs.count ((470596:Int),(0:Int)) = 7 ∧ sideSqs.length = 14 :=
  ⟨count1, count2, count3, total⟩

end Erdos634.BeesonOtherRefute3
#print axioms Erdos634.BeesonOtherRefute3.tt5_thm1_row_has_no_zero
