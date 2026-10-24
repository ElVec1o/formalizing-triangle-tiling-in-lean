import Erdos634.R240Tiling

/-!
# BeesonOtherRefute2 -- NOTE / UNAUDITED

Erdős #634. Kernel-checked refutation data for Beeson, *Triangle Tiling V* (arXiv 1206.2228v2),
Theorem 1 ("every row of the d matrix has a zero"), against the `R240Tiling` certificate (N = 240,
tile (3,5,7), scale 14).  `sideSqs` = squared lengths of those tile edges whose two endpoints are
collinear with the target side `t1 target, t2 target` (side of length 60 tile-units); since every tile lies in
the closed target (`insideOK`, part of the certificate) these are exactly the edges lying on that side.
Proved: the multiset of squared lengths has counts (9, 1, 4) for the three tile lengths (1764, 4900, 9604),
and nothing else; with 9*3 + 1*5 + 4*7 = 60.  So the d-matrix row of this side has NO zero.
Not restated here: that the edges tile the side without overlap (interiors-disjoint is in the
bridge; the sum equals the side length by the arithmetic below).
Credit: Beeson (statement), Laczkovich, Beeson-Zhang, Herdt, Rosu, Paliy, Paliy (240-tile seed).
-/
namespace Erdos634.BeesonOtherRefute2
open R240Tiling

def sideSqs : List (Int × Int) :=
  tiles.flatMap (fun t =>
    [0,1,2].filterMap (fun e =>
      let pq := edgeOf t e
      if cross (R240Tiling.t1 target) (R240Tiling.t2 target) pq.1 == (0,0) && cross (R240Tiling.t1 target) (R240Tiling.t2 target) pq.2 == (0,0)
      then some (dist2 pq.1 pq.2) else none))

theorem count1 : sideSqs.count ((1764:Int),(0:Int)) = 9 := by decide +kernel
theorem count2 : sideSqs.count ((4900:Int),(0:Int)) = 1 := by decide +kernel
theorem count3 : sideSqs.count ((9604:Int),(0:Int)) = 4 := by decide +kernel
theorem total : sideSqs.length = 14 := by decide +kernel
/-- the side length: `9*3+1*5+4*7 = 60` and `(14*60)^2 = 705600`. -/
theorem arith : 9*3+1*5+4*7 = 60 ∧ (14*60)*(14*60) = 705600 := by decide
theorem sideLen : dist2 (R240Tiling.t1 target) (R240Tiling.t2 target) = ((705600:Int),(0:Int)) := by decide +kernel

/-- **TT-V Thm 1 fails at N=240**: this side carries edges of all three tile lengths. -/
theorem tt5_thm1_row_has_no_zero :
    sideSqs.count ((1764:Int),(0:Int)) = 9 ∧ sideSqs.count ((4900:Int),(0:Int)) = 1 ∧
    sideSqs.count ((9604:Int),(0:Int)) = 4 ∧ sideSqs.length = 14 :=
  ⟨count1, count2, count3, total⟩

end Erdos634.BeesonOtherRefute2
#print axioms Erdos634.BeesonOtherRefute2.tt5_thm1_row_has_no_zero
