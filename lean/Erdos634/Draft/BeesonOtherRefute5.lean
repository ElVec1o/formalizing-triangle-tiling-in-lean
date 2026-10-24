import Erdos634.Tiling77

/-!
# BeesonOtherRefute5 -- NOTE / UNAUDITED

Erdős #634. Kernel-checked refutation data for Beeson, *Triangle Tiling V* (arXiv 1206.2228v2),
Theorem 1 ("every row of the d matrix has a zero"), against the `Tiling77` certificate (N = 77,
tile (2,3,4), scale 16).  `sideSqs` = squared lengths of those tile edges whose two endpoints are
collinear with the target side `t1 target, t2 target` (side of length 33 tile-units); since every tile lies in
the closed target (`insideOK`, part of the certificate) these are exactly the edges lying on that side.
Proved: the multiset of squared lengths has counts (5, 5, 2) for the three tile lengths (1024, 2304, 4096),
and nothing else; with 5*2 + 5*3 + 2*4 = 33.  So the d-matrix row of this side has NO zero.
Not restated here: that the edges tile the side without overlap (interiors-disjoint is in the
bridge; the sum equals the side length by the arithmetic below).
Credit: Beeson (statement), Laczkovich, Beeson-Zhang, Herdt, Rosu, Paliy.
-/
namespace Erdos634.BeesonOtherRefute5
open Tiling77

def sideSqs : List (Int × Int) :=
  tiles.flatMap (fun t =>
    [0,1,2].filterMap (fun e =>
      let pq := edgeOf t e
      if cross (Tiling77.t1 target) (Tiling77.t2 target) pq.1 == (0,0) && cross (Tiling77.t1 target) (Tiling77.t2 target) pq.2 == (0,0)
      then some (dist2 pq.1 pq.2) else none))

theorem count1 : sideSqs.count ((1024:Int),(0:Int)) = 5 := by decide +kernel
theorem count2 : sideSqs.count ((2304:Int),(0:Int)) = 5 := by decide +kernel
theorem count3 : sideSqs.count ((4096:Int),(0:Int)) = 2 := by decide +kernel
theorem total : sideSqs.length = 12 := by decide +kernel
/-- the side length: `5*2+5*3+2*4 = 33` and `(16*33)^2 = 278784`. -/
theorem arith : 5*2+5*3+2*4 = 33 ∧ (16*33)*(16*33) = 278784 := by decide
theorem sideLen : dist2 (Tiling77.t1 target) (Tiling77.t2 target) = ((278784:Int),(0:Int)) := by decide +kernel

/-- **TT-V Thm 1 fails at N=77**: this side carries edges of all three tile lengths. -/
theorem tt5_thm1_row_has_no_zero :
    sideSqs.count ((1024:Int),(0:Int)) = 5 ∧ sideSqs.count ((2304:Int),(0:Int)) = 5 ∧
    sideSqs.count ((4096:Int),(0:Int)) = 2 ∧ sideSqs.length = 12 :=
  ⟨count1, count2, count3, total⟩

end Erdos634.BeesonOtherRefute5
#print axioms Erdos634.BeesonOtherRefute5.tt5_thm1_row_has_no_zero
