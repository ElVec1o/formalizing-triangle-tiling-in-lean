import Erdos634.R126Tiling

/-!
# BeesonOtherRefute4 -- NOTE / UNAUDITED

Erdős #634. Kernel-checked refutation data for Beeson, *Triangle Tiling V* (arXiv 1206.2228v2),
Theorem 1 ("every row of the d matrix has a zero"), against the `R126Tiling` certificate (N = 126,
tile (6,5,9), scale 81).  `sideSqs` = squared lengths of those tile edges whose two endpoints are
collinear with the target side `t2 target, t3 target` (side of length 84 tile-units); since every tile lies in
the closed target (`insideOK`, part of the certificate) these are exactly the edges lying on that side.
Proved: the multiset of squared lengths has counts (2, 9, 3) for the three tile lengths (236196, 164025, 531441),
and nothing else; with 2*6 + 9*5 + 3*9 = 84.  So the d-matrix row of this side has NO zero.
Not restated here: that the edges tile the side without overlap (interiors-disjoint is in the
bridge; the sum equals the side length by the arithmetic below).
Credit: Beeson (statement), Laczkovich, Beeson-Zhang, Herdt, Rosu, Paliy.
-/
namespace Erdos634.BeesonOtherRefute4
open R126Tiling

def sideSqs : List (Int × Int) :=
  tiles.flatMap (fun t =>
    [0,1,2].filterMap (fun e =>
      let pq := edgeOf t e
      if cross (R126Tiling.t2 target) (R126Tiling.t3 target) pq.1 == (0,0) && cross (R126Tiling.t2 target) (R126Tiling.t3 target) pq.2 == (0,0)
      then some (dist2 pq.1 pq.2) else none))

theorem count1 : sideSqs.count ((236196:Int),(0:Int)) = 2 := by decide +kernel
theorem count2 : sideSqs.count ((164025:Int),(0:Int)) = 9 := by decide +kernel
theorem count3 : sideSqs.count ((531441:Int),(0:Int)) = 3 := by decide +kernel
theorem total : sideSqs.length = 14 := by decide +kernel
/-- the side length: `2*6+9*5+3*9 = 84` and `(81*84)^2 = 46294416`. -/
theorem arith : 2*6+9*5+3*9 = 84 ∧ (81*84)*(81*84) = 46294416 := by decide
theorem sideLen : dist2 (R126Tiling.t2 target) (R126Tiling.t3 target) = ((46294416:Int),(0:Int)) := by decide +kernel

/-- **TT-V Thm 1 fails at N=126**: this side carries edges of all three tile lengths. -/
theorem tt5_thm1_row_has_no_zero :
    sideSqs.count ((236196:Int),(0:Int)) = 2 ∧ sideSqs.count ((164025:Int),(0:Int)) = 9 ∧
    sideSqs.count ((531441:Int),(0:Int)) = 3 ∧ sideSqs.length = 14 :=
  ⟨count1, count2, count3, total⟩

end Erdos634.BeesonOtherRefute4
#print axioms Erdos634.BeesonOtherRefute4.tt5_thm1_row_has_no_zero
