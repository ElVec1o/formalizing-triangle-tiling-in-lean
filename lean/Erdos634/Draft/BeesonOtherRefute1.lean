import Erdos634.Tiling99

/-!
# BeesonOtherRefute1 — NOTE / UNAUDITED

Erdős #634. Kernel-checked refutation data for Beeson, *Triangle Tiling V* (arXiv 1206.2228v2),
Theorem 1 ("every row of the d matrix has a zero"), against the `Tiling99` certificate
(N = 99, tile (2,3,4), base side 33 of the target, scaled by 16 to 528).

`baseEdgeLens` = lengths (in the certificate scale 16) of those tile edges that lie on the
x-axis (both endpoints with y = 0 in ℤ[√15]) and whose squared length is a rational integer
square; the three tile lengths are 32, 48, 64 (= 16·(2,3,4)).
Proved: they sum to 528 (the whole base), and the multiplicities are 2, 7, 2:
`33 = 2·2 + 7·3 + 2·4`.  So the d-matrix row of this side is (2,7,2), with NO zero.
What this does NOT check here: that the base edges tile the side with no overlap (follows from the
bridge `Tiling99Bridge.pieces_interiors_disjoint` plus the sum = 528; not restated).
Credit: Beeson (statement), Laczkovich, Beeson–Zhang, Herdt, Rosu, Paliy.
-/
namespace Erdos634.BeesonOtherRefute1
open Tiling99

/-- Lengths of tile edges lying on the base `y = 0`, tagged by length² = `n²`. -/
def baseEdgeLens : List Nat :=
  tiles.flatMap (fun t =>
    [0,1,2].filterMap (fun e =>
      let pq := edgeOf t e
      let P := pq.1
      let Q := pq.2
      let n := Int.natAbs (P.1 - Q.1)
      if py P == (0,0) && py Q == (0,0) && P.2.1 == 0 && Q.2.1 == 0
         && dist2 P Q == ((n:Int)*n, 0) then some n else none))

theorem base_sum : baseEdgeLens.sum = 528 := by decide +kernel
theorem base_count_32 : baseEdgeLens.count 32 = 2 := by decide +kernel
theorem base_count_48 : baseEdgeLens.count 48 = 7 := by decide +kernel
theorem base_count_64 : baseEdgeLens.count 64 = 2 := by decide +kernel
theorem base_only_tile_lengths : ∀ n ∈ baseEdgeLens, n = 32 ∨ n = 48 ∨ n = 64 := by decide +kernel

/-- **TT-V Thm 1 fails at N=99**: the side of length 33 carries edges of all three tile lengths. -/
theorem tt5_thm1_row_has_no_zero_N99 :
    baseEdgeLens.count 32 = 2 ∧ baseEdgeLens.count 48 = 7 ∧ baseEdgeLens.count 64 = 2 ∧
    2*2 + 7*3 + 2*4 = 33 := ⟨base_count_32, base_count_48, base_count_64, by decide⟩

end Erdos634.BeesonOtherRefute1
#print axioms Erdos634.BeesonOtherRefute1.tt5_thm1_row_has_no_zero_N99
