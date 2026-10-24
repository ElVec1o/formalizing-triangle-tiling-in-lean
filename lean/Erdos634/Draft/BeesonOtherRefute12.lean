import Erdos634.R240Tiling
import Erdos634.R264Tiling

/-!
# BeesonOtherRefute12 -- NOTE / UNAUDITED

Erdős #634, register row BO-V-L7.  Credit: Michael Beeson (statement, arXiv 1206.2228v2), Beeson-Rosu,
Beeson-Zhang, Laczkovich, Paliy (N=240 seed), Herdt.

**Printed statement (Beeson, Triangle Tiling V, Lemma 7).**  Let T be a triangle with a 120 degree angle and
integer sides a < b < c (so c^2 = a^2 + b^2 + ab).  Suppose there is an N-tiling of triangle ABC by T and ABC is not
similar to T.  Then no side of ABC has both a and b edges on it.

**Stated here** as `Lemma7Concl lens a b := not (a in lens and b in lens)` for the list `lens` of tile-edge lengths
lying on a side of ABC (tile edges of length a or b only; edge lengths are exact, taken from the certificate).

**Refuted on two certified tilings** (not by the paper's argument, which is not examined here beyond: it cites Thm 1
of the same paper, itself refuted by N=99,126,240,264, see BeesonOtherRefute1):
* N = 240 (`R240Tiling`, tile (3,5,7) at scale 14, equilateral target of side 60 tile units): the side y=0 carries edges of
  lengths 42 (=3), 70 (=5), 98 (=7) with counts computed below; both a=3 and b=5 occur.
* N = 264 (`R264Tiling`, scale 98, target sides 49,72,77): the side from t3 to t1 (length 7056 = 72*98) carries 6 a-edges, 1 b-edge, 7 c-edges (the y=0 side has no b-edge).

Hypotheses witnessed: tile (3,5,7) integer sides, 49 = 9+25+15; target not similar to the tile (240: equilateral;
264: sides 49,72,77 not proportional to 3,5,7); the tiling certificates are `tiling240_certificate`,
`tiling264_certificate` (full separation/bridge is in R240TilingBridge/R264TilingBridge, `Nonempty (CongruentDissection n)`).
Not checked here: that edges with y=0 exhaust "edges on the side" (every tile lies in the target, so those on y=0 are on
the side from (0,0) to (L,0)); the claim needs only existence of one a-edge and one b-edge, so this is irrelevant.
Does NOT refute anything about angle-based statements; only Lemma 7 as printed.
-/
namespace Erdos634.BeesonOtherRefute12

/-- Lemma 7's conclusion for a side whose list of tile-edge lengths is `lens`. -/
def Lemma7Concl (lens : List Nat) (a b : Nat) : Prop := ¬ (a ∈ lens ∧ b ∈ lens)

/-- the tile: 120 degrees opposite the longest side c. -/
theorem tile_120 : (7:Nat)^2 = 3^2 + 5^2 + 3*5 ∧ 3 < 5 ∧ 5 < 7 := by decide

namespace N240
open R240Tiling
def baseEdgeLens : List Nat :=
  tiles.flatMap (fun t =>
    [0,1,2].filterMap (fun e =>
      let pq := edgeOf t e
      let P := pq.1
      let Q := pq.2
      let n := Int.natAbs (P.1 - Q.1)
      if py P == (0,0) && py Q == (0,0) && P.2.1 == 0 && Q.2.1 == 0
         && dist2 P Q == ((n:Int)*n, 0) then some n else none))
theorem sum_eq : baseEdgeLens.sum = 840 := by decide +kernel
theorem only_tile_lengths : ∀ n ∈ baseEdgeLens, n = 42 ∨ n = 70 ∨ n = 98 := by decide +kernel
theorem count_a : baseEdgeLens.count 42 = 9 := by decide +kernel
theorem count_b : baseEdgeLens.count 70 = 1 := by decide +kernel
theorem count_c : baseEdgeLens.count 98 = 4 := by decide +kernel
theorem target_equilateral :
    dist2 (t1 target) (t2 target) = dist2 (t2 target) (t3 target) ∧
    dist2 (t2 target) (t3 target) = dist2 (t3 target) (t1 target) := by decide +kernel
theorem tile_not_equilateral : (3:Nat) ≠ 5 := by decide
theorem not_lemma7 : ¬ Lemma7Concl baseEdgeLens 42 70 := by
  intro h; apply h
  exact ⟨List.count_pos_iff.mp (by rw [count_a]; decide), List.count_pos_iff.mp (by rw [count_b]; decide)⟩
end N240

namespace N264
open R264Tiling
/-- lengths (from the candidates 294,490,686 = 98*(3,5,7)) of tile edges lying on the line S E. -/
def sideLens (S E : Pt) : List Nat :=
  tiles.flatMap (fun t =>
    [0,1,2].filterMap (fun e =>
      let pq := edgeOf t e
      if cross S E pq.1 == (0,0) && cross S E pq.2 == (0,0) then
        ([294,490,686].find? (fun n : Nat => dist2 pq.1 pq.2 == ((n:Int)*n, 0))) else none))
/-- the side from t3 to t1 (length 7056 = 72*98). -/
def side31 : List Nat := sideLens (t3 target) (t1 target)
theorem sum_eq : side31.sum = 7056 := by decide +kernel
theorem count_a : side31.count 294 = 6 := by decide +kernel
theorem count_b : side31.count 490 = 1 := by decide +kernel
theorem count_c : side31.count 686 = 7 := by decide +kernel
theorem target_sides :
    dist2 (t1 target) (t2 target) = ((4802:Int)*4802, 0) ∧ dist2 (t1 target) (t3 target) = ((7056:Int)*7056, 0) ∧
    dist2 (t2 target) (t3 target) = ((7546:Int)*7546, 0) := by decide +kernel
theorem not_similar : (49*5 != 77*3 : Bool) = true := by decide
theorem not_lemma7 : ¬ Lemma7Concl side31 294 490 := by
  intro h; apply h
  exact ⟨List.count_pos_iff.mp (by rw [count_a]; decide), List.count_pos_iff.mp (by rw [count_b]; decide)⟩
end N264

end Erdos634.BeesonOtherRefute12
#print axioms Erdos634.BeesonOtherRefute12.N240.not_lemma7
#print axioms Erdos634.BeesonOtherRefute12.N264.not_lemma7
