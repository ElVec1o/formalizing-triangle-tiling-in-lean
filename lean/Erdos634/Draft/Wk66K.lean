import Mathlib
import Erdos634.Draft.Wk66J
import Erdos634.Draft.Wk65W
import Erdos634.Draft.LaczDCG19T4N11

/-!
# Wk66K: witnesses and controls for the wrappers `Wk66J` (Theorem 3 as printed, orientation, straight vertices)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998), Theorem 3; Beeson-Zhang (L-hexagon `hexLoop`, tiling `DL`).
* `hex_regTriples`: `RegTriples (loopRegion hexLoop)` is nonempty (the regular tiling `DL`, labelling `idxW` of `Wk65W`), so the hypothesis `s_1(A) > 0` of `thm3_printed` is satisfiable;
* `hex_thm3_printed`: `thm3_printed` on the L-hexagon (all corners proper: the straight-vertex deletion `reduce_all'` returns a loop with the same region);
* `hexRev_thm3`: `thm3_proper` on the CLOCKWISE listing `revLoop hexLoop` (the clockwise branch is exercised, `ang` uses `intAngleCW`);
* `ang_rev` (control for the definition of `ang`): `ang (revLoop P) j = ang P (-j)` for every proper-corner loop: the geometric interior angle does not depend on the orientation of the listing.
Not witnessed (named blockers): the straight-vertex branch needs a `SimRD` of a polygon with a straight vertex (e.g. the unit square with the midpoint `sqLoop5`: `Wk57` exhibits the reduction `reduce_all'`
but the corpus has no regular tiling record with `D.region = loopRegion sqLoop5`); and the hypothesis `s(A) = infinity` of `cor5_printed` (infinitely many nonsimilar triangles tile a polygon, e.g. right triangles `p : q`
in the square) needs a `SimRD` family indexed by coprime `p, q`, not in the corpus.
-/

namespace Erdos634.Draft.Wk66

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48
open Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk65 (idxW idxW_ok not_irregular_W)
open Erdos634.Draft.Wk38 (TrapDec)
open Erdos634.Draft.Wk47I (shoe_ne_zero_of_simple)
open Erdos634.Draft.Wk53 (RegTriples)
open Erdos634.Draft.Wk49 (intAngleCW intAngle_rev)

theorem hex_regTriples : (RegTriples (loopRegion hexLoop)).Nonempty :=
  ⟨fun l => DL.model.angleAt l / Real.pi, 3, DL, idxW, DL_region_eq_loopRegion, idxW_ok, fun l => rfl, not_irregular_W⟩

theorem hex_thm3_printed :
    ∃ (θ : ℝ) (n : ℕ), PolyListing (loopRegion hexLoop) θ ∧ TrapDec θ (Real.pi - θ) (loopRegion hexLoop) n :=
  thm3_printed hexLoop hexV_inj hex_regTriples

theorem corner_rev {m : ℕ} (P : SimpleLoop (m + 3))
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0) :
    ∀ i : Fin (m + 3), oriP ((revLoop P).v (i - 1)) ((revLoop P).v i) ((revLoop P).v (i + 1)) ≠ 0 := by
  intro i
  have e1 : -(i - 1) = -i + 1 := by abel
  have e2 : -(i + 1) = -i - 1 := by abel
  show oriP (P.v (-(i - 1))) (P.v (-i)) (P.v (-(i + 1))) ≠ 0
  rw [e1, e2, oriP_swap]
  exact neg_ne_zero.mpr (hcorner (-i))

theorem hexRev_thm3 :
    ∃ (θ : ℝ) (k : ℕ), (∃ j, ang (revLoop hexLoop) j = θ) ∧ TrapDec θ (Real.pi - θ) (loopRegion (revLoop hexLoop)) k := by
  refine thm3_proper (revLoop hexLoop) (corner_rev hexLoop Erdos634.Laczkovich.L1990NC3.hexLoop_corner) DL ?_ idxW idxW_ok
    not_irregular_W
  rw [loopRegion_rev]; exact DL_region_eq_loopRegion

theorem ang_rev {m : ℕ} (P : SimpleLoop (m + 3))
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0) (j : Fin (m + 3)) :
    ang (revLoop P) j = ang P (-j) := by
  have hrr : (revLoop (revLoop P)).v = P.v := by funext i; simp [revLoop]
  have key : ∀ i, intAngleCW (revLoop P).v i = intAngle P.v (-i) := by
    intro i
    have := intAngle_rev (revLoop P) (-i)
    rw [neg_neg, hrr] at this
    exact this.symm
  have shr : shoe (revLoop P).v = - shoe P.v := Erdos634.Draft.Wk25Shoe.shoe_rev P.v
  rcases shoe_ne_zero_of_simple P hcorner with hpos | hneg
  · have h1 : ¬ 0 < shoe (revLoop P).v := by rw [shr]; linarith
    unfold ang
    rw [if_neg h1, if_pos hpos, key]
  · have h1 : 0 < shoe (revLoop P).v := by rw [shr]; linarith
    unfold ang
    rw [if_pos h1, if_neg (not_lt.mpr hneg.le), intAngle_rev]

end Erdos634.Draft.Wk66
