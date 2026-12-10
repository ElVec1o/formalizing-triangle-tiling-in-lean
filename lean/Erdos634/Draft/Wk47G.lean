import Mathlib
import Erdos634.Draft.Wk47F
import Erdos634.Draft.Wk44G
import Erdos634.Draft.Wk27L12Wit
import Erdos634.Draft.L1990NC3K

/-!
# Wk47G: witnesses and negative controls for the convex-vertex lemma and Theorem 14 for a non-convex polygon (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 14), Beeson-Zhang (L-hexagon `hexLoop`, tiling `DL`).

WITNESSES (every hypothesis exhibited on the L-shaped hexagon `hexLoop` = (0,0),(2,0),(2,1),(1,1),(1,2),(0,2), tiled by the three right isosceles triangles `DL`):
* `hex_not_convex`: the vertex (1,1) is a reflex vertex (`oriP < 0`), so `hexLoop` is NOT a `ConvPoly` and `Wk45G.thm14_convex` does not apply to it.
* `hex_lexmin0`, `hex_turn0`: the lexicographically least vertex (0,0) turns left (`Wk47A.lexmin_turn_pos`; direct check `hex_turn0_direct`).
* `thm14_loop_hex`: `Wk47F.thm14_loop` applied to `hexLoop`, `DL` (all hypotheses: `hex_shoe`, `hexLoop_corner`, `DL_region_eq_loopRegion`).
* `sAsum_loop_hex`: `Wk47D.sAsum_loop` at the vertex 0.
NEGATIVE CONTROLS for `Wk47A.lexmin_turn_pos` (it needs BOTH hypotheses):
* `rev_hex_lexmin_turn_neg`: the clockwise loop `revLoop hexLoop` (same set, `shoe < 0`) has a lexicographically least vertex with a RIGHT turn.  So `0 < shoe` is essential.
* `bow_*`: the self-crossing loop `(0,1),(3,0),(3,3),(0,0)` has `0 < shoe`, its lexicographically least vertex `(0,0)` has a RIGHT turn, and two non-adjacent edges meet at `(3/4,3/4)` (not a `SimpleLoop`).  So simplicity is essential.
-/

namespace Erdos634.Draft.Wk47G

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord
open Erdos634.Laczkovich.L1990A (lcot)
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25Shoe (shoe cc)
open Erdos634.Draft.Wk47A (LexMin)

theorem hex_not_convex : oriP (hexLoop.v (3 - 1)) (hexLoop.v 3) (hexLoop.v (3 + 1)) < 0 := by
  show oriP (hexV 2) (hexV 3) (hexV 4) < 0
  simp only [hexV, oriP]
  simp [mkPt_zero, mkPt_one]
  norm_num

theorem hex_lexmin0 : LexMin hexLoop 0 := by
  intro i
  show (hexV 0) 0 < (hexV i) 0 ∨ ((hexV 0) 0 = (hexV i) 0 ∧ (hexV 0) 1 ≤ (hexV i) 1)
  fin_cases i <;> simp [hexV, mkPt_zero, mkPt_one]

theorem hex_turn0 : 0 < oriP (hexLoop.v (0 - 1)) (hexLoop.v 0) (hexLoop.v (0 + 1)) :=
  Erdos634.Draft.Wk47A.lexmin_turn_pos hexLoop Erdos634.Draft.Wk27L12Wit.hex_shoe 0 hex_lexmin0

theorem hex_turn0_direct : 0 < oriP (hexLoop.v (0 - 1)) (hexLoop.v 0) (hexLoop.v (0 + 1)) := by
  show 0 < oriP (hexV 5) (hexV 0) (hexV 1)
  simp only [hexV, oriP]
  simp [mkPt_zero, mkPt_one]
  try norm_num

theorem thm14_loop_hex : ∀ l : Fin 3, IsAlgebraic (Erdos634.Draft.Wk44F.F0 hexLoop) (lcot (DL.model.angleAt l)) :=
  Erdos634.Draft.Wk47F.thm14_loop hexLoop Erdos634.Draft.Wk27L12Wit.hex_shoe Erdos634.Laczkovich.L1990NC3.hexLoop_corner DL
    DL_region_eq_loopRegion

theorem sAsum_loop_hex (idx : Fin 3 → Equiv.Perm (Fin 3)) (hidx : ∀ i v, DL.model.angleAt (idx i v) = (DL.tile i).angleAt v) :
    Erdos634.Draft.LaczFormal.RG.sAsum DL idx (hexLoop.v 0) = Erdos634.Draft.Wk47D.loopAngle hexLoop 0 :=
  Erdos634.Draft.Wk47D.sAsum_loop hexLoop Erdos634.Draft.Wk27L12Wit.hex_shoe Erdos634.Laczkovich.L1990NC3.hexLoop_corner DL
    DL_region_eq_loopRegion 0 hex_turn0 idx hidx

/-! ## negative control 1: `0 < shoe` is essential -/

theorem rev_hex_shoe_neg : shoe (revLoop hexLoop).v < 0 := by
  have h := Erdos634.Draft.Wk25Shoe.shoe_rev hexLoop.v
  have h2 := Erdos634.Draft.Wk27L12Wit.hex_shoe
  show shoe (fun i => hexLoop.v (-i)) < 0
  rw [h]; linarith

theorem rev_hex_lexmin_turn_neg :
    ∃ j, LexMin (revLoop hexLoop) j ∧ oriP ((revLoop hexLoop).v (j - 1)) ((revLoop hexLoop).v j) ((revLoop hexLoop).v (j + 1)) < 0 := by
  refine ⟨0, ?_, ?_⟩
  · intro i
    show (hexV (-0)) 0 < (hexV (-i)) 0 ∨ ((hexV (-0)) 0 = (hexV (-i)) 0 ∧ (hexV (-0)) 1 ≤ (hexV (-i)) 1)
    fin_cases i <;> simp [hexV, mkPt_zero, mkPt_one] <;> decide
  · show oriP (hexV (-(0 - 1))) (hexV (-0)) (hexV (-(0 + 1))) < 0
    simp only [hexV, oriP]
    simp [mkPt_zero, mkPt_one]
    try norm_num

/-! ## negative control 2: simplicity is essential -/

noncomputable def bowV : Fin 4 → Plane := ![mkPt 0 1, mkPt 3 0, mkPt 3 3, mkPt 0 0]

theorem bow_shoe_pos : 0 < shoe bowV := by
  unfold shoe cc
  simp [Fin.sum_univ_succ, bowV, mkPt_zero, mkPt_one]
  try norm_num

theorem bow_lexmin3 : ∀ i : Fin 4, (bowV 3) 0 < (bowV i) 0 ∨ ((bowV 3) 0 = (bowV i) 0 ∧ (bowV 3) 1 ≤ (bowV i) 1) := by
  intro i
  fin_cases i <;> simp [bowV, mkPt_zero, mkPt_one]

theorem bow_turn_neg : oriP (bowV (3 - 1)) (bowV 3) (bowV (3 + 1)) < 0 := by
  have e1 : (3 - 1 : Fin 4) = 2 := by decide
  have e2 : (3 + 1 : Fin 4) = 0 := by decide
  rw [e1, e2]
  simp only [bowV, oriP]
  simp [mkPt_zero, mkPt_one]
  norm_num

/-- two non-adjacent edges (`0 -> 1` and `2 -> 3`) of the bow-tie meet at `(3/4, 3/4)`: it is not a `SimpleLoop` -/
theorem bow_not_simple : ∃ z, z ∈ segment ℝ (bowV 0) (bowV 1) ∧ z ∈ segment ℝ (bowV 2) (bowV 3) := by
  refine ⟨mkPt (3 / 4) (3 / 4), ⟨3 / 4, 1 / 4, by norm_num, by norm_num, by norm_num, ?_⟩, ⟨1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num, ?_⟩⟩
  · ext i
    fin_cases i <;> simp [bowV, mkPt_zero, mkPt_one] <;> norm_num
  · ext i
    fin_cases i <;> simp [bowV, mkPt_zero, mkPt_one] <;> norm_num

end Erdos634.Draft.Wk47G

#print axioms Erdos634.Draft.Wk47G.hex_not_convex
#print axioms Erdos634.Draft.Wk47G.hex_lexmin0
#print axioms Erdos634.Draft.Wk47G.hex_turn0
#print axioms Erdos634.Draft.Wk47G.hex_turn0_direct
#print axioms Erdos634.Draft.Wk47G.thm14_loop_hex
#print axioms Erdos634.Draft.Wk47G.sAsum_loop_hex
#print axioms Erdos634.Draft.Wk47G.rev_hex_shoe_neg
#print axioms Erdos634.Draft.Wk47G.rev_hex_lexmin_turn_neg
#print axioms Erdos634.Draft.Wk47G.bow_shoe_pos
#print axioms Erdos634.Draft.Wk47G.bow_lexmin3
#print axioms Erdos634.Draft.Wk47G.bow_turn_neg
#print axioms Erdos634.Draft.Wk47G.bow_not_simple
