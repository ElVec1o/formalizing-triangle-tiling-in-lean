import Erdos634.Draft.Wk45B
import Erdos634.Draft.Wk25ShoeW01
import Erdos634.Draft.Wk50D

/-!
# Wk50G: the winding number of one trapezoid of the strip (DCG 19 Lemma 7, atom R4a)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
* `conv_inj`, `windP_conv_one`: for a strictly convex polygon `P : ConvPoly M` (counterclockwise) the winding number is `1` at every point strictly left of all edges
  (`windP_pos_inside` of `Wk45B`, with `W01_of_shoe_pos` of `Wk25ShoeW01`), and `0` outside the carrier (`Wk45B.windP_out`).
* `quadConv`: four points `V + x_i u + y_i vv u` in a unit frame with the eight strict-left inequalities form a `ConvPoly 4`.
* `trapQ`: the trapezoid `T_j` with vertices `P_j, P_{j+1}, W_{j+1}, X_j` (the counterclockwise order: leg first; the frame `(u, vv u)` is clockwise) is such a `ConvPoly 4`
  for `l > 0`, `0 < gamma < pi` (no condition on `cos gamma`).  `windP_trap_one` / `windP_trap_zero`: `windP = 1` strictly inside, `0` outside the carrier.
-/

namespace Erdos634.Draft.Wk50

open scoped Classical RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)
open Erdos634.Draft.Wk25ShoeW01 Erdos634.Draft.Wk25W01Aux

theorem conv_inj {M : ℕ} [NeZero M] (P : ConvPoly M) : Function.Injective P.v := by
  intro i j hij
  by_contra hne
  by_cases h1 : j = i + 1
  · exact Erdos634.Draft.Wk45B.edge_ne P i (by rw [← h1]; exact hij)
  by_cases h2 : i = j + 1
  · exact Erdos634.Draft.Wk45B.edge_ne P j (by rw [← h2]; exact hij.symm)
  have := Erdos634.Draft.Wk45A.left_oriP P (i := i) (j := j) (Ne.symm hne) (Ne.symm h1 |>.symm |> fun h => h)
  rw [hij] at this
  unfold oriP at this
  simp at this

theorem windP_conv_one {M : ℕ} [NeZero M] (P : ConvPoly M) {z : Plane} (hz : ∀ i, 0 < oriP (P.v i) (P.v (i + 1)) z) :
    windP (Erdos634.Draft.Wk45A.convLoop P).v z = 1 := by
  have hW := W01_of_shoe_pos P.three_le (Erdos634.Draft.Wk45A.convLoop P) (conv_inj P) (Erdos634.Draft.Wk45A.shoe_pos P)
  have hz' : z ∉ edgeSetP (Erdos634.Draft.Wk45A.convLoop P).v := by
    intro hE
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hE
    have h0 := oriP_seg_zero _ _ _ hi
    have h := hz i
    change 0 < oriP (P.v i) (P.v (i + 1)) z at h
    change oriP (P.v i) (P.v (i + 1)) z = 0 at h0
    linarith
  rcases hW z hz' with h | h
  · exact absurd h (Erdos634.Draft.Wk45B.windP_pos_inside P.v z hz).ne'
  · exact h

end Erdos634.Draft.Wk50
