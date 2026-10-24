import Erdos634.Draft.BeesonL83H
import Erdos634.Draft.GLCHover
import Erdos634.Draft.LaczFormalMJBits

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP R2b: backward points of a ray lie in the interior of the pivot tile

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 proof), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`back_into_tile`: `Y` in the open edge `(pts k, pts (k+1))` of a tile `T`, the edge on the line `{x : cross w (x - Y) = 0}`, the third vertex strictly on the positive side, `d` with `cross w d < 0`:
then `Y + (-s) • d` is interior to `T` for arbitrarily small `s > 0`.  (Uses `GLC.hover_of_edge_rel_interior`; this is the `Tri.mem_interior_of_cross_pos` step of R2.)
-/

open Erdos634.Geometry

namespace Erdos634.Draft.BeesonL84

theorem back_into_tile (T : Tri) (k : Fin 3) (w d Y : Plane)
    (h0 : cross w (T.pts k - Y) = 0) (h1 : cross w (T.pts (k + 1) - Y) = 0) (h2 : 0 < cross w (T.pts (k + 2) - Y))
    (hY : Y ∈ openSegment ℝ (T.pts k) (T.pts (k + 1))) (hd : cross w d < 0) :
    ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, 0 < s ∧ s < ε ∧ Y + (-s) • d ∈ interior T.carrier := by
  intro ε hε
  have hco := Erdos634.LaczMJ.open_coords T k hY
  have hsub : ∀ a : Plane, cross w (a - Y) = cross w a - cross w Y := by
    intro a
    have := (crossL w).map_sub a Y
    simpa using this
  rw [hsub] at h0 h1 h2
  have hn : cross w (-d) = - cross w d := by simp [cross]; ring
  have hfu : 0 < (crossL w) (-d) := by rw [crossL_apply, hn]; linarith
  obtain ⟨s0, hs0, hall⟩ := Erdos634.GLC.hover_of_edge_rel_interior T k (crossL w) (cross w Y)
    (by simpa using (sub_eq_zero.mp h0)) (by simpa using (sub_eq_zero.mp h1)) (by simpa using (sub_pos.mp h2))
    (Z := Y) (u := -d) hco.1 hco.2.1 (by simp) hfu
  refine ⟨min s0 ε / 2, by have := lt_min hs0 hε; linarith, by have := min_le_right s0 ε; linarith, ?_⟩
  have := hall (min s0 ε / 2) (by have := lt_min hs0 hε; linarith) (by have := min_le_left s0 ε; linarith)
  simpa [neg_smul, smul_neg, sub_eq_add_neg] using this

end Erdos634.Draft.BeesonL84

#print axioms Erdos634.Draft.BeesonL84.back_into_tile
