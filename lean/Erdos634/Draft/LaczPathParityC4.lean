import Erdos634.Draft.LaczPathParityC3
import Erdos634.Draft.BeesonFanWit

/-!
# Path parity: witness for `fan_closedDualWalk` (NOTE, UNAUDITED).  Credit: Beeson, Laczkovich.
The centroid 3-split of a triangle has an interior vertex, and its fan is a closed dual walk of length 3.
-/

open scoped Classical

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczPathParityB

theorem fan_closedDualWalk_witness :
    ∃ (D : Dissection 3) (w : List (Fin 3)), ClosedDualWalk D w ∧ 0 < w.length := by
  obtain ⟨D, V, hV, hvert, -⟩ := centroid_dissection_witness
  obtain ⟨w, hw, hl⟩ := fan_closedDualWalk D V hV hvert
  obtain ⟨i0, k0, hk0⟩ := hvert
  have : Nonempty (AtV D V) := ⟨⟨i0, hk0 ▸ subset_convexHull ℝ _ ⟨k0, rfl⟩⟩⟩
  exact ⟨D, w, hw, by rw [hl]; exact Fintype.card_pos⟩

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.fan_closedDualWalk_witness
