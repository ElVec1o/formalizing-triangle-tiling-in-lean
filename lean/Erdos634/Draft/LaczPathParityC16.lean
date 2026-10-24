import Erdos634.Draft.LaczPathParityC15
import Erdos634.Draft.LaczPathParityB

/-!
# Path parity (K), chunk C16: the link DualAdj -> (A) (NOTE, UNAUDITED)
Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.
Dual-adjacent tiles (shared segment of positive length) in a dissection whose tiles have pairwise distinct vertex abscissas have a
generic abscissa `t` in both open ranges at which their ranks have different parity, and interior points on that line.
-/

open scoped Classical

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry Erdos634.Draft.LaczPathParityB

theorem ext_plane {P Q : Plane} (h0 : P 0 = Q 0) (h1 : P 1 = Q 1) : P = Q := by
  ext k; fin_cases k <;> simp [h0, h1]

theorem dualAdj_nonvertical {N : ℕ} (D : Dissection N) (hd : ∀ i, DistinctX (D.tile i)) {i j : Fin N}
    {P Q : Plane} (hPQ : P ≠ Q) (hP : P ∈ (D.tile i).carrier ∩ (D.tile j).carrier)
    (hQ : Q ∈ (D.tile i).carrier ∩ (D.tile j).carrier) (hij : i ≠ j) : P 0 ≠ Q 0 := by
  intro h
  have hPi := carrier_x_mem _ hP.1; have hPj := carrier_x_mem _ hP.2
  by_cases hI : P 0 ∈ Set.Ioo (xlo (D.tile i)) (xhi (D.tile i))
  · by_cases hJ : P 0 ∈ Set.Ioo (xlo (D.tile j)) (xhi (D.tile j))
    · rcases below_or_above (D.interiors_disjoint hij) hI hJ with hb | hb
      · have a1 := below_y_le hb hP.1 hQ.2 h
        have a2 := below_y_le hb hQ.1 hP.2 h.symm
        exact hPQ (ext_plane h (le_antisymm a2 a1 |>.symm ▸ rfl))
      · have a1 := below_y_le hb hP.2 hQ.1 h
        have a2 := below_y_le hb hQ.2 hP.1 h.symm
        exact hPQ (ext_plane h (le_antisymm a1 a2))
    · rcases (show P 0 = xlo (D.tile j) ∨ P 0 = xhi (D.tile j) by
        by_contra hc; push_neg at hc
        exact hJ ⟨lt_of_le_of_ne hPj.1 (Ne.symm hc.1), lt_of_le_of_ne hPj.2 hc.2⟩) with e | e
      · exact hPQ (extreme_lo (hd j) hP.2 hQ.2 e (h ▸ e))
      · exact hPQ (extreme_hi (hd j) hP.2 hQ.2 e (h ▸ e))
  · rcases (show P 0 = xlo (D.tile i) ∨ P 0 = xhi (D.tile i) by
      by_contra hc; push_neg at hc
      exact hI ⟨lt_of_le_of_ne hPi.1 (Ne.symm hc.1), lt_of_le_of_ne hPi.2 hc.2⟩) with e | e
    · exact hPQ (extreme_lo (hd i) hP.1 hQ.1 e (h ▸ e))
    · exact hPQ (extreme_hi (hd i) hP.1 hQ.1 e (h ▸ e))

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.dualAdj_nonvertical
