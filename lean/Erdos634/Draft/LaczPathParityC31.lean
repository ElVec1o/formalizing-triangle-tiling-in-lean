import Erdos634.Draft.LaczPathParityC30

/-!
# Path parity, chunk C31: genericity by a shear, and `DualBipartite` from interior fan evenness (NOTE, UNAUDITED)
Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.  Formalization debt, not progress on /goal.
For a suitable shear `s` every tile of the transported dissection has pairwise distinct vertex abscissas; then C29 applies.
`dualBipartite_of_interiorFansEven`: every dissection with an even number of tiles at each interior tiling vertex has a
bipartite dual graph.
-/

open scoped Classical

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry Erdos634.DissectionMap Erdos634.Draft.LaczPathParityB Erdos634.Draft.LaczFormal.Graph

theorem exists_shear_distinct {N : ℕ} (D : Dissection N) :
    ∃ s : ℝ, ∀ i : Fin N, DistinctX ((mapDissection (shear s) D).tile i) := by
  let bad : Fin N × Fin 3 × Fin 3 → Set ℝ := fun x =>
    {s | x.2.1 ≠ x.2.2 ∧ ((D.tile x.1).pts x.2.1 0 - (D.tile x.1).pts x.2.2 0) +
        s * ((D.tile x.1).pts x.2.1 1 - (D.tile x.1).pts x.2.2 1) = 0}
  have hfin : (⋃ x, bad x).Finite := by
    apply Set.finite_iUnion
    intro x
    apply Set.Subsingleton.finite
    intro s hs s' hs'
    obtain ⟨hne, h1⟩ := hs
    obtain ⟨-, h2⟩ := hs'
    by_contra hss
    have hp : (D.tile x.1).pts x.2.1 1 - (D.tile x.1).pts x.2.2 1 = 0 := by
      have : (s - s') * ((D.tile x.1).pts x.2.1 1 - (D.tile x.1).pts x.2.2 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (sub_eq_zero.1 h) hss
      · exact h
    have hq : (D.tile x.1).pts x.2.1 0 - (D.tile x.1).pts x.2.2 0 = 0 := by rw [hp] at h1; linarith
    apply hne
    apply (D.tile x.1).indep.injective
    exact ext_plane (by linarith) (by linarith)
  obtain ⟨s, -, hs⟩ := (Set.infinite_univ.diff hfin).nonempty
  refine ⟨s, fun i k l hkl h => hs ?_⟩
  simp only [Set.mem_iUnion]
  refine ⟨(i, k, l), hkl, ?_⟩
  have h' : (shear s ((D.tile i).pts k)) 0 = (shear s ((D.tile i).pts l)) 0 := h
  rw [shear_apply0, shear_apply0] at h'
  linarith

theorem dualBipartite_of_interiorFansEven {N : ℕ} (D : Dissection N) (hF : InteriorFansEven D) : DualBipartite D := by
  obtain ⟨s, hd⟩ := exists_shear_distinct D
  obtain ⟨c, hc⟩ := dualBipartite_of_distinctX (mapDissection (shear s) D) hd (hEven_map (shear s) D hF)
  exact ⟨c, fun i j h => hc i j (dualAdj_map _ D h)⟩

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.dualBipartite_of_interiorFansEven
