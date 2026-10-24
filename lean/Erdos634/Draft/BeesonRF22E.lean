import Erdos634.Draft.BeesonRF22C

/-!
# Beeson (arXiv 1206.1974 v7), Lemma 11.9 repair: sides of the tile with a vertex on the leg (internal working notes, an earlier work stream)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 11.9), Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

* `tile_perm`: a tile with a left step `U -> U'` and a third vertex `R`: the three sides `UU'`, `UR`, `U'R` are `slen` of the labels of `R`, `U'`, `U`.
* `perm_sl`: the labels `(idx f, idx g, idx kk)` are a permutation of `(0,1,2)`, so `(|UR|, |UU'|, |U'R|)/t` is one of the six permutations of `(k^2, m^2-k^2, km)`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N : ℕ}

theorem tile_perm (C : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((C.tile i).pts k) ((C.tile i).pts k') = dist (C.model.pts (idx i k)) (C.model.pts (idx i k')))
    {j : Fin N} {d : V2} {U U' R : Plane} (hS : TriStep (C.tile j) d U U') {g : Fin 3} (hg : (C.tile j).pts g = R)
    (hRU : R ≠ U) (hRU' : R ≠ U') :
    ∃ kk f : Fin 3, (C.tile j).pts kk = U ∧ (C.tile j).pts f = U' ∧ f ≠ kk ∧ g ≠ kk ∧ g ≠ f ∧
      dist U U' = slen C (idx j g) ∧ dist U R = slen C (idx j f) ∧ dist U' R = slen C (idx j kk) := by
  obtain ⟨kk, f, g', hk, hf, hfk, hg'k, hg'f, -⟩ := hS
  have hgk : g ≠ kk := by
    intro h; subst h; exact hRU (hg.symm.trans hk)
  have hgf : g ≠ f := by
    intro h; subst h; exact hRU' (hg.symm.trans hf)
  refine ⟨kk, f, hk, hf, hfk, hgk, hgf, ?_, ?_, ?_⟩
  · rw [← hk, ← hf]; exact tile_dist_third C idx hidx j hfk hgk hgf
  · rw [← hk, ← hg]; exact tile_dist_third C idx hidx j hgk hfk (fun h => hgf h.symm)
  · rw [← hf, ← hg]; exact tile_dist_third C idx hidx j hgf hfk.symm hgk.symm

/-- The six permutations: for `u, v, w` pairwise distinct in `Fin 3`, `(sl u, sl v, sl w)` is a permutation of `(k^2, m^2-k^2, km)`. -/
theorem perm_sl (k m : ℤ) (u v w : Fin 3) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let sl : Fin 3 → ℤ := ![k ^ 2, m ^ 2 - k ^ 2, k * m]
    (sl u = k ^ 2 ∧ sl v = m ^ 2 - k ^ 2 ∧ sl w = k * m) ∨ (sl u = k ^ 2 ∧ sl v = k * m ∧ sl w = m ^ 2 - k ^ 2) ∨
      (sl u = m ^ 2 - k ^ 2 ∧ sl v = k ^ 2 ∧ sl w = k * m) ∨ (sl u = m ^ 2 - k ^ 2 ∧ sl v = k * m ∧ sl w = k ^ 2) ∨
      (sl u = k * m ∧ sl v = k ^ 2 ∧ sl w = m ^ 2 - k ^ 2) ∨ (sl u = k * m ∧ sl v = m ^ 2 - k ^ 2 ∧ sl w = k ^ 2) := by
  intro sl
  fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all [sl]

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.tile_perm
#print axioms Erdos634.Draft.LaczFormal.RG.perm_sl
