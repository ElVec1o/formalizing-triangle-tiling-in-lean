import Erdos634.Draft.LaczPathParityC31

/-!
# Path parity, chunk C32: Lemma 12's dual bipartiteness for congruent dissections, and missing lemma P1 (NOTE, UNAUDITED)
Credit: Michael Beeson (Lemma 12, Lemma 10), Laczkovich (DCG 48 (2012)), Beeson-Zhang.  Formalization debt, not progress on /goal.
* `dualBipartite_lemma12`: for a `CongruentDissection` with Beeson's hypotheses (3 alpha + 2 beta = pi, alpha/pi irrational, the three-alpha
  data, no Triple3), the dual graph is bipartite (the +-1 coloring of Lemma 12), via the path-parity route.
* `closed_even_of_bipartite`, `vertexCyclesGenerate_of_bipartite`: missing lemma P1 (`VertexCyclesGenerate`) follows.
-/

open scoped Classical

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry Erdos634.Draft.LaczPathParityB Erdos634.Draft.LaczFormal.Graph Erdos634.BeesonColoring Erdos634.BeesonColoring3

theorem dualBipartite_lemma12 {N : ℕ} (D : CongruentDissection N) {α β a b c : ℝ}
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hns : ¬ Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β)) :
    DualBipartite D.toDissection :=
  dualBipartite_of_interiorFansEven _ (interiorFansEven D hirr hrel h hns)

theorem closed_even_of_bipartite {N : ℕ} (D : Dissection N) (hb : DualBipartite D) :
    ∀ w, ClosedDualWalk D w → Even w.length := by
  obtain ⟨c, hc⟩ := hb
  rintro w ⟨hw, hadj⟩
  obtain ⟨n, hn⟩ : ∃ n, w.length = n + 1 := ⟨w.length - 1, by have := List.length_pos_of_ne_nil hw; omega⟩
  have hterm : ∀ k : Fin w.length, c (w.get k) + c (w.get ⟨(k + 1) % w.length, Nat.mod_lt _ (by omega)⟩) = 1 := by
    intro k
    have := hc _ _ (hadj k k.2)
    generalize c (w.get k) = x at this ⊢
    generalize c (w.get ⟨(k + 1) % w.length, Nat.mod_lt _ (by omega)⟩) = y at this ⊢
    revert x y; decide
  have hsum : ∑ k : Fin w.length, (c (w.get k) + c (w.get ⟨(k + 1) % w.length, Nat.mod_lt _ (by omega)⟩)) = (w.length : ZMod 2) := by
    rw [Finset.sum_congr rfl (fun k _ => hterm k)]; simp
  have hrot : ∑ k : Fin w.length, c (w.get ⟨(k + 1) % w.length, Nat.mod_lt _ (by omega)⟩) = ∑ k : Fin w.length, c (w.get k) := by
    set L := w.length with hL
    let F : ℕ → ZMod 2 := fun k => if hk : k < L then c (w.get ⟨k, hk⟩) else 0
    have e1 : ∀ k : Fin L, c (w.get ⟨(k + 1) % L, Nat.mod_lt _ (by omega)⟩) = F (((k : ℕ) + 1) % L) := by
      intro k; simp only [F, dif_pos (Nat.mod_lt _ (show 0 < L by omega))]
    have e2 : ∀ k : Fin L, c (w.get k) = F k := by
      intro k; simp only [F, dif_pos k.2]; rfl
    rw [Finset.sum_congr rfl (fun k _ => e1 k), Finset.sum_congr rfl (fun k _ => e2 k)]
    rw [Fin.sum_univ_eq_sum_range (fun k => F ((k + 1) % L)) L, Fin.sum_univ_eq_sum_range F L]
    have hLn : L = n + 1 := hn
    rw [hLn, Finset.sum_range_succ, Finset.sum_range_succ' F n]
    rw [Nat.mod_self]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Nat.mod_eq_of_lt (by have := Finset.mem_range.1 hk; omega)]
  rw [Finset.sum_add_distrib, hrot] at hsum
  have h2 : ∀ y : ZMod 2, y + y = 0 := fun y => CharTwo.add_self_eq_zero y
  rw [h2] at hsum
  exact (ZMod.natCast_eq_zero_iff_even).1 hsum.symm

theorem vertexCyclesGenerate_of_bipartite {N : ℕ} (D : Dissection N) (hb : DualBipartite D) : VertexCyclesGenerate D :=
  fun _ => closed_even_of_bipartite D hb

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.dualBipartite_lemma12
#print axioms Erdos634.Draft.LaczPathParityC.closed_even_of_bipartite
