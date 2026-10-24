import Erdos634.Draft.LaczFormalREG6BOIS
import Erdos634.VertexFigureReal

/-!
# Beeson TT-I (arXiv 1206.2231) Lemma 1, geometric step (internal working notes)

NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.2231), Beeson-Rosu, Zhang, Laczkovich.  Formalization debt, not /goal progress.

`lemma1_dissection`: in a `Dissection` whose tiles have corner angles in `{x,y,z}` (`x ≤ y ≤ z`, positive, sum `π`), let `v` be a boundary point that is not a target
vertex and suppose exactly two tiles `i ≠ j` have `v` as a vertex (the rest do not).  Then the corner angles of `i`, `j` at `v` both equal `z` and `z = π/2`.
Uses `PinPlumbing.pin_angle_sum` (angles at a boundary non-vertex sum to `π`) and `REG6BOIS.lemma1_core`.

MODELLING GAP (named): the printed hypothesis is "only one interior edge emanates from `P`".  Here it is replaced by "exactly two tiles have `P` as a vertex".
The equivalence (k tile sectors at a boundary point of the half-plane sit in angular order, so k corner tiles and no edge-interior tile give k-1 interior rays) needs an
angular ordering of the sectors `vertexCone` of tiles at `P` (their interiors are pairwise disjoint and union is the half-disc); that ordering lemma is NOT in the repo
(`VertexSector` has the cone and its volume only).  So this is Lemma 1 for the "two corner tiles at P" reading of the hypothesis.
-/

open Real Erdos634.Geometry Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal

namespace Erdos634.Draft.LaczFormal.REG7L1

theorem vertex_local (T : Tri) (p : Plane) (h : ∃ j, p = T.pts j) :
    ∃ j : Fin 3, T.localAngle p = cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) :=
  ⟨h.choose, by rw [Tri.localAngle, dif_pos h]⟩

theorem lemma1_dissection {N : ℕ} (D : Dissection N) (x y z : ℝ)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hsum : x + y + z = π)
    (hcorners : ∀ (i : Fin N) (j : Fin 3),
      cornerAngle ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2)) ∈ ({x, y, z} : Finset ℝ))
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    (i j : Fin N) (hij : i ≠ j)
    (hvert : ∀ k : Fin N, (∃ m : Fin 3, v = (D.tile k).pts m) ↔ (k = i ∨ k = j)) :
    (D.tile i).localAngle v = z ∧ (D.tile j).localAngle v = z ∧ z = π / 2 := by
  classical
  have hsumv := Erdos634.PinPlumbing.pin_angle_sum D hv hnv
  have hvals : ∀ k, (∃ m : Fin 3, v = (D.tile k).pts m) →
      (D.tile k).localAngle v = x ∨ (D.tile k).localAngle v = y ∨ (D.tile k).localAngle v = z := by
    intro k hk
    obtain ⟨m, hm⟩ := vertex_local _ _ hk
    have := hcorners k m
    rw [hm]; simp only [Finset.mem_insert, Finset.mem_singleton] at this; exact this
  have hge : ∀ k, (∃ m : Fin 3, v = (D.tile k).pts m) → x ≤ (D.tile k).localAngle v := by
    intro k hk
    rcases hvals k hk with h | h | h <;> rw [h] <;> linarith
  have hi := (hvert i).2 (Or.inl rfl)
  have hj := (hvert j).2 (Or.inr rfl)
  have hzero : ∀ k, k ≠ i → k ≠ j → (D.tile k).localAngle v = 0 := by
    intro k hki hkj
    have hnk : ¬ ∃ m : Fin 3, v = (D.tile k).pts m := fun h => by
      rcases (hvert k).1 h with h | h <;> contradiction
    rcases Erdos634.PinPlumbing.localAngle_cases (D.tile k) v with ⟨m, hm, _⟩ | h2 | hpi | h0
    · exact absurd ⟨m, hm⟩ hnk
    · exact absurd (Erdos634.PinPlumbing.no_interior_tile_at_pin D hv hnv k h2) (by simp)
    · exfalso
      have h3 : ∑ m ∈ ({i, j, k} : Finset (Fin N)), (D.tile m).localAngle v
          ≤ ∑ m, (D.tile m).localAngle v :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun m _ _ => (D.tile m).localAngle_nonneg v)
      rw [Finset.sum_insert (by simp [hij, hki.symm]), Finset.sum_insert (by simp [hkj.symm]),
        Finset.sum_singleton, hsumv, hpi] at h3
      linarith [hge i hi, hge j hj]
    · exact h0
  have hsum2 : (D.tile i).localAngle v + (D.tile j).localAngle v = π := by
    rw [← hsumv, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin N)))]
    · rw [Finset.sum_insert (by simp [hij]), Finset.sum_singleton]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact hzero k hk.1 hk.2
  exact REG6BOIS.lemma1_core x y z _ _ hx hxy hyz hsum (hvals i hi) (hvals j hj) hsum2
    |> fun ⟨a, b, c⟩ => ⟨a, b, c⟩

end Erdos634.Draft.LaczFormal.REG7L1

#print axioms Erdos634.Draft.LaczFormal.REG7L1.lemma1_dissection
