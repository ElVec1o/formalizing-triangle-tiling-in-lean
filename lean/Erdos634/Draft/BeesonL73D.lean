import Erdos634.Draft.BeesonL73A
import Erdos634.Draft.BeesonL73B
import Erdos634.Draft.BeesonL73C
import Erdos634.EdgeWordConversion

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i): CONDITIONAL assembly (`lemma75i_cond`), in the shape of `BeesonMap36f.Lemma75iStmt`'s conclusion

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.5 (i), Corollary 7.3), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

THIS IS NOT `Lemma75iStmt`.  It proves the conclusion `exists x z : Q, sideLen D 0 = x lam and sideLen D 1 = z lam` from the following NAMED HYPOTHESES, all still open:
* `BoundaryAnalogue D c` and `CornerStep D c 0`, `CornerStep D c 2` (with `c = sideLen D 2 = 1`): the inputs of `cor73`, which in turn rest on Lemma 7.2 (i) (`h_i`, unproved:
  `wall_walk_maximal`), on a boundary version of Lemmas 7.1/7.2 (not in the printed statement), on the no-relation hypothesis `j c <> u a + v b` (printed: derived in Lemma 7.5 from
  Lemma 7.4 and the sign analysis, NOT formalized) and on the corner single-tile argument (`beta < alpha` or alpha irrational);
* `hX : |AB| = lam` and `hBase : |AC| = 2 a lam` (printed: from the area equation `N = 2 X^2` and the half triangle `ABM`; NOT formalized here);
* `hb`: side AB carries an edge that is not an `a` edge (i.e. `q >= 1`; the printed case `q = 0`, AB all `a` edges, is NOT covered);
* no `LinkC'` witness on a real tiling.
Sides: `0 = AB`, `1 = BC`, `2 = CA`, `a = sideLen D 0`, `b = sideLen D 1`, `c = sideLen D 2` (as in `Lemma75iStmt`: `sideLen D 2 = 1`).
-/

open Erdos634.Geometry Erdos634.Draft.BeesonFan9 Erdos634.EdgeWordConversion

namespace Erdos634.Draft.BeesonL73

variable {N : ℕ}

theorem sum_two_types {n : ℕ} (f : Fin n → ℝ) (A B : ℝ) (h : ∀ t, f t = A ∨ f t = B) :
    ∑ t, f t = (Finset.univ.filter fun t => f t = A).card * A + (Finset.univ.filter fun t => f t ≠ A).card * B := by
  classical
  have : ∀ t, f t = (if f t = A then A else 0) + (if f t ≠ A then B else 0) := by
    intro t
    by_cases h2 : f t = A
    · simp [h2]
    · have hB : f t = B := (h t).resolve_left h2
      rw [if_neg h2, if_pos h2]; linarith
  rw [Finset.sum_congr rfl (fun t _ => this t), Finset.sum_add_distrib]
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem elen_cases3 (D : CongruentDissection N) (e : Fin N × Fin 3) :
    elen D e = sideLen D 0 ∨ elen D e = sideLen D 1 ∨ elen D e = sideLen D 2 := by
  obtain ⟨i, hi⟩ := chain_edge_length_mem_model D e
  have : elen D e = sideLen D i := hi
  fin_cases i <;> simp_all

theorem lemma75i_cond (D : CongruentDissection N) (hN : 0 < N) {lam : ℝ} (hirr : Irrational lam) (hl0 : 0 < lam)
    (hlam : 2 * lam ^ 2 = N) (hc1 : sideLen D 2 = 1)
    (hB : BoundaryAnalogue D (sideLen D 2)) (hA : CornerStep D (sideLen D 2) 0) (hC : CornerStep D (sideLen D 2) 2)
    (hX : dist (D.target.pts 0) (D.target.pts 1) = lam)
    (hBase : dist (D.target.pts 2) (D.target.pts 0) = 2 * sideLen D 0 * lam)
    (hb : ∃ e, OnSide D 0 e ∧ elen D e ≠ sideLen D 0) :
    ∃ x z : ℚ, sideLen D 0 = x * lam ∧ sideLen D 1 = z * lam := by
  classical
  rcases cor73 D (sideLen D 2) hB hA hC with ⟨s2, s0, -⟩ | ⟨s0, -, s2⟩
  · -- base all c, AB without c edges
    obtain ⟨n2, E2, -, hE2, -, hsum2⟩ := side_edges_sum hN D 2
    obtain ⟨n0, E0, -, hE0, hsur0, hsum0⟩ := side_edges_sum hN D 0
    have e2 : (2 : Fin 3) + 1 = 0 := by decide
    rw [e2] at hsum2
    have hbase : 2 * sideLen D 0 * lam = (n2 : ℝ) := by
      rw [← hBase, hsum2, Finset.sum_congr rfl (fun t _ => s2 _ (hE2 t))]
      simp [hc1]
    have e0 : (0 : Fin 3) + 1 = 1 := by decide
    rw [e0] at hsum0
    have hsum0' := hsum0
    rw [hX] at hsum0'
    have hq : 1 ≤ (Finset.univ.filter fun t : Fin n0 => elen D (E0 t) ≠ sideLen D 0).card := by
      obtain ⟨e, he, hne⟩ := hb
      obtain ⟨t, rfl⟩ := hsur0 e he
      exact Finset.card_pos.mpr ⟨t, by simp [hne]⟩
    have hcl : ∀ t, elen D (E0 t) = sideLen D 0 ∨ elen D (E0 t) = sideLen D 1 := by
      intro t
      rcases elen_cases3 D (E0 t) with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd (h.trans rfl) (s0 _ (hE0 t))
    have hside : lam = ((Finset.univ.filter fun t : Fin n0 => elen D (E0 t) = sideLen D 0).card : ℕ) * sideLen D 0 +
        ((Finset.univ.filter fun t : Fin n0 => elen D (E0 t) ≠ sideLen D 0).card : ℕ) * sideLen D 1 := by
      rw [hsum0', sum_two_types _ _ _ hcl]
    exact rat_mult_of_c_base hN hlam hl0 hq hbase hside
  · -- AB, BC all c: lam would be a natural number
    exfalso
    obtain ⟨n0, E0, -, hE0, -, hsum0⟩ := side_edges_sum hN D 0
    have e0 : (0 : Fin 3) + 1 = 1 := by decide
    rw [e0, hX, Finset.sum_congr rfl (fun t _ => s0 _ (hE0 t))] at hsum0
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc1, mul_one] at hsum0
    exact hirr ⟨n0, by rw [hsum0]; simp⟩

end Erdos634.Draft.BeesonL73

#print axioms Erdos634.Draft.BeesonL73.lemma75i_cond
