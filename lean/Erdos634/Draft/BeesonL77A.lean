import Erdos634.Draft.BeesonL73D

/-!
# Beeson 1206.1974 v7, Lemma 7.2 (i): the relation argument (`relation_of_two_partitions`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 (i): "that would give rise to a relation `jc = ua + vb`, where `j` is the excess of the number of `c` edges on
one side of `QR` over the other"), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Two sets of tile edges `S1`, `S2` (the near-side and far-side partitions of one wall of length `L`, both with `sum elen = L`), `S1` consisting of `c` edges only and `S2` containing a
non-`c` edge, give a relation `j c = u a + v b` with `j > 0` and natural `u`, `v`, where `a = sideLen D 0`, `b = sideLen D 1`, `c = sideLen D 2` are the three model sides.
(For the right tile with `kR = 1`, as in `Lemma75iStmt`, `c` is the hypotenuse.)  `NoRelation D` is the printed hypothesis of Lemma 7.2 / Cor. 7.3 that no such relation exists.
-/

open Erdos634.Geometry Erdos634.Draft.BeesonFan9 Erdos634.EdgeWordConversion Erdos634.Draft.BeesonL73

namespace Erdos634.Draft.BeesonL77

variable {N : ℕ}

/-- The printed hypothesis "there is no relation `j c = u a + v b` with `j > 0`, `u, v >= 0` integers". -/
def NoRelation (D : CongruentDissection N) : Prop :=
  ¬ ∃ j u v : ℕ, 0 < j ∧ (j : ℝ) * sideLen D 2 = u * sideLen D 0 + v * sideLen D 1

theorem sideLen_pos (D : CongruentDissection N) (i : Fin 3) : 0 < sideLen D i := by
  unfold sideLen
  exact dist_pos.mpr fun h => (by decide : ∀ i : Fin 3, i ≠ i + 1) i (D.model.indep.injective h)

theorem sum_filter_two {ι : Type*} [DecidableEq ι] (U : Finset ι) (f : ι → ℝ) (A B : ℝ) (h : ∀ e ∈ U, f e = A ∨ f e = B) :
    ∑ e ∈ U, f e = (U.filter fun e => f e = A).card * A + (U.filter fun e => f e ≠ A).card * B := by
  rw [← Finset.sum_filter_add_sum_filter_not U (fun e => f e = A)]
  congr 1
  · rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2)]; simp
  · rw [Finset.sum_congr rfl (fun e he => ?_ : ∀ e ∈ U.filter (fun e => ¬ f e = A), f e = B)]
    · simp
    · exact (h e (Finset.mem_filter.mp he).1).resolve_left (Finset.mem_filter.mp he).2

theorem relation_of_two_partitions (D : CongruentDissection N) {S1 S2 : Finset (Fin N × Fin 3)} {L : ℝ}
    (h1 : ∑ e ∈ S1, elen D e = L) (h2 : ∑ e ∈ S2, elen D e = L)
    (hc1 : ∀ e ∈ S1, elen D e = sideLen D 2) (hnc : ∃ e ∈ S2, elen D e ≠ sideLen D 2) :
    ∃ j u v : ℕ, 0 < j ∧ (j : ℝ) * sideLen D 2 = u * sideLen D 0 + v * sideLen D 1 := by
  classical
  set a := sideLen D 0
  set b := sideLen D 1
  set c := sideLen D 2
  have ha : 0 < a := sideLen_pos D 0
  have hb : 0 < b := sideLen_pos D 1
  have hc : 0 < c := sideLen_pos D 2
  set T := S2.filter fun e => elen D e = c with hT
  set U := S2.filter fun e => ¬ elen D e = c with hU
  have hS1 : ∑ e ∈ S1, elen D e = S1.card * c := by
    rw [Finset.sum_congr rfl hc1]; simp
  have hTs : ∑ e ∈ T, elen D e = T.card * c := by
    rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2), Finset.sum_const, nsmul_eq_mul]
  have hUs : ∑ e ∈ U, elen D e = (U.filter fun e => elen D e = a).card * a + (U.filter fun e => elen D e ≠ a).card * b := by
    apply sum_filter_two
    intro e he
    have hne : elen D e ≠ c := (Finset.mem_filter.mp he).2
    rcases elen_cases3 D e with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hne
  have hS2 : ∑ e ∈ S2, elen D e = T.card * c + ((U.filter fun e => elen D e = a).card * a + (U.filter fun e => elen D e ≠ a).card * b) := by
    rw [← Finset.sum_filter_add_sum_filter_not S2 (fun e => elen D e = c), hTs, hUs]
  have hUne : 0 < U.card := by
    obtain ⟨e, he, hne⟩ := hnc
    exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hne⟩⟩
  have hUsplit : (U.filter fun e => elen D e = a).card + (U.filter fun e => elen D e ≠ a).card = U.card :=
    Finset.card_filter_add_card_filter_not _
  have hpos : 0 < ((U.filter fun e => elen D e = a).card : ℝ) * a + ((U.filter fun e => elen D e ≠ a).card : ℝ) * b := by
    rcases Nat.eq_zero_or_pos (U.filter fun e => elen D e = a).card with h0 | h0
    · have h1' : 0 < (U.filter fun e => elen D e ≠ a).card := by omega
      have h3 : (0 : ℝ) < ((U.filter fun e => elen D e ≠ a).card : ℝ) := by exact_mod_cast h1'
      have h4 := mul_pos h3 hb
      rw [h0]; simpa using h4
    · have h3 : (0 : ℝ) < ((U.filter fun e => elen D e = a).card : ℝ) := by exact_mod_cast h0
      have h4 := mul_pos h3 ha
      have h5 : 0 ≤ ((U.filter fun e => elen D e ≠ a).card : ℝ) * b := by positivity
      linarith
  have heq : (S1.card : ℝ) * c = T.card * c + (((U.filter fun e => elen D e = a).card : ℝ) * a + ((U.filter fun e => elen D e ≠ a).card : ℝ) * b) := by
    rw [← hS1, h1, ← h2, hS2]
  have hlt : T.card < S1.card := by
    by_contra hge
    rw [not_lt] at hge
    have : (S1.card : ℝ) * c ≤ T.card * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hge) hc.le
    nlinarith
  refine ⟨S1.card - T.card, (U.filter fun e => elen D e = a).card, (U.filter fun e => elen D e ≠ a).card, by omega, ?_⟩
  push_cast [Nat.cast_sub hlt.le]
  nlinarith [heq]

end Erdos634.Draft.BeesonL77

#print axioms Erdos634.Draft.BeesonL77.relation_of_two_partitions
