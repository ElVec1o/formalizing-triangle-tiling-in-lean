import Mathlib

/-!
# Beeson 1206.1974 v7, Lemma 7.2 (ii): the counting step on the link graph `Gamma_c` (batch L72a)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2, Corollary 7.3), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Abstract part of the printed proof of Lemma 7.2: on a finite digraph, if every node has in-degree <= 1 and every link `P -> Q` is
followed by a link `Q -> R` (printed (i)), then every node has in-degree = out-degree, and a node with a link has in = out = 1
(printed (ii)).  The geometric inputs, NOT proved here, are: (i) itself (needs Lemma 7.1, the fan at `Q`), and in-degree <= 1
(a link `PQ` lies on an internal segment through `Q`).  So `Lemma75iStmt` is NOT yet derived.
-/

open scoped Classical

namespace Erdos634.BeesonL72

variable {V : Type*} [Fintype V]

noncomputable def indeg (E : V → V → Prop) (Q : V) : ℕ := (Finset.univ.filter fun P => E P Q).card
noncomputable def outdeg (E : V → V → Prop) (Q : V) : ℕ := (Finset.univ.filter fun R => E Q R).card

theorem sum_in_eq_out (E : V → V → Prop) :
    ∑ Q, indeg E Q = ∑ Q, outdeg E Q := by
  have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := (Finset.univ : Finset V))
    (t := (Finset.univ : Finset V)) (fun a b => E b a)
  simpa [indeg, outdeg, Finset.bipartiteAbove, Finset.bipartiteBelow] using this

/-- Printed Lemma 7.2 (ii) (counting step): from (i) and in-degree <= 1, in-degree = out-degree at every node. -/
theorem in_eq_out (E : V → V → Prop) (hin : ∀ Q, indeg E Q ≤ 1) (hi : ∀ P Q, E P Q → ∃ R, E Q R) :
    ∀ Q, indeg E Q = outdeg E Q := by
  have hle : ∀ Q, indeg E Q ≤ outdeg E Q := by
    intro Q
    by_cases h0 : indeg E Q = 0
    · omega
    · have h1 := hin Q
      have : 0 < (Finset.univ.filter fun P => E P Q).card := Nat.pos_of_ne_zero h0
      obtain ⟨P, hP⟩ := Finset.card_pos.mp this
      obtain ⟨R, hR⟩ := hi P Q (by simpa using hP)
      have : 0 < outdeg E Q := Finset.card_pos.mpr ⟨R, by simpa using hR⟩
      omega
  exact fun Q => ((Finset.sum_eq_sum_iff_of_le (fun Q _ => hle Q)).mp (sum_in_eq_out E) Q (Finset.mem_univ _))

theorem in_out_one (E : V → V → Prop) (hin : ∀ Q, indeg E Q ≤ 1) (hi : ∀ P Q, E P Q → ∃ R, E Q R)
    {P Q : V} (h : E P Q) : indeg E Q = 1 ∧ outdeg E Q = 1 := by
  have he := in_eq_out E hin hi Q
  have hpos : 0 < indeg E Q := Finset.card_pos.mpr ⟨P, by simpa using h⟩
  have := hin Q
  omega

/-- Witness: the 3-cycle on `Fin 3` satisfies every hypothesis. -/
theorem witness_cycle :
    (∀ Q, indeg (fun a b : Fin 3 => b = a + 1) Q ≤ 1) ∧ (∀ P Q, (fun a b : Fin 3 => b = a + 1) P Q → ∃ R, (fun a b : Fin 3 => b = a + 1) Q R)
      ∧ ∃ P Q, (fun a b : Fin 3 => b = a + 1) P Q := by
  refine ⟨?_, fun P Q _ => ⟨Q + 1, rfl⟩, 0, 1, by decide⟩
  intro Q
  have : (Finset.univ.filter fun P : Fin 3 => Q = P + 1) = {Q - 1} := by
    ext P; simp; constructor <;> intro h <;> [skip; skip] <;> (revert h; revert P; revert Q; decide)
  simp [indeg, this]

#print axioms Erdos634.BeesonL72.in_out_one
#print axioms Erdos634.BeesonL72.witness_cycle

end Erdos634.BeesonL72
