import Mathlib.Tactic

/-!
# VertexFan 5, part 8: Beeson (1206.1974 v7) Lemma 7.2 (ii), the degree count on a finite link graph

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Definition 6.1 and Lemma 7.2), after Laczkovich (DCG 48 (2012), Sect. 8, link graph).
Formalization debt, not progress on the /goal outcomes.

Printed proof of Lemma 7.2 (ii): in-degree of every node of `Gamma_c` is at most 1 (geometric), out-degree `>= 1` where the in-degree is
`>= 1` (part (i), geometric via Lemma 7.1), "since every link has one head and one tail, the total in-degree is equal to the total
out-degree", hence in-degree = out-degree at every node, hence both are 1 at a node of the graph.  The counting step is pure
combinatorics and is proved here for an arbitrary finite set of directed links `L`; the two geometric inputs (`hin`, `hout`) are the
hypotheses.  NOT included: the definition of the links of `Gamma_c` on a real dissection (left-maximal internal segments with all `c`
edges on one side, Definition 6.1 (i)-(iv)) and the proofs of `hin` and of Lemma 7.1 / 7.2 (i) (parity of `c` edges at `Q`).
-/

namespace Erdos634.BeesonFan5

open Finset

theorem degree_balance {V : Type*} [DecidableEq V] (L : Finset (V × V))
    (hin : ∀ v, (L.filter (fun l => l.2 = v)).card ≤ 1)
    (hout : ∀ v, 0 < (L.filter (fun l => l.2 = v)).card → 0 < (L.filter (fun l => l.1 = v)).card) :
    ∀ v, (L.filter (fun l => l.1 = v)).card = (L.filter (fun l => l.2 = v)).card := by
  classical
  set S : Finset V := L.image Prod.fst ∪ L.image Prod.snd with hS
  have hle : ∀ v, (L.filter (fun l => l.2 = v)).card ≤ (L.filter (fun l => l.1 = v)).card := by
    intro v
    by_cases h0 : (L.filter (fun l => l.2 = v)).card = 0
    · omega
    · have h1 := hout v (by omega)
      have h2 := hin v
      omega
  have hsumout : L.card = ∑ v ∈ S, (L.filter (fun l => l.1 = v)).card :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun l hl =>
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl))
  have hsumin : L.card = ∑ v ∈ S, (L.filter (fun l => l.2 = v)).card :=
    Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (fun l hl =>
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl))
  have heq : ∑ v ∈ S, (L.filter (fun l => l.2 = v)).card = ∑ v ∈ S, (L.filter (fun l => l.1 = v)).card :=
    hsumin.symm.trans hsumout
  have hall := (Finset.sum_eq_sum_iff_of_le (fun v _ => hle v)).mp heq
  intro v
  by_cases hv : v ∈ S
  · exact (hall v hv).symm
  · have h1 : L.filter (fun l => l.1 = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro l hl h
      exact hv (h ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl))
    have h2 : L.filter (fun l => l.2 = v) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro l hl h
      exact hv (h ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hl))
    rw [h1, h2]

/-- **Lemma 7.2 (ii) from (i) and "in-degree at most 1".**  Every node that is the head or the tail of a link has in-degree 1 and
out-degree 1. -/
theorem lemma72_ii_of_i {V : Type*} [DecidableEq V] (L : Finset (V × V))
    (hin : ∀ v, (L.filter (fun l => l.2 = v)).card ≤ 1)
    (hout : ∀ v, 0 < (L.filter (fun l => l.2 = v)).card → 0 < (L.filter (fun l => l.1 = v)).card) :
    ∀ v, (0 < (L.filter (fun l => l.2 = v)).card ∨ 0 < (L.filter (fun l => l.1 = v)).card) →
      (L.filter (fun l => l.2 = v)).card = 1 ∧ (L.filter (fun l => l.1 = v)).card = 1 := by
  intro v hv
  have hb := degree_balance L hin hout v
  have h1 := hin v
  omega

/-- Non-vacuity: the 3-cycle `a -> b -> c -> a` satisfies the hypotheses, and in/out-degrees are 1. -/
example : ∀ v : Fin 3, ((({(0, 1), (1, 2), (2, 0)} : Finset (Fin 3 × Fin 3)).filter (fun l => l.2 = v)).card = 1 ∧
    (({(0, 1), (1, 2), (2, 0)} : Finset (Fin 3 × Fin 3)).filter (fun l => l.1 = v)).card = 1) := by
  decide

end Erdos634.BeesonFan5

#print axioms Erdos634.BeesonFan5.degree_balance
#print axioms Erdos634.BeesonFan5.lemma72_ii_of_i
