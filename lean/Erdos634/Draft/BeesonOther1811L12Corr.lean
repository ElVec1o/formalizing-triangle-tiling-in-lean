import Mathlib
import Erdos634.Draft.BeesonOther1811D

/-!
# Beeson 1811.09723 (v5), Lemmas 12 and 13: corrected GENERAL statements under explicit readings

NOTE, UNAUDITED.  Credit: Michael Beeson (1811.09723, Lemmas 12-13), Herdt (the equilateral 1440-tiling), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

What the audit supports (and nothing stronger): the printed statement "exactly three tiles touch two different sides" (gamma = pi/3) is
READING-DEPENDENT.  Under the reading used in `BeesonOther1811D.joins` (a tile has distinct vertices `u, v`, `u` on a side `s` and off `s'`,
`v` on `s'` and off `s`) there are 6 such tiles in Herdt's 1440-tiling (`joinCount_1440`), so "exactly three" fails under that reading; under the
reading "corner tiles only" the count 3 is what Beeson's proof delivers.  We do NOT claim a refutation of Lemma 12.

* `lemma12_corrected_count`: ABSTRACT combinatorial form of what the proof delivers.  Hypotheses (H1) the three corner tiles are distinct join tiles,
  (H2) every join tile is attached to one corner (`e`: its joining edge is that corner's c-edge, which is what the printed proof shows), (H3) at most two
  tiles carry a given joining edge (one on each side of it).  Then `3 <= |J| <= 6`.  (H2) is the geometric content of the printed proof and (H3) is
  interior-disjointness of tiles; BOTH ARE HYPOTHESES HERE, not proved from a dissection model (blocker recorded in internal working notes/NOTES.md).
  `lemma12_count_eq_three_iff`: `|J| = 3` iff there is no tile across a corner tile's c-edge.  `lemma12_count_witness`: a model satisfying H1-H3 with `|J| = 6`.
  `joinCount_1440_range`: the real instance (Herdt, `joinCount = 6`) lies in the corrected range `3..6` and is not `3`.
* `lemma13_general`: the inclusion-exclusion of Lemma 13 as a theorem about finite sets.  `S i` (`i < 3`) = tiles with an edge or vertex on side `i`
  (`|S i| >= 2k-1`), `O` = tiles lying in two of the `S i`, `|O| <= 6` (the corner tiles and the tiles across their c-edges, by Lemma 12 corrected),
  and no tile lies in all three.  Conclusion `6k <= N + 9` (the printed `6k <= N + 6` does not follow).  `lemma13_witness_sharp`: a configuration with
  `k = 5`, `N = 21` satisfying every hypothesis, where `6k = 30 = N + 9 > N + 6`, so the printed inequality is NOT a consequence of the hypotheses.
-/

namespace Erdos634.Draft.BeesonOther1811L12Corr

open Finset

theorem lemma12_corrected_count {τ : Type*} [DecidableEq τ] (J : Finset τ) (c : Fin 3 → τ) (e : τ → Fin 3)
    (hcJ : ∀ i, c i ∈ J) (hcinj : Function.Injective c) (hce : ∀ i, e (c i) = i)
    (hfib : ∀ i, (J.filter (fun x => e x = i)).card ≤ 2) :
    3 ≤ J.card ∧ J.card ≤ 6 := by
  constructor
  · have hsub : (Finset.univ.image c) ⊆ J := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact hcJ i
    have h3 : (Finset.univ.image c).card = 3 := by
      rw [Finset.card_image_of_injective _ hcinj]; simp
    have := Finset.card_le_card hsub
    omega
  · have h := Finset.card_eq_sum_card_fiberwise (f := e) (s := J) (t := Finset.univ) (fun x _ => Finset.mem_univ _)
    rw [h]
    calc ∑ i : Fin 3, (J.filter (fun x => e x = i)).card ≤ ∑ _i : Fin 3, 2 := Finset.sum_le_sum (fun i _ => hfib i)
      _ = 6 := by simp

theorem lemma12_count_eq_three_iff {τ : Type*} [DecidableEq τ] (J : Finset τ) (c : Fin 3 → τ) (e : τ → Fin 3)
    (hcJ : ∀ i, c i ∈ J) (hcinj : Function.Injective c) :
    J.card = 3 ↔ J = Finset.univ.image c := by
  have hsub : (Finset.univ.image c) ⊆ J := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hcJ i
  have h3 : (Finset.univ.image c).card = 3 := by
    rw [Finset.card_image_of_injective _ hcinj]; simp
  constructor
  · intro h
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  · intro h; rw [h, h3]

/-- Witness for the hypotheses of `lemma12_corrected_count` with `|J| = 6` (corner tile and the tile across its c-edge, at each of 3 corners). -/
theorem lemma12_count_witness :
    ∃ (J : Finset (Fin 6)) (c : Fin 3 → Fin 6) (e : Fin 6 → Fin 3),
      (∀ i, c i ∈ J) ∧ Function.Injective c ∧ (∀ i, e (c i) = i) ∧
      (∀ i, (J.filter (fun x => e x = i)).card ≤ 2) ∧ J.card = 6 :=
  ⟨Finset.univ, ![0, 2, 4], fun x => ⟨x.val / 2, by omega⟩, by decide, by decide, by decide, by decide, by decide⟩

/-- Witness with `|J| = 3` (no tile across any c-edge): the printed "exactly three" reading is consistent with the hypotheses too. -/
theorem lemma12_count_witness3 :
    ∃ (J : Finset (Fin 3)) (c : Fin 3 → Fin 3) (e : Fin 3 → Fin 3),
      (∀ i, c i ∈ J) ∧ Function.Injective c ∧ (∀ i, e (c i) = i) ∧
      (∀ i, (J.filter (fun x => e x = i)).card ≤ 2) ∧ J.card = 3 :=
  ⟨Finset.univ, id, id, by decide, by decide, by decide, by decide, by decide⟩

/-- The real instance (Herdt's 1440-tiling, reading of `BeesonOther1811D.joins`): the count lies in the corrected range `3..6` and is not `3`. -/
theorem joinCount_1440_range :
    3 ≤ Erdos634.Draft.BeesonOther1811D.joinCount Erdos634.Draft.G3CEqui60n1440.cert ∧
    Erdos634.Draft.BeesonOther1811D.joinCount Erdos634.Draft.G3CEqui60n1440.cert ≤ 6 ∧
    Erdos634.Draft.BeesonOther1811D.joinCount Erdos634.Draft.G3CEqui60n1440.cert ≠ 3 := by
  rw [Erdos634.Draft.BeesonOther1811D.joinCount_1440]; decide

theorem lemma13_general {τ : Type*} [DecidableEq τ] {k : ℕ} (T : Finset τ) (S : Fin 3 → Finset τ)
    (hS : ∀ i, S i ⊆ T) (hk : ∀ i, 2 * k - 1 ≤ (S i).card) (O : Finset τ)
    (hO : ∀ x i j, i ≠ j → x ∈ S i → x ∈ S j → x ∈ O) (hO6 : O.card ≤ 6)
    (hno3 : ∀ x, ¬ (x ∈ S 0 ∧ x ∈ S 1 ∧ x ∈ S 2)) (hk1 : 1 ≤ k) :
    6 * k ≤ T.card + 9 := by
  have hU : (S 0 ∪ S 1 ∪ S 2) ⊆ T := by
    intro x hx
    simp only [Finset.mem_union] at hx
    rcases hx with (hx | hx) | hx
    · exact hS 0 hx
    · exact hS 1 hx
    · exact hS 2 hx
  have e1 := Finset.card_union_add_card_inter (S 0) (S 1)
  have e2 := Finset.card_union_add_card_inter (S 0 ∪ S 1) (S 2)
  have hdisj : Disjoint (S 0 ∩ S 1) ((S 0 ∪ S 1) ∩ S 2) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_inter, Finset.mem_union] at hx1 hx2
    rcases hx2 with ⟨h | h, h2⟩
    · exact hno3 x ⟨hx1.1, hx1.2, h2⟩
    · exact hno3 x ⟨hx1.1, hx1.2, h2⟩
  have hsubO : (S 0 ∩ S 1) ∪ ((S 0 ∪ S 1) ∩ S 2) ⊆ O := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_inter] at hx
    rcases hx with ⟨h0, h1⟩ | ⟨h | h, h2⟩
    · exact hO x 0 1 (by decide) h0 h1
    · exact hO x 0 2 (by decide) h h2
    · exact hO x 1 2 (by decide) h h2
  have hc := Finset.card_le_card hsubO
  rw [Finset.card_union_of_disjoint hdisj] at hc
  have hcT := Finset.card_le_card hU
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  omega

/-- Witness (sharp): `k = 5`, `N = 21`; `S i` has `9 = 2k-1` tiles, `O` has 6 tiles each in exactly two of the `S i`.  Here `6k = 30 = N + 9`, so the printed
`6k <= N + 6` fails for a configuration that satisfies every hypothesis of `lemma13_general`. -/
theorem lemma13_witness_sharp :
    ∃ (S : Fin 3 → Finset (Fin 21)) (O : Finset (Fin 21)),
      (∀ i, 2 * 5 - 1 ≤ (S i).card) ∧ (∀ x i j, i ≠ j → x ∈ S i → x ∈ S j → x ∈ O) ∧ O.card ≤ 6 ∧
      (∀ x, ¬ (x ∈ S 0 ∧ x ∈ S 1 ∧ x ∈ S 2)) ∧ ¬ (6 * 5 ≤ (Finset.univ : Finset (Fin 21)).card + 6) := by
  refine ⟨![{0,1,2,3,4,15,16,17,18}, {5,6,7,8,9,15,16,19,20}, {10,11,12,13,14,17,18,19,20}],
    {15,16,17,18,19,20}, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

#print axioms lemma12_corrected_count
#print axioms lemma12_count_eq_three_iff
#print axioms lemma12_count_witness
#print axioms lemma12_count_witness3
#print axioms joinCount_1440_range
#print axioms lemma13_general
#print axioms lemma13_witness_sharp

end Erdos634.Draft.BeesonOther1811L12Corr
