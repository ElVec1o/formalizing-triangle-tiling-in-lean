import Mathlib
import Erdos634.Draft.LaczFormalThm21Final
import Erdos634.Draft.LaczFormalBZL7a
import Erdos634.Draft.LaczFormalIIcGenWitK

/-!
# Wk24L63Print: Laczkovich, DCG 48 (2012), Lemmas 6.1 and 6.3 in the printed form (Section 6 = Case II), with a witness (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (DCG 48 (2012), Lemmas 6.1, 6.3, Theorem 2.1), Beeson, Beeson-Zhang.

CORRECTION TO THE WORKLIST 2026-11-22 (row A-Lem4.2 to 4.8, 6.1-6.3): the row said the Lean statements of Lemmas 6.1-6.3 are "for a SUBCASE (gamma < pi/2, gamma != pi/3)" while the
print is "for all gamma", and asked for all-gamma wrappers.  That was a misreading of the print.  Section 6 of the paper is headed "6 Case II: gamma < pi/2, gamma != pi/3" (the `!=` is
lost in the plain-text extract: `internal working notes`, line 1178; the list of cases at line 1043 reads "gamma > pi/2, gamma != 2pi/3; gamma < pi/2,
gamma != pi/3; gamma = 2pi/3; gamma = pi/3; gamma = pi/2").  Subcase IIc (6.3 of the paper's numbering) is "a and b are commensurable and c is not a rational multiple of a", and Lemmas 6.1-6.3 are
stated inside it.  So `gamma < pi/2`, `gamma != pi/3` are the printed context, not an extra restriction, and no all-gamma wrapper exists to be written (an all-gamma version of Lemma 6.3 is FALSE:
the right triangle (1, 2, sqrt 5) tiles the 1 x 2 rectangle, `gamma = pi/2`, `a, b` commensurable, `c` not a rational multiple of `a`, every angle equals `alpha + beta`, and (v), (vi), (vii) all fail; this counterexample is a HAND argument, not formalized here).
What the Lean statements still differ in, exactly:
* Lemma 6.1: `RG12L61Final.lemma61` IS the printed statement in its context (conclusion written `angle j = pi - gamma`); `lemma61_print` below restates it with `alpha + beta`.
* Lemma 6.3: `IIcG11g.lemma63_full` carries the hypothesis block of the proof (corner counts `hcor`, exceptional-point data `W`, `kiteB = empty`, `AngGen`), not the printed hypotheses.
  `lemma63_print` below derives the printed statement from the unconditional Theorem 2.1 for Case IIc (`RG.iic_claim_unconditional`, which covers `alpha = beta` too) by excluding the other conclusions
  of Theorem 2.1 with the hypotheses (`P = N`, `gamma < pi/2`, `gamma != pi/3`, `Comm a b`, `not Comm a c`).  The route differs from the print (the print proves 6.3 on the way to Theorem 2.1; here Theorem 2.1 comes first).
* Lemma 6.2 (`IIcNoKites`) is stated for generic angles only; the printed `alpha = beta` clause ("each kite is a parallelogram") is not formalized.  Lemmas 4.2-4.7 and the classification half of 4.8 are not changed by this leaf.

* `lemma61_print`: Concl1 or every angle of the polygon equals `alpha + beta` (Case II hypotheses, regular tiling).
* `lemma63_print`: `P = N` (every angle of the polygon equals `alpha + beta`) gives (v), (vi) or (vii) (`Concl5 \\/ Concl6 \\/ Concl7`), for every regular tiling in Case IIc.
* `lemma63_nonvacuous`: all hypotheses hold on the 204-tile octagon of `GenWit` (the paper's type (v) example); the conclusion is its `Concl5`.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement Erdos634.Draft.LaczFormal.Thm21
  Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.GenWit

namespace Erdos634.Draft.Wk24L63Print

theorem sum_angles {N : ℕ} (C : CongruentRegionDissection N) :
    angleAt C.model 0 + angleAt C.model 1 + angleAt C.model 2 = Real.pi :=
  Erdos634.Draft.LaczFormal.angleAt_sum C.model

/-- **Printed Laczkovich Lemma 6.1** (in Case II: `gamma < pi/2`, `gamma != pi/3`; subcase IIc: `a, b` commensurable, `c` not a rational multiple of `a`):
either (i) of Theorem 2.1 holds, or every angle of the polygon equals `alpha + beta`. -/
theorem lemma61_print {N M : ℕ} [NeZero M] (T : PolyTiling N M) (hreg : RegularPQ T.C)
    (h1 : angleAt T.C.model 2 < Real.pi / 2) (h3 : angleAt T.C.model 2 ≠ Real.pi / 3)
    (hab : Comm (slen T.C 0) (slen T.C 1)) (hac : ¬ Comm (slen T.C 0) (slen T.C 2)) :
    Concl1 T.C T.P ∨ ∀ j : Fin M, T.P.angle j = angleAt T.C.model 0 + angleAt T.C.model 1 := by
  have hs := sum_angles T.C
  rcases lemma61 T hreg h1 h3 hab hac with h | h
  · exact Or.inl h
  · exact Or.inr (fun j => by rw [h j]; linarith)

/-- **Printed Laczkovich Lemma 6.3** (Case II, subcase IIc): `P = N`, that is each angle of the polygon equals `alpha + beta`; then one of (v), (vi), (vii) of Theorem 2.1 holds. -/
theorem lemma63_print {N M : ℕ} [NeZero M] (T : PolyTiling N M) (hreg : RegularPQ T.C)
    (h1 : angleAt T.C.model 2 < Real.pi / 2) (h3 : angleAt T.C.model 2 ≠ Real.pi / 3)
    (hab : Comm (slen T.C 0) (slen T.C 1)) (hac : ¬ Comm (slen T.C 0) (slen T.C 2))
    (hP : ∀ j : Fin M, T.P.angle j = angleAt T.C.model 0 + angleAt T.C.model 1) :
    Concl5 T.C T.P ∨ Concl6 T.C T.P ∨ Concl7 T.C T.P := by
  have hs := sum_angles T.C
  have hpi := Real.pi_pos
  have hP' : ∀ j : Fin M, T.P.angle j = Real.pi - angleAt T.C.model 2 := fun j => by rw [hP j]; linarith
  rcases iic_claim_unconditional N M T hreg ⟨h1, h3, hab, hac⟩ with
    c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9
  · exfalso
    obtain ⟨-, ⟨i, hi⟩, -⟩ := c1
    have := hP' i
    rw [hi] at this
    linarith
  · exfalso
    obtain ⟨-, ⟨i, j, -, hk, -⟩, -⟩ := c2
    have h3le := T.P.three_le
    obtain ⟨k, hki, hkj⟩ : ∃ k : Fin M, k ≠ i ∧ k ≠ j := by
      by_contra hcon
      push Not at hcon
      have hsub : (Finset.univ : Finset (Fin M)) ⊆ {i, j} := by
        intro k _
        by_cases hki : k = i
        · simp [hki]
        · simp [hcon k hki]
      have := Finset.card_le_card hsub
      have h2 : ({i, j} : Finset (Fin M)).card ≤ 2 := Finset.card_le_two
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    have := hP' k
    rw [hk k hki hkj] at this
    linarith
  · exfalso
    obtain ⟨-, -, hsc⟩ := c3
    exact hac (comm_sides_of_sinComm T.C hsc).2
  · exfalso
    obtain ⟨-, -, hg, -⟩ := c4
    rcases hg with hg | hg
    · exact h3 hg
    · linarith
  · exact Or.inl c5
  · exact Or.inr (Or.inl c6)
  · exact Or.inr (Or.inr c7)
  · exfalso
    obtain ⟨-, -, -, -, -, hg⟩ := c8
    linarith
  · exfalso
    obtain ⟨-, -, -, hg, -⟩ := c9
    exact h3 hg

/-- every hypothesis of `lemma61_print` and `lemma63_print` holds on the 204-tile octagon (the paper's type (v) example), and the conclusion obtained is `Concl5`. -/
theorem lemma63_nonvacuous : ∃ T : PolyTiling 204 8, RegularPQ T.C ∧ angleAt T.C.model 2 < Real.pi / 2 ∧ angleAt T.C.model 2 ≠ Real.pi / 3 ∧
    Comm (slen T.C 0) (slen T.C 1) ∧ ¬ Comm (slen T.C 0) (slen T.C 2) ∧
    (∀ j : Fin 8, T.P.angle j = angleAt T.C.model 0 + angleAt T.C.model 1) ∧
    (Concl5 T.C T.P ∨ Concl6 T.C T.P ∨ Concl7 T.C T.P) := by
  obtain ⟨h1, h3, hab, hac⟩ := genTiling_excluded4
  obtain ⟨k, -, -, -, hP, -⟩ := genDiss_concl5
  exact ⟨genTiling, genTiling_regular, h1, h3, hab, hac, hP, lemma63_print genTiling genTiling_regular h1 h3 hab hac hP⟩

end Erdos634.Draft.Wk24L63Print

#print axioms Erdos634.Draft.Wk24L63Print.lemma61_print
#print axioms Erdos634.Draft.Wk24L63Print.lemma63_print
#print axioms Erdos634.Draft.Wk24L63Print.lemma63_nonvacuous
