import Mathlib
import Erdos634.Draft.Wk77F

/-!
# Wk86D: closing task C6 of the audit internal notes: DCG 48 Lemma 6.2, clause 1, for EVERY admissible labelling (2026-11-28)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 6.2), Beeson, Beeson-Zhang.

In subcase IIc with `alpha != beta` the three tile angles are pairwise distinct, so the vertex correspondence `idx` is
determined by the angles.  Hence clause 1 of `Wk77F.lemma62_printed` ("there exists `idx` with `CaseC` and no kite") gives:
for ALL `idx` with `CaseC` there is no kite (`lemma62_alpha_ne_beta_all`).  `lemma62_printed_all` states both clauses in the
`for all` form; clause 1 also records that a labelling exists, so it is not empty.
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21
  Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG
namespace Wk86D

theorem inj3 (f : Fin 3 → ℝ) (a : f 0 ≠ f 1) (b : f 0 ≠ f 2) (c : f 1 ≠ f 2) : Function.Injective f := by
  intro x y h
  fin_cases x <;> fin_cases y <;> first
    | rfl
    | exact absurd h a | exact absurd h.symm a | exact absurd h b | exact absurd h.symm b
    | exact absurd h c | exact absurd h.symm c

/-- The three tile angles are pairwise distinct in subcase IIc with `alpha != beta`. -/
theorem angles_injective {N : ℕ} (C : CongruentRegionDissection N) (hab : Comm (slen C 0) (slen C 1))
    (hac : ¬ Comm (slen C 0) (slen C 2)) (hαβ : angleAt C.model 0 ≠ angleAt C.model 1) :
    Function.Injective (fun l : Fin 3 => angleAt C.model l) := by
  have e00 : (0 : Fin 3) + 1 = 1 := by decide
  have e01 : (0 : Fin 3) + 2 = 2 := by decide
  have e10 : (1 : Fin 3) + 1 = 2 := by decide
  have e11 : (1 : Fin 3) + 2 = 0 := by decide
  have e20 : (2 : Fin 3) + 1 = 0 := by decide
  have e21 : (2 : Fin 3) + 2 = 1 := by decide
  have s0 : slen C 0 = dist (C.model.pts 1) (C.model.pts 2) := by unfold slen; rw [e00, e01]
  have s1 : slen C 1 = dist (C.model.pts 2) (C.model.pts 0) := by unfold slen; rw [e10, e11]
  have s2 : slen C 2 = dist (C.model.pts 0) (C.model.pts 1) := by unfold slen; rw [e20, e21]
  have h02 : angleAt C.model 0 ≠ angleAt C.model 2 := by
    intro h
    have hd := model_dist_of_angles C.model 1 2 1 0 (by decide) (by decide) rfl h.symm
    apply hac
    refine ⟨1, 1, one_pos, one_pos, ?_⟩
    rw [s0, s2, hd, dist_comm]
  have h12 : angleAt C.model 1 ≠ angleAt C.model 2 := by
    intro h
    have hd := model_dist_of_angles C.model 0 2 0 1 (by decide) (by decide) rfl h.symm
    have e : slen C 1 = slen C 2 := by rw [s1, s2, dist_comm]; exact hd
    apply hac
    rw [← e]; exact hab
  exact inj3 _ hαβ h02 h12

/-- **C6.** Clause 1 of printed Lemma 6.2 for EVERY labelling with `CaseC`. -/
theorem lemma62_alpha_ne_beta_all {N M : ℕ} [NeZero M] (T : PolyTiling N M) (hreg : RegularPQ T.C)
    (h1 : angleAt T.C.model 2 < Real.pi / 2) (h3 : angleAt T.C.model 2 ≠ Real.pi / 3)
    (hab : Comm (slen T.C 0) (slen T.C 1)) (hac : ¬ Comm (slen T.C 0) (slen T.C 2))
    (hP : ∀ j : Fin M, T.P.angle j = angleAt T.C.model 0 + angleAt T.C.model 1)
    (hαβ : angleAt T.C.model 0 ≠ angleAt T.C.model 1) :
    (∃ idx : Fin N → Equiv.Perm (Fin 3), CaseC T.C idx) ∧
      ∀ idx : Fin N → Equiv.Perm (Fin 3), CaseC T.C idx → ∀ X Y : Plane, ¬ GKite T.C idx X Y := by
  obtain ⟨idx0, h0, hk⟩ := (Wk77F.lemma62_printed T hreg h1 h3 hab hac hP).1 hαβ
  refine ⟨⟨idx0, h0⟩, fun idx hC X Y => ?_⟩
  have e : idx = idx0 := by
    funext i
    refine Equiv.ext fun v => ?_
    apply angles_injective T.C hab hac hαβ
    exact (hC.hidxA i v).trans (h0.hidxA i v).symm
  rw [e]; exact hk X Y

/-- Both clauses of printed Lemma 6.2 in the `for all labellings` form. -/
theorem lemma62_printed_all {N M : ℕ} [NeZero M] (T : PolyTiling N M) (hreg : RegularPQ T.C)
    (h1 : angleAt T.C.model 2 < Real.pi / 2) (h3 : angleAt T.C.model 2 ≠ Real.pi / 3)
    (hab : Comm (slen T.C 0) (slen T.C 1)) (hac : ¬ Comm (slen T.C 0) (slen T.C 2))
    (hP : ∀ j : Fin M, T.P.angle j = angleAt T.C.model 0 + angleAt T.C.model 1) :
    (angleAt T.C.model 0 ≠ angleAt T.C.model 1 →
      (∃ idx : Fin N → Equiv.Perm (Fin 3), CaseC T.C idx) ∧
        ∀ idx : Fin N → Equiv.Perm (Fin 3), CaseC T.C idx → ∀ X Y : Plane, ¬ GKite T.C idx X Y) ∧
    (angleAt T.C.model 0 = angleAt T.C.model 1 →
      ∀ idx : Fin N → Equiv.Perm (Fin 3), CaseC T.C idx → ∀ X Y : Plane, GKite T.C idx X Y →
        ∃ (i j : Fin N) (A B : Plane), i ≠ j ∧ Set.range (T.C.tile i).pts = {X, Y, A} ∧
          Set.range (T.C.tile j).pts = {X, Y, B} ∧ X + Y = A + B ∧ ¬ Collinear ℝ ({X, Y, A} : Set Plane)) :=
  ⟨fun hne => lemma62_alpha_ne_beta_all T hreg h1 h3 hab hac hP hne,
    (Wk77F.lemma62_printed T hreg h1 h3 hab hac hP).2⟩

/-- Witness for clause 1 in the `for all` form (the 204-tile octagon of `Wk29L62Final.lemma62_printed_witness`). -/
theorem lemma62_all_witness : ∃ T : PolyTiling 204 8, (RegularPQ T.C ∧ angleAt T.C.model 2 < Real.pi / 2 ∧
    angleAt T.C.model 2 ≠ Real.pi / 3 ∧ Comm (slen T.C 0) (slen T.C 1) ∧ ¬ Comm (slen T.C 0) (slen T.C 2) ∧
    (∀ j : Fin 8, T.P.angle j = angleAt T.C.model 0 + angleAt T.C.model 1) ∧
    angleAt T.C.model 0 ≠ angleAt T.C.model 1) ∧
    (∃ idx : Fin 204 → Equiv.Perm (Fin 3), CaseC T.C idx) ∧
    ∀ idx : Fin 204 → Equiv.Perm (Fin 3), CaseC T.C idx → ∀ X Y : Plane, ¬ GKite T.C idx X Y := by
  obtain ⟨T, hreg, h1, h3, hab, hac, hP, hne, -⟩ := Erdos634.Draft.Wk29L62Final.lemma62_printed_witness
  exact ⟨T, ⟨hreg, h1, h3, hab, hac, hP, hne⟩, lemma62_alpha_ne_beta_all T hreg h1 h3 hab hac hP hne⟩

end Wk86D
end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.Wk86D.lemma62_alpha_ne_beta_all
#print axioms Erdos634.Draft.LaczFormal.RG.Wk86D.lemma62_printed_all
#print axioms Erdos634.Draft.LaczFormal.RG.Wk86D.lemma62_all_witness
