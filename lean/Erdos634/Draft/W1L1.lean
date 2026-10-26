import Mathlib
import Erdos634.Draft.BRPFF
import Erdos634.Draft.LaczFormal9i
import Erdos634.Draft.LaczFormalL56Final
import Erdos634.Draft.LaczFormalClassifyAll

/-!
# W1L1: printed Theorems 4 and 7 (commensurable half) of Beeson-Rosu, UNRESTRICTED (every `N`, no primality), from the Lean classification of Laczkovich DM 140 Thm 5.3

NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995), Thms 5.1, 5.3), Michael Beeson and Rosu (arXiv 2607.23453 v3, Thms 4 and 7), Beeson-Zhang, Bonfioli, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

The cited inputs `BRPFF.CitedThm4`, `CitedThm7c` carry the hypotheses `N prime`, `N = 3 (mod 4)`, `N > 3`.  Here they are stated and proved WITHOUT them, for every `CongruentDissection N`
(any `N`, reflections allowed, not edge to edge).  The proofs are bridges from existing Lean theorems:
`Laczkovich9.thm53_c_scalene` / `thm53_c_right_isosceles` (Thm 5.3, c(T) = 1 clauses, any `N`) and `LaczFormal.table3_full` (Table 3, commensurable half), which sit on `classify_rational`
(Thm 5.1 for all denominators).  The earlier gap table `LACZ_CITED.md` (2026-10-26) listed "smooth n >= 160" and "three equilateral-target shapes" as missing; those concern the OLD `classify_commensurable`
route (`Covered n`), not `classify_rational`, which is total.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal Erdos634.Draft.BRPFF

namespace Erdos634.Draft.W1L1

/-- **Printed Theorem 4, unrestricted.**  `T` has commensurable angles and is tiled by `R`; if `T` is not isosceles (hence not equilateral), or is an isosceles right triangle, the tiling is a reptiling. -/
def W1Thm4 : Prop := ∀ (N : ℕ) (D : CongruentDissection N), CommAngles D.target →
  (¬ IsoT D ∨ (IsoT D ∧ ∃ k, D.target.angleAt k = Real.pi / 2)) → SimilarTM D

/-- **Printed Theorem 7, commensurable half, unrestricted.**  `T` isosceles, non-equilateral, tile with commensurable angles: reptiling, or `gamma = pi/2` and `T = (beta, beta, 2 alpha)`. -/
def W1Thm7c : Prop := ∀ (N : ℕ) (D : CongruentDissection N), IsoT D → ¬ Equilateral D → CommAngles D.model →
  SimilarTM D ∨ ∃ α β : ℝ, TileAngles D α β (Real.pi / 2) ∧ TgtAngles D β β (2 * α)

theorem similar_of_angles {N : ℕ} (D : CongruentDissection N) (σ : Equiv.Perm (Fin 3))
    (h : ∀ k, D.model.angleAt (σ k) = D.target.angleAt k) : SimilarTM D :=
  similar_of_same_angles D (x := D.target.angleAt 0) (y := D.target.angleAt 1) (z := D.target.angleAt 2)
    ⟨σ, h 0, h 1, h 2⟩ ⟨Equiv.refl _, rfl, rfl, rfl⟩

/-- an isosceles target with a right angle has angles `(pi/4, pi/4, pi/2)` -/
theorem tgt_right_iso {N : ℕ} (D : CongruentDissection N) (hiso : IsoT D) (k : Fin 3)
    (hk : D.target.angleAt k = Real.pi / 2) : TgtAngles D (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) := by
  obtain ⟨i, j, hij, he⟩ := hiso
  have h2 := Erdos634.Draft.LaczFormal.tgt_of_two D i j hij _ rfl he.symm
  obtain ⟨σ, h0, h1, h2'⟩ := h2
  obtain ⟨m, rfl⟩ := σ.surjective k
  have p2 : 0 < D.target.angleAt (σ 2) := Erdos634.MarchFlank.cornerAngle_pos D.target (σ 2)
  fin_cases m
  · exfalso; simp at hk; rw [h0] at hk; rw [h2'] at p2; linarith
  · exfalso; simp at hk; rw [h1] at hk; rw [h2'] at p2; linarith
  · simp at hk
    refine ⟨σ, ?_, ?_, ?_⟩
    · rw [h0]; linarith
    · rw [h1]; linarith
    · rw [hk]

theorem w1_thm4 : W1Thm4 := by
  intro N D hc hcase
  have hne : ¬ Equilateral D := by
    intro hE
    rcases hcase with h | ⟨-, k, hk⟩
    · exact h ⟨0, 1, by decide, (hE 0).trans (hE 1).symm⟩
    · have := hE k; rw [hk] at this; linarith [Real.pi_pos]
  rcases hcase with hni | ⟨hiso, k, hk⟩
  · have hs : ∀ i j : Fin 3, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j :=
      fun i j hij h => hni ⟨i, j, hij, h⟩
    obtain ⟨σ, hσ⟩ := Erdos634.Laczkovich9.thm53_c_scalene D hne hc hs
    exact similar_of_angles D σ hσ
  · have hT := tgt_right_iso D hiso k hk
    exact similar_of_same_angles D (Erdos634.Laczkovich9.thm53_c_right_isosceles D hc hT) hT

theorem w1_thm7c : W1Thm7c := by
  intro N D hiso hne hcm
  exact (table3_full D hiso hne).2 (fun k hk => by
    obtain ⟨q, hq⟩ := (commAngles_iff _).1 hcm k
    exact hk ⟨q, hq⟩)

/-- the prime-restricted inputs of the chain are special cases -/
theorem citedThm4_of_w1 (h : W1Thm4) : CitedThm4 := fun N D _ _ _ hc hcase => h N D hc hcase
theorem citedThm7c_of_w1 (h : W1Thm7c) : CitedThm7c := fun N D _ _ _ hiso hne hcm => h N D hiso hne hcm

end Erdos634.Draft.W1L1

#print axioms Erdos634.Draft.W1L1.w1_thm4
#print axioms Erdos634.Draft.W1L1.w1_thm7c
