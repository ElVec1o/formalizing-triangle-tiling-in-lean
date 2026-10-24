import Erdos634.Draft.BeesonL81B

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP 2b: the maximal run of `Pr` (= `c`) edges along a wall (`max_run`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 (i)), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`max_run` : for a segment `[X, Y]` and a predicate `Pr` on edges, there is `R ∈ [X, Y]` such that every near-chain edge inside `[X, R]` satisfies `Pr`, and either all
near-chain edges inside `[X, Y]` satisfy `Pr` (then `R` may be taken `Y`), or a near-chain edge inside `[X, Y]`, not `Pr`, starts at `R` and extends beyond `R` (Def. 6.1 (iii) shape).
No geometry beyond the nondegeneracy of tile edges.
-/

open Erdos634.Geometry Erdos634.BeesonFan5

namespace Erdos634.Draft.BeesonL81

variable {N : ℕ}

theorem max_run (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (c0 : ℝ) {X Y : Plane} (hXY : X ≠ Y)
    (Pr : Fin N × Fin 3 → Prop) :
    ∃ R ∈ segment ℝ X Y, (∀ e ∈ D.lineChain f c0, (D.tile e.1).edge e.2 ⊆ segment ℝ X R → Pr e) ∧
      ((∀ e ∈ D.lineChain f c0, (D.tile e.1).edge e.2 ⊆ segment ℝ X Y → Pr e) ∨
       ∃ e ∈ D.lineChain f c0, (D.tile e.1).edge e.2 ⊆ segment ℝ X Y ∧ ¬ Pr e ∧ ∃ t : ℝ, 0 < t ∧
         (((D.tile e.1).pts e.2 = R ∧ (D.tile e.1).pts (e.2 + 1) = R + t • (Y - X)) ∨
          ((D.tile e.1).pts (e.2 + 1) = R ∧ (D.tile e.1).pts e.2 = R + t • (Y - X)))) := by
  classical
  set B : Finset (Fin N × Fin 3) := (D.lineChain f c0).filter
    (fun e => (D.tile e.1).edge e.2 ⊆ segment ℝ X Y ∧ ¬ Pr e) with hB
  by_cases hBe : B.Nonempty
  · have hmem : ∀ e ∈ B, e ∈ D.lineChain f c0 ∧ (D.tile e.1).edge e.2 ⊆ segment ℝ X Y ∧ ¬ Pr e :=
      fun e he => Finset.mem_filter.mp he
    obtain ⟨i, hi, R, hR, t, ht, hend, hmin⟩ := first_bad B hBe (fun e => (D.tile e.1).pts e.2)
      (fun e => (D.tile e.1).pts (e.2 + 1)) hXY
      (fun e he => (hmem e he).2.1 (left_mem_segment _ _ _)) (fun e he => (hmem e he).2.1 (right_mem_segment _ _ _))
      (fun e he h => (by decide : ∀ m : Fin 3, m ≠ m + 1) e.2 ((D.tile e.1).indep.injective h))
    refine ⟨R, hR, ?_, Or.inr ⟨i, (hmem i hi).1, (hmem i hi).2.1, (hmem i hi).2.2, t, ht, hend⟩⟩
    intro e he hsub
    by_contra hPr
    have hsubY : (D.tile e.1).edge e.2 ⊆ segment ℝ X Y :=
      hsub.trans ((convex_segment X Y).segment_subset (left_mem_segment _ _ _) hR)
    exact hmin e (Finset.mem_filter.mpr ⟨he, hsubY, hPr⟩) hsub
  · refine ⟨Y, right_mem_segment _ _ _, ?_, Or.inl ?_⟩
    · intro e he hsub
      by_contra hPr
      exact hBe ⟨e, Finset.mem_filter.mpr ⟨he, hsub, hPr⟩⟩
    · intro e he hsub
      by_contra hPr
      exact hBe ⟨e, Finset.mem_filter.mpr ⟨he, hsub, hPr⟩⟩

end Erdos634.Draft.BeesonL81

#print axioms Erdos634.Draft.BeesonL81.max_run
