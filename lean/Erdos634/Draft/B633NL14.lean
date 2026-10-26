import Mathlib
import Erdos634.Draft.B633NL1

/-!
# B633NL14: printed Proposition 16 WITH its tie `A = 2 alpha` (re-audit 2026-10-26, gap R3; audit internal audit N1)

NOTE, UNAUDITED.  Credit: Beeson, Laczkovich, Zhang (Prop 16); Laczkovich (DM 140 Thm 4.1); Beeson-Rosu, Bonfioli, Paliy, Herdt.
`B633NL9.prop16` states `sin (A/4) in Q` and `[A,B,C].Perm [2 alpha, beta, alpha + beta]` but not the printed tie `A = 2 alpha`
(`sin (A/4) = sin (alpha/2)`).  The tie is PROVED inside `B633NL1.prop13` (the intermediate `hA` of `prop16_angles`) but is not exported
there.  `prop16_tie` repeats the preamble of `prop13` verbatim and exports it as one more conjunct; hypotheses and the other conjuncts are those
of `B633NL9.prop16`.  (New file, so that no dependent of B633NL1 / B633NL9 is rebuilt.)
-/

open Real Erdos634.Geometry
open Erdos634.Draft.BeesonOther633A Erdos634.Draft.BeesonOther633B Erdos634.Draft.BeesonOther633C Erdos634.Draft.BeesonOther633F
  Erdos634.Draft.BeesonOther633I Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal Erdos634.Draft.B633NL1

namespace Erdos634.Draft.B633NL14

variable {N : ℕ}

/-- printed Prop 16 with the tie `A = 2 alpha` -/
theorem prop16_tie (D : CongruentDissection N)
    (hniso : ∀ i j, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j) (hnr : ¬ SimilarTM D)
    (A B C : ℝ) (hP : [A, B, C].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2]) (hC : C = A / 2 + B) :
    (∃ q : ℚ, sin (A / 4) = q) ∧ ∃ α β : ℝ, 3 * α + 2 * β = π ∧ TileAngles D α β (2 * α + β) ∧
      [A, B, C].Perm [2 * α, β, α + β] ∧ A = 2 * α := by
  have hpi := pi_pos
  have hnr' : ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := by
    intro h
    obtain ⟨σ, hσ⟩ := perm_equiv (a := D.target.angleAt) (b := D.model.angleAt) h
    exact hnr (Erdos634.Draft.W1L1.similar_of_angles D σ (fun k => (hσ k).symm))
  rcases thm11 (Erdos634.Draft.LaczFormal4.toSimRD D.toRegion) D.target rfl hniso
      (fun hall => thm5_bridge D hniso hall) with h | ⟨α, β, hirr, hinc, sh, hp⟩
  · exact absurd h hnr'
  have hp : [α, β, π - α - β].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := hp
  have mem : ∀ x ∈ [α, β, π - α - β], 0 < x := by
    intro x hx
    have := hp.subset hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with h | h | h <;> rw [h] <;> exact Erdos634.MarchFlank.cornerAngle_pos D.model _
  have hα : 0 < α := mem α (by simp)
  have hβ : 0 < β := mem β (by simp)
  have hγ : 0 < π - α - β := mem _ (by simp)
  have hrelAny : 3 * α + 2 * β = π ∨ 3 * α + 3 * β = π := by
    rcases sh with ⟨hr, -⟩ | ⟨hr, -⟩
    exacts [Or.inl hr, Or.inr hr]
  have hR : α ≠ π / 2 ∧ β ≠ π / 2 ∧ π - α - β ≠ π / 2 := by
    rcases hrelAny with hr | hr
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> linarith
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> linarith
  have hComm := comm_of_zhang D α β hp hirr hnr' hR
  have tile : TileAngles D α β (π - α - β) := by
    obtain ⟨σ, hσ⟩ := perm_equiv (a := ![α, β, π - α - β]) (b := D.model.angleAt) (by simpa using hp)
    exact ⟨σ, by simpa using (hσ 0).symm, by simpa using (hσ 1).symm, by simpa using (hσ 2).symm⟩
  have hsum : A + B + C = π := by
    have := hP.sum_eq
    simp only [List.sum_cons, List.sum_nil, add_zero] at this
    linarith [Erdos634.Draft.LaczFormal.angleAt_sum D.target]
  have sh' : Thm11Shapes α β [A, B, C] := shapes_perm hP sh
  have sh3 : Thm11Shapes α β [A, B, A / 2 + B] := by rw [← hC]; exact sh'
  obtain ⟨hrel, hA, hBβ⟩ := prop16_angles hinc sh3
  refine ⟨?_, α, β, hrel, tile.cast rfl rfl (by linarith), ?_, hA⟩
  · rw [show A / 4 = α / 2 by linarith]; exact sin_half_rat hα hβ hγ hrel hComm
  · have e : [A, B, C] = [2 * α, β, α + β] := by rw [hC, hA, hBβ, show 2 * α / 2 + β = α + β by ring]
    rw [e]

end Erdos634.Draft.B633NL14

#print axioms Erdos634.Draft.B633NL14.prop16_tie
