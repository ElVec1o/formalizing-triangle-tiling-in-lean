import Mathlib
import Erdos634.Draft.B633NH

/-!
# B633N batch I: Theorem 3 of Beeson-Laczkovich-Zhang (Erdos 633, arXiv 2604.03609 v3), for every real dissection

SUPERSEDED (2026-10-26, audit gap G8): `E19`..`E22` are proved (`B633EG.e19`..`e22`); the unconditional Theorem 3 is `B633EG.thm3_unc`; statements below kept unchanged.

NOTE, UNAUDITED.  Credit: Michael Beeson, Miklos Laczkovich, Yan X. Zhang (Thm 3 and its printed proof from Lemma 12, Prop 13 and Props 26-31); Laczkovich (DM 140 Thm 4.1 as
`LaczFormal4.thm41_sim` through `BeesonOther633F.thm11`; Thm 5.3); Beeson (1206.2229 Thm 4 as `t10_dis`); Zhang (Thm 8 = Beeson-Zhang Thm 1.2 through
`BeesonOther633I.comm_of_zhang`); Beeson-Rosu, Roșu, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

**Theorem 3.**  Suppose a `CongruentDissection` of `T` into a square number `N` of tiles is NOT a reptiling (the target is not similar to the tile).  Then `T` is isosceles, or the angles of `T`
are `(A, B, C)` with `C = A/2 + B` and `2 sin(A/4) = M/K` with `2 K^2 - M^2` a square.

Hypotheses: the four named elliptic-curve facts `E19 E20 E21 E22` (Props 19-22), used through the non-square halves of Props 26, 27, 28, 30.  Prop 31 and the case (7) alternative are unconditional.
-/

open Real Erdos634.Geometry
open Erdos634.Draft.BeesonOther633A Erdos634.Draft.BeesonOther633B Erdos634.Draft.BeesonOther633F Erdos634.Draft.BeesonOther633G
  Erdos634.Draft.BeesonOther633I Erdos634.Draft.B633NC Erdos634.Draft.B633ND Erdos634.Draft.B633NF Erdos634.Draft.B633NG

namespace Erdos634.Draft.B633NI

variable {N : ℕ}

theorem thm3 (h19 : E19) (h20 : E20) (h21 : E21) (h22 : E22) (D : CongruentDissection N)
    (hnr : ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2]) (hsq : IsSquare N) :
    (∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) ∨
    (∃ A B C : ℝ, [A, B, C].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] ∧ C = A / 2 + B ∧
      ∃ M K : ℤ, K ≠ 0 ∧ 2 * sin (A / 4) = (M : ℝ) / K ∧ IsSquare (2 * K ^ 2 - M ^ 2)) := by
  by_cases hniso : ∀ i j, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j
  swap
  · push Not at hniso; exact Or.inl hniso
  right
  have hpi := pi_pos
  rcases thm11 (Erdos634.Draft.LaczFormal4.toSimRD D.toRegion) D.target rfl hniso
      (fun hall => thm5_bridge D hniso hall) with h | ⟨α, β, hirr, hinc, sh, hp⟩
  · exact absurd h hnr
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
  have hComm := comm_of_zhang D α β hp hirr hnr hR
  rcases sh with ⟨hrel, h | h⟩ | ⟨hrel, h | h | h | h⟩
  · -- (alpha, 2 alpha, 2 beta): Prop 27
    exfalso
    obtain ⟨⟨q1, h1⟩, ⟨q2, h2⟩⟩ := hComm
    have hsγ : 0 < sin (π - α - β) := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
    have hsa : (q1 : ℝ) * sin (π - α - β) = 1 * sin α := by rw [h1]; field_simp
    have hsb : (q2 : ℝ) * sin (π - α - β) = 1 * sin β := by rw [h2]; field_simp
    obtain ⟨s, hs⟩ := (prop9 hα hβ one_pos hrel hsa hsb).mp ⟨⟨q1, by simp⟩, ⟨q2, by simp⟩⟩
    have hα3 : α < π / 3 := by linarith
    have e1 : (π - 3 * α) / 2 = β := by linarith
    have e2 : (π + α) / 2 = π - α - β := by linarith
    have hm' : [α, (π - 3 * α) / 2, (π + α) / 2].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := by
      rw [e1, e2]; exact hp
    have ht' : [α, 2 * α, π - 3 * α].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
      rw [show π - 3 * α = 2 * β by linarith]; exact h.symm
    obtain ⟨D', m0, m1, m2, t0, t1, t2⟩ := std_form D hm' ht'
    exact B633NE.prop27_ns h20 D' s hα hα3 hs m0 m1 m2 t0 t1 t2 hsq
  · -- (2 alpha, beta, alpha + beta): the alternative (2) of the theorem, via Beeson's Thm 4
    obtain ⟨m, k, hk, hmk, hN⟩ := Erdos634.Draft.B633NA.thm4hyp D α β hrel hp h
    refine ⟨2 * α, β, α + β, h.symm, by ring, m, k, hk, ?_, ?_⟩
    · rw [show 2 * α / 4 = α / 2 by ring]; exact hmk
    · obtain ⟨w, hw⟩ := hsq
      exact ⟨w, by rw [show 2 * k ^ 2 - m ^ 2 = (N : ℤ) by linarith, hw]; push_cast; ring⟩
  all_goals
    have hs3 : α + β = π / 3 := by linarith
    have c1 := (prop10_comm_iff (Or.inl hs3)).mp hComm
    have hr2 : Cond2 α := (prop10_cond_iff hα (by linarith)).mp c1
    have hβe : β = π / 3 - α := by linarith
    have hα3 : α < π / 3 := by linarith
    have hm' : [α, π / 3 - α, 2 * π / 3].Perm [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := by
      have e1 : π / 3 - α = β := by linarith
      have e2 : 2 * π / 3 = π - α - β := by linarith
      rw [e1, e2]; exact hp
  · -- Prop 28
    exfalso
    have ht' : [α, 2 * α, π - 3 * α].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
      rw [show π - 3 * α = 3 * β by linarith]; exact h.symm
    obtain ⟨D', m0, m1, m2, t0, t1, t2⟩ := std_form D hm' ht'
    exact prop28_ns h21 D' hα hα3 hr2 m0 m1 m2 t0 t1 t2 hsq
  · -- Prop 30
    exfalso
    have ht' : [α, 2 * (π / 3 - α), 2 * α + (π / 3 - α)].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
      rw [← hβe]; exact h.symm
    obtain ⟨D', m0, m1, m2, t0, t1, t2⟩ := std_form D hm' ht'
    exact prop30_ns h22 D' hα hα3 hr2 m0 m1 m2 t0 t1 t2 hsq
  · -- Prop 26
    exfalso
    have ht' : [α, α + 2 * (π / 3 - α), α + (π / 3 - α)].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
      rw [← hβe]; exact (List.Perm.cons α (List.Perm.swap (α + β) (α + 2 * β) [])).trans h.symm
    obtain ⟨D', m0, m1, m2, t0, t1, t2⟩ := std_form D hm' ht'
    exact prop26_ns h19 D' hα hα3 hr2 m0 m1 m2 t0 t1 t2 hsq
  · -- Prop 31 (unconditional)
    exfalso
    have ht' : [2 * α, 2 * (π / 3 - α), π / 3].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
      rw [← hβe, show π / 3 = α + β by linarith]; exact h.symm
    obtain ⟨D', m0, m1, m2, t0, t1, t2⟩ := std_form D hm' ht'
    exact prop31_unc D' hα hα3 hr2 m0 m1 m2 t0 t1 t2 hsq

#print axioms thm3

end Erdos634.Draft.B633NI
