import Mathlib
import Erdos634.Draft.B633NI
import Erdos634.Draft.W1L1

/-!
# B633NL1: Proposition 13 of Beeson-Laczkovich-Zhang (Erdos 633, arXiv 2604.03609 v3) as ONE table statement, for every `CongruentDissection`

NOTE, UNAUDITED.  Credit: Michael Beeson, Miklos Laczkovich, Yan X. Zhang (Prop 13 and Props 14-17); Laczkovich (DM 140 Thm 4.1 via `thm11`); Beeson-Zhang (Thm 1.2 via `comm_of_zhang`); Beeson-Rosu, Bonfioli, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

Printed Prop 13: `T` non-isosceles with angles `(A, B, C)` falling under one of the cases of the first column, with a non-reptile tiling into `R = (alpha, beta, gamma)`.  Then `T` is expressed in `(alpha, beta, gamma)`
and satisfies the rationality condition, per row:
1. `C = pi/3`, `sqrt 3 tan(A/4)` in Q, `(2a, 2b, a+b)`, `gamma = 2pi/3`;  2. `C = pi/3`, `sqrt 3 tan(A/2)` in Q, `(a, a+2b, a+b)`, `gamma = 2pi/3`;
3. `B = 2A`, `sqrt 3 tan(A/2)` in Q, `(a, 2a, 3b)`, `gamma = 2pi/3`;  4. `B = 2A`, `sin(A/2)` in Q, `(a, 2a, 2b)`, `3a + 2b = pi`;
5. `C = A/2 + B`, `sin(A/4)` in Q, `(2a, b, a+b)`, `3a + 2b = pi`;  6. `C = 2A + B/2`, `sqrt 3 tan(A/2)` in Q, `(a, 2b, 2a+b)`, `gamma = 2pi/3`.
(The page image of p. 6 was read: the printed row 5 rationality is `sin(A/4)`, not `sqrt sin(A/4)` as the text extraction suggests.)  Prop 14 says "one or both" for the two `C = pi/3` rows; likewise rows 3/4: the conclusion is the disjunction.
`Prop13Concl D A B C`: four implications, one per case of the first column.  Hypotheses: `D` non-isosceles target, NON-REPTILE (`not SimilarTM D`), `(A, B, C)` a labelling of the target angles.
Interchanging the names `alpha`, `beta` is allowed (existential).  The tile relation `gamma = 2pi/3` is `TileAngles D alpha beta (2pi/3)`; `3a + 2b = pi` is stated with `TileAngles D a b (2a + b)`.
Proof: `thm11` (Laczkovich Thm 4.1 corollary) + `prop14_group2`/`prop15_angles`/`prop16_angles`/`prop17_angles` (angle bookkeeping) + `comm_of_zhang`, `prop9`, `prop10_*` (rationality).
-/

open Real Erdos634.Geometry
open Erdos634.Draft.BeesonOther633A Erdos634.Draft.BeesonOther633B Erdos634.Draft.BeesonOther633C Erdos634.Draft.BeesonOther633F
  Erdos634.Draft.BeesonOther633I Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal

namespace Erdos634.Draft.B633NL1

variable {N : ℕ}

theorem cond1_sub {x : ℝ} (h : Cond1 x) : Cond1 (π / 3 - x) := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := h
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨⟨(3 / 2) * q - (1 / 2) * p, ?_⟩, ⟨(1 / 2) * q + (1 / 2) * p, ?_⟩⟩
  · rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]; push_cast; rw [hp, hq]
    linear_combination (-(cos x) / 2) * h3
  · rw [Real.cos_sub, Real.sin_pi_div_three, Real.cos_pi_div_three]; push_cast; rw [hp, hq]; ring

theorem cond1_add {x : ℝ} (h : Cond1 x) : Cond1 (π / 3 + x) := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := h
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨⟨(3 / 2) * q + (1 / 2) * p, ?_⟩, ⟨(1 / 2) * q - (1 / 2) * p, ?_⟩⟩
  · rw [Real.sin_add, Real.sin_pi_div_three, Real.cos_pi_div_three]; push_cast; rw [hp, hq]
    linear_combination (-(cos x) / 2) * h3
  · rw [Real.cos_add, Real.sin_pi_div_three, Real.cos_pi_div_three]; push_cast; rw [hp, hq]; ring

/-- the printed Prop 13 table, as four implications (one per case of the first column) -/
def Prop13Concl {N : ℕ} (D : CongruentDissection N) (A B C : ℝ) : Prop :=
  (C = π / 3 →
    ((∃ q : ℚ, (q : ℝ) = √3 * tan (A / 4)) ∧ ∃ α β : ℝ, TileAngles D α β (2 * π / 3) ∧
      [A, B, C].Perm [2 * α, 2 * β, α + β]) ∨
    ((∃ q : ℚ, (q : ℝ) = √3 * tan (A / 2)) ∧ ∃ α β : ℝ, TileAngles D α β (2 * π / 3) ∧
      [A, B, C].Perm [α, α + 2 * β, α + β])) ∧
  (B = 2 * A →
    ((∃ q : ℚ, (q : ℝ) = √3 * tan (A / 2)) ∧ ∃ α β : ℝ, TileAngles D α β (2 * π / 3) ∧
      [A, B, C].Perm [α, 2 * α, 3 * β]) ∨
    ((∃ q : ℚ, sin (A / 2) = q) ∧ ∃ α β : ℝ, 3 * α + 2 * β = π ∧ TileAngles D α β (2 * α + β) ∧
      [A, B, C].Perm [α, 2 * α, 2 * β])) ∧
  (C = A / 2 + B →
    (∃ q : ℚ, sin (A / 4) = q) ∧ ∃ α β : ℝ, 3 * α + 2 * β = π ∧ TileAngles D α β (2 * α + β) ∧
      [A, B, C].Perm [2 * α, β, α + β]) ∧
  (C = 2 * A + B / 2 →
    (∃ q : ℚ, (q : ℝ) = √3 * tan (A / 2)) ∧ ∃ α β : ℝ, TileAngles D α β (2 * π / 3) ∧
      [A, B, C].Perm [α, 2 * β, 2 * α + β])

theorem sin_half_rat {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < π - α - β) (hrel : 3 * α + 2 * β = π)
    (hC : Comm α β) : ∃ q : ℚ, sin (α / 2) = q := by
  obtain ⟨⟨q1, h1⟩, ⟨q2, h2⟩⟩ := hC
  have hsγ : 0 < sin (π - α - β) := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have hsa : (q1 : ℝ) * sin (π - α - β) = 1 * sin α := by rw [h1]; field_simp
  have hsb : (q2 : ℝ) * sin (π - α - β) = 1 * sin β := by rw [h2]; field_simp
  exact (prop9 hα hβ one_pos hrel hsa hsb).mp ⟨⟨q1, by simp⟩, ⟨q2, by simp⟩⟩

theorem prop13 (D : CongruentDissection N)
    (hniso : ∀ i j, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j) (hnr : ¬ SimilarTM D)
    (A B C : ℝ) (hP : [A, B, C].Perm [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2]) :
    Prop13Concl D A B C := by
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
  have hirr' : ¬ ∃ q : ℚ, α = q * π := hirr
  have c1_of_g2 : α + β = π / 3 → Cond1 α := fun hs => (prop10_comm_iff (Or.inl hs)).mp hComm
  have c2_of_c1 : ∀ x : ℝ, 0 < x → x < π → Cond1 x → Cond2 x := fun x h0 h1 c => (prop10_cond_iff h0 h1).mp c
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- rows 1 and 2
    intro hC
    subst hC
    rcases sh' with ⟨hrel, h⟩ | ⟨hrel, h⟩
    · exfalso
      rcases h with h | h
      · have hm : π / 3 ∈ [α, 2 * α, 2 * β] := h.subset (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm | hm
        · linarith
        · exact hirr' ⟨1 / 6, by push_cast; linarith⟩
        · exact hirr' ⟨2 / 9, by push_cast; linarith⟩
      · have hm : π / 3 ∈ [2 * α, β, α + β] := h.subset (by simp)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm | hm
        · exact hirr' ⟨1 / 6, by push_cast; linarith⟩
        · exact hirr' ⟨1 / 9, by push_cast; linarith⟩
        · linarith
    · have hs3 : α + β = π / 3 := by linarith
      have hc1 : Cond1 α := c1_of_g2 hs3
      have hβe : β = π / 3 - α := by linarith
      have hc1b : Cond1 β := by rw [hβe]; exact cond1_sub hc1
      have hc2a : Cond2 α := c2_of_c1 α hα (by linarith) hc1
      have hc2b : Cond2 β := c2_of_c1 β hβ (by linarith) hc1b
      have tile2 : TileAngles D α β (2 * π / 3) := tile.cast rfl rfl (by linarith)
      rcases prop14_group2 hs3 hirr' h with h2 | h2
      · -- [A, B] ~ [alpha, alpha + 2 beta]
        right
        rcases perm2 h2 with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · refine ⟨?_, α, β, tile2, ?_⟩
          · rw [hA]; exact hc2a
          · rw [hA, hB, show π / 3 = α + β by linarith]
        · refine ⟨?_, α, β, tile2, ?_⟩
          · rw [hA]
            have := c2_of_c1 (α + 2 * β) (by linarith) (by linarith)
              (by rw [show α + 2 * β = π / 3 + β by linarith]; exact cond1_add hc1b)
            exact this
          · rw [hA, hB, show π / 3 = α + β by linarith]
            exact List.Perm.swap _ _ _
      · left
        rcases perm2 h2 with ⟨hA, hB⟩ | ⟨hA, hB⟩
        · refine ⟨?_, α, β, tile2, ?_⟩
          · rw [hA, show 2 * α / 4 = α / 2 by ring]; exact hc2a
          · rw [hA, hB, show π / 3 = α + β by linarith]
        · refine ⟨?_, α, β, tile2, ?_⟩
          · rw [hA, show 2 * β / 4 = β / 2 by ring]; exact hc2b
          · rw [hA, hB, show π / 3 = α + β by linarith]
            exact List.Perm.swap _ _ _
  · -- rows 3 and 4
    intro hB
    have hC' : C = π - 3 * A := by linarith
    have sh2 : Thm11Shapes α β [A, 2 * A, π - 3 * A] := by rw [← hB, ← hC']; exact sh'
    rcases prop15_angles hinc sh2 with ⟨hrel, hA, hg15⟩ | ⟨hrel, hA, hg15⟩
    · right
      refine ⟨?_, α, β, hrel, tile.cast rfl rfl (by linarith), ?_⟩
      · rw [hA]; exact sin_half_rat hα hβ hγ hrel hComm
      · have e : [A, B, C] = [α, 2 * α, 2 * β] := by rw [hC', hg15, hB, hA]
        rw [e]
    · left
      have hs3 : α + β = π / 3 := by linarith
      refine ⟨?_, α, β, tile.cast rfl rfl (by linarith), ?_⟩
      · rw [hA]; exact c2_of_c1 α hα (by linarith) (c1_of_g2 hs3)
      · have e : [A, B, C] = [α, 2 * α, 3 * β] := by rw [hC', hg15, hB, hA]
        rw [e]
  · -- row 5
    intro hC
    have sh3 : Thm11Shapes α β [A, B, A / 2 + B] := by rw [← hC]; exact sh'
    obtain ⟨hrel, hA, hBβ⟩ := prop16_angles hinc sh3
    refine ⟨?_, α, β, hrel, tile.cast rfl rfl (by linarith), ?_⟩
    · rw [show A / 4 = α / 2 by linarith]; exact sin_half_rat hα hβ hγ hrel hComm
    · have e : [A, B, C] = [2 * α, β, α + β] := by rw [hC, hA, hBβ, show 2 * α / 2 + β = α + β by ring]
      rw [e]
  · -- row 6
    intro hC
    have sh3 : Thm11Shapes α β [A, B, 2 * A + B / 2] := by rw [← hC]; exact sh'
    obtain ⟨hrel, hA, hBβ⟩ := prop17_angles hinc sh3
    have hs3 : α + β = π / 3 := by linarith
    refine ⟨?_, α, β, tile.cast rfl rfl (by linarith), ?_⟩
    · rw [hA]; exact c2_of_c1 α hα (by linarith) (c1_of_g2 hs3)
    · have e : [A, B, C] = [α, 2 * β, 2 * α + β] := by rw [hC, hA, hBβ, show 2 * α + 2 * β / 2 = 2 * α + β by ring]
      rw [e]

end Erdos634.Draft.B633NL1

#print axioms Erdos634.Draft.B633NL1.prop13
