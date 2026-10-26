import Mathlib
import Erdos634.Draft.B633NL2
import Erdos634.Draft.B633NK

/-!
# B633NL3: Theorem 32 (3) of Beeson-Laczkovich-Zhang (Erdos 633, arXiv 2604.03609 v3): "Otherwise, T matches exactly one row of the table in Proposition 13, and the angles of the tile are uniquely determined by T", as its own theorem

NOTE, UNAUDITED.  Credit: Michael Beeson, Miklos Laczkovich, Yan X. Zhang (Thm 32 and its printed proof), Laczkovich (DM 140 Thm 4.1 via `thm11`), Zhang (Thm 8), Beeson-Rosu, Bonfioli, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.  UNCONDITIONAL (no elliptic-curve hypothesis).

"`T` matches row `i`" is read at the level of `T` (as in the printed text: "if `T` matches the first row, then it matches the second row as well"): some labelling `(A, B, C)` of the angles of `T` satisfies the first two columns
of row `i` (`Row1 .. Row6`).  The "otherwise" of the theorem is: NOT part (1) (`Part1`: `C = pi/3`, `A < B`, `sqrt 3 tan(A/4)` rational) and NOT part (2) (`Part2`: `B = 2A`, `sin(A/2)` and `sqrt 3 tan(A/2)` rational),
for the angles of the target of a non-reptile tiling (`T` non-isosceles).  Statement `thm32_three_rows`: exactly one row is matched.  Statement `thm32_three_tile`: any two non-reptile tilings of `T` have tiles with the same angles
(by `B633NK.thm32_unique`).  The "non-square" hypothesis of the printed theorem is not needed and is omitted (a stronger statement).
Proof of "at most one row": row 1 forces `Part1` (`row1_part1`); rows 3 and 4 with the same labelling are `Part2`; every other pair of rows, with every pair of labellings, gives two rational linear relations independent of `A + B + C = pi`,
so the angles are commensurable, contradicting `thm5_bridge` (`B633NL2`, generated).  "At least one": `lemma12` and `B633NL1.prop13`.
-/

open Real Erdos634.Geometry
open Erdos634.Draft.BeesonOther633A Erdos634.Draft.BeesonOther633B Erdos634.Draft.BeesonOther633C Erdos634.Draft.BeesonOther633F
  Erdos634.Draft.BeesonOther633I Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal Erdos634.Draft.B633NL1 Erdos634.Draft.B633NL2

namespace Erdos634.Draft.B633NL3

variable {N N' : ℕ}

def Row1 (L : List ℝ) : Prop := ∃ A B C : ℝ, [A, B, C].Perm L ∧ C = π / 3 ∧ ∃ q : ℚ, (q : ℝ) = √3 * tan (A / 4)
def Row2 (L : List ℝ) : Prop := ∃ A B C : ℝ, [A, B, C].Perm L ∧ C = π / 3 ∧ ∃ q : ℚ, (q : ℝ) = √3 * tan (A / 2)
def Row3 (L : List ℝ) : Prop := ∃ A B C : ℝ, [A, B, C].Perm L ∧ B = 2 * A ∧ ∃ q : ℚ, (q : ℝ) = √3 * tan (A / 2)
def Row4 (L : List ℝ) : Prop := ∃ A B C : ℝ, [A, B, C].Perm L ∧ B = 2 * A ∧ ∃ q : ℚ, sin (A / 2) = q
def Row5 (L : List ℝ) : Prop := ∃ A B C : ℝ, [A, B, C].Perm L ∧ C = A / 2 + B ∧ ∃ q : ℚ, sin (A / 4) = q
def Row6 (L : List ℝ) : Prop := ∃ A B C : ℝ, [A, B, C].Perm L ∧ C = 2 * A + B / 2 ∧ ∃ q : ℚ, (q : ℝ) = √3 * tan (A / 2)

/-- `T` (angle list `L`) matches row `i` of the table of Prop 13 (first two columns) -/
def MatchRow (i : Fin 6) (L : List ℝ) : Prop := ![Row1 L, Row2 L, Row3 L, Row4 L, Row5 L, Row6 L] i

/-- Thm 32 (1) hypothesis -/
def Part1 (L : List ℝ) : Prop := ∃ A B : ℝ, [A, B, π / 3].Perm L ∧ A < B ∧ ∃ q : ℚ, (q : ℝ) = √3 * tan (A / 4)
/-- Thm 32 (2) hypothesis -/
def Part2 (L : List ℝ) : Prop := ∃ A : ℝ, [A, 2 * A, π - 3 * A].Perm L ∧ (∃ q : ℚ, sin (A / 2) = q) ∧ ∃ q : ℚ, (q : ℝ) = √3 * tan (A / 2)

theorem pos_of_mem (D : CongruentDissection N) {x : ℝ}
    (hx : x ∈ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2]) : 0 < x := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h <;> rw [h] <;> exact Erdos634.MarchFlank.cornerAngle_pos D.target _

theorem row1_part1 (D : CongruentDissection N)
    (hniso : ∀ i j, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j)
    (h : Row1 [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2]) :
    Part1 [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
  have hpi := pi_pos
  obtain ⟨A, B, C, hP, hC, q, hq⟩ := h
  subst hC
  have hnd : [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true]
    exact ⟨⟨hniso 0 1 (by decide), hniso 0 2 (by decide)⟩, hniso 1 2 (by decide)⟩
  have hnd' := hP.nodup_iff.2 hnd
  have hAB : A ≠ B := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil, List.nodup_nil,
      not_false_eq_true, and_true] at hnd'
    exact hnd'.1.1
  have hA : 0 < A := pos_of_mem D (hP.subset (by simp))
  have hB : 0 < B := pos_of_mem D (hP.subset (by simp))
  have hs : A + B + π / 3 = π := by
    have := hP.sum_eq
    simp only [List.sum_cons, List.sum_nil, add_zero] at this
    linarith [Erdos634.Draft.LaczFormal.angleAt_sum D.target]
  rcases lt_or_gt_of_ne hAB with hlt | hgt
  · exact ⟨A, B, hP, hlt, q, hq⟩
  · have c2 : Cond2 (A / 2) := ⟨q, by rw [hq, show A / 2 / 2 = A / 4 by ring]⟩
    have c1 : Cond1 (A / 2) := (prop10_cond_iff (by linarith) (by linarith)).mpr c2
    have c1' : Cond1 (π / 3 - A / 2) := cond1_sub c1
    have c2' : Cond2 (B / 2) := by
      rw [show B / 2 = π / 3 - A / 2 by linarith]
      exact (prop10_cond_iff (by linarith) (by linarith)).mp c1'
    obtain ⟨r, hr⟩ := c2'
    exact ⟨B, A, (List.Perm.swap A B [π / 3]).trans hP, hgt, r, by rw [hr, show B / 2 / 2 = B / 4 by ring]⟩

theorem thm32_three_rows (D : CongruentDissection N)
    (hniso : ∀ i j, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j) (hnr : ¬ SimilarTM D)
    (hp1 : ¬ Part1 [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2])
    (hp2 : ¬ Part2 [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2]) :
    ∃! i : Fin 6, MatchRow i [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
  have hpi := pi_pos
  have hs : D.target.angleAt 0 + D.target.angleAt 1 + D.target.angleAt 2 = π :=
    Erdos634.Draft.LaczFormal.angleAt_sum D.target
  have hnr' : ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2] := by
    intro h
    obtain ⟨σ, hσ⟩ := perm_equiv (a := D.target.angleAt) (b := D.model.angleAt) h
    exact hnr (Erdos634.Draft.W1L1.similar_of_angles D σ (fun k => (hσ k).symm))
  have hnc : ¬ ∃ q0 q1 q2 : ℚ, D.target.angleAt 0 = q0 * π ∧ D.target.angleAt 1 = q1 * π ∧ D.target.angleAt 2 = q2 * π := by
    rintro ⟨q0, q1, q2, h0, h1, h2⟩
    have hc : CommAngles D.target := by
      rw [commAngles_iff]; intro k; fin_cases k
      exacts [⟨q0, h0⟩, ⟨q1, h1⟩, ⟨q2, h2⟩]
    have hne : ¬ Equilateral D := fun hE => hniso 0 1 (by decide) ((hE 0).trans (hE 1).symm)
    have hm := (commAngles_iff _).1 (lemma1b D hne hc)
    exact hnr' (thm5_bridge D hniso hm)
  -- at least one row
  have hex : ∃ i : Fin 6, MatchRow i [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] := by
    rcases thm11 (Erdos634.Draft.LaczFormal4.toSimRD D.toRegion) D.target rfl hniso
        (fun hall => thm5_bridge D hniso hall) with h | ⟨α, β, hirr, hinc, sh, hp⟩
    · exact absurd h hnr'
    obtain ⟨A', B', C', hperm, hrel⟩ := lemma12 sh
    have hc := prop13 D hniso hnr A' B' C' hperm
    rcases hrel with hC | hB | hC | hC
    · rcases hc.1 hC with ⟨r, -⟩ | ⟨r, -⟩
      · exact ⟨0, A', B', C', hperm, hC, r⟩
      · exact ⟨1, A', B', C', hperm, hC, r⟩
    · rcases hc.2.1 hB with ⟨r, -⟩ | ⟨r, -⟩
      · exact ⟨2, A', B', C', hperm, hB, r⟩
      · exact ⟨3, A', B', C', hperm, hB, r⟩
    · exact ⟨4, A', B', C', hperm, hC, (hc.2.2.1 hC).1⟩
    · exact ⟨5, A', B', C', hperm, hC, (hc.2.2.2 hC).1⟩
  have n1 : ¬ Row1 [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] :=
    fun h => hp1 (row1_part1 D hniso h)
  have n34 : ¬ (Row3 [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] ∧
      Row4 [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2]) := by
    rintro ⟨⟨A, B, C, hP, hB, q3, h3⟩, ⟨A', B', C', hP', hB', q4, h4⟩⟩
    have hAA : A = A' := excl_34 hs hnc hP hP' hB hB'
    subst hAA
    apply hp2
    have hC : C = π - 3 * A := by
      have := hP.sum_eq
      simp only [List.sum_cons, List.sum_nil, add_zero] at this
      linarith
    refine ⟨A, ?_, ⟨q4, h4⟩, ⟨q3, h3⟩⟩
    rw [hB, hC] at hP; exact hP
  have key : ∀ i j : Fin 6, MatchRow i [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] →
      MatchRow j [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2] → i = j := by
    intro i j hi hj
    have P : ∀ {L : List ℝ} {A B C : ℝ}, [A, B, C].Perm L → [A, B, C].Perm L := fun h => h
    fin_cases i <;> fin_cases j <;> simp only [MatchRow, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.cons_val, Fin.isValue] at hi hj ⊢ <;> first
      | rfl
      | exact (n1 hi).elim
      | exact (n1 hj).elim
      | exact (n34 ⟨hi, hj⟩).elim
      | exact (n34 ⟨hj, hi⟩).elim
      | (obtain ⟨A, B, C, hP, h1, -⟩ := hi; obtain ⟨A', B', C', hP', h2, -⟩ := hj
         first
          | exact (excl_23 hs hnc hP hP' h1 h2).elim
          | exact (excl_23 hs hnc hP' hP h2 h1).elim
          | exact (excl_24 hs hnc hP hP' h1 h2).elim
          | exact (excl_24 hs hnc hP' hP h2 h1).elim
          | exact (excl_25 hs hnc hP hP' h1 h2).elim
          | exact (excl_25 hs hnc hP' hP h2 h1).elim
          | exact (excl_26 hs hnc hP hP' h1 h2).elim
          | exact (excl_26 hs hnc hP' hP h2 h1).elim
          | exact (excl_35 hs hnc hP hP' h1 h2).elim
          | exact (excl_35 hs hnc hP' hP h2 h1).elim
          | exact (excl_36 hs hnc hP hP' h1 h2).elim
          | exact (excl_36 hs hnc hP' hP h2 h1).elim
          | exact (excl_45 hs hnc hP hP' h1 h2).elim
          | exact (excl_45 hs hnc hP' hP h2 h1).elim
          | exact (excl_46 hs hnc hP hP' h1 h2).elim
          | exact (excl_46 hs hnc hP' hP h2 h1).elim
          | exact (excl_56 hs hnc hP hP' h1 h2).elim
          | exact (excl_56 hs hnc hP' hP h2 h1).elim)
  obtain ⟨i0, hi0⟩ := hex
  exact ⟨i0, hi0, fun j hj => (key j i0 hj hi0)⟩

/-- **Thm 32 (3), second half**: outside the exceptional cases (1), (2) the angles of the tile are uniquely determined by `T`. -/
theorem thm32_three_tile (D : CongruentDissection N) (D' : CongruentDissection N')
    (hniso : ∀ i j, i ≠ j → D.target.angleAt i ≠ D.target.angleAt j)
    (hLL' : [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D'.target.angleAt 0, D'.target.angleAt 1, D'.target.angleAt 2])
    (hnr : ¬ [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2].Perm
      [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2])
    (hnr' : ¬ [D'.target.angleAt 0, D'.target.angleAt 1, D'.target.angleAt 2].Perm
      [D'.model.angleAt 0, D'.model.angleAt 1, D'.model.angleAt 2])
    (hp1 : ¬ Part1 [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2])
    (hp2 : ¬ Part2 [D.target.angleAt 0, D.target.angleAt 1, D.target.angleAt 2]) :
    [D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2].Perm
      [D'.model.angleAt 0, D'.model.angleAt 1, D'.model.angleAt 2] := by
  rcases Erdos634.Draft.B633NK.thm32_unique D D' hniso hLL' hnr hnr' with h | h
  · exact h
  · exfalso
    rcases h with ⟨A, B, hL, hAB, hc, -⟩ | ⟨A, hL, hq, hc, -⟩
    · obtain ⟨r, hr⟩ := hc
      exact hp1 ⟨A, B, hL, hAB, r, by rw [hr, show A / 2 / 2 = A / 4 by ring]⟩
    · exact hp2 ⟨A, hL, hq, hc⟩

end Erdos634.Draft.B633NL3

#print axioms Erdos634.Draft.B633NL3.thm32_three_rows
#print axioms Erdos634.Draft.B633NL3.thm32_three_tile
