import Erdos634.Draft.BeesonMap34a
import Erdos634.Draft.BeesonMap19c
import Erdos634.Draft.LaczFormalT6
import Erdos634.Draft.A1FieldClause

/-!
# Beeson-Rosu (arXiv 2607.23453 v2) Corollary 8 (R-C8): the reduction, and what is excluded

NOTE, UNAUDITED.  Credit: Beeson-Rosu (Cor. 8, Thm 7, Thm 5), Beeson (1206.1974 v7 Thm 3.1, 7.8, 7.9, 11.7, 11.8; 1206.2229
Thms 22, 26), Snover-Waiveris-Williams (reptile), Laczkovich.  Formalization debt, not progress on the /goal outcomes.

Printed statement: `T` isosceles, not equilateral, `N`-tiled by `R`, `N` prime, `N > 3`, `N = 3 (mod 4)`; then `alpha` is not a rational
multiple of `pi` and `T, R` are line 6 of Table 3.  The printed proof disposes of lines 1-5, 7 one by one.

PROVED HERE (`cor8_reduction`): the hypotheses give `Table3 D` (all seven lines) and line 1 (`AngSim`, the reptile line) is EXCLUDED (reptile
theorem `reptile_SWW` + `cor8_arith`).  NOT PROVED: exclusion of line 2 (needs Beeson Thm 7.8 / Cor 7.9, the right-isosceles corner
argument, not in Lean), line 3 (Beeson Thm 11.7/11.8), line 4 (Beeson Eq, `[7]`), lines 5, 7 (Beeson Eq Thms 26, 22).
No `CongruentDissection N` with `N` prime, `N > 3`, `N = 3 (mod 4)` and isosceles target exists in Lean (N = 11 is empty,
`no_dissection_11`); the theorem's hypotheses are therefore unwitnessed as a whole, see `cor8_hyp_pieces_witness` for the
pieces witnessed separately (`table3` on the 44-tiling; `cor8_arith` on N = 7).
-/

open scoped Classical

namespace Erdos634.BeesonMap34

open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal Erdos634.Geometry.A1Field

/-- Angle-similar implies `SimilarTM` (law of sines): the converse of `angSim_of_similarTM`. -/
theorem similarTM_of_angSim {N : ℕ} {D : CongruentDissection N} (h : AngSim D) : SimilarTM D := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨circD D.target / circD D.model, σ, fun k => ⟨(hσ k).symm, ?_⟩⟩
  have hM := (circD_pos D.model).ne'
  rw [oppLen_eq D.target k, oppLen_eq D.model (σ k), hσ k]
  field_simp

/-- Line 1 is impossible for a prime `N > 3`, `N = 3 (mod 4)` (Beeson-Rosu Cor. 8, "Line 1"). -/
theorem line1_excluded {N : ℕ} (D : CongruentDissection N) (hN : N.Prime) (h3 : 3 < N) (h4 : N % 4 = 3) :
    ¬ AngSim D := by
  intro h
  obtain ⟨n1, n2, n3, n6, n5⟩ := Erdos634.Draft.BeesonMap19c.cor8_arith hN h3 h4
  rcases reptile_SWW D (similarTM_of_angSim h) with ⟨M, hM⟩ | ⟨A, B, hAB, -⟩ | ⟨⟨m, hm⟩, -⟩
  · exact n1 ⟨M, by rw [hM]; ring⟩
  · exact n5 ⟨A, B, hAB⟩
  · exact n3 ⟨m, hm⟩

/-- **R-C8, reduction.**  For a prime `N > 3`, `N = 3 (mod 4)`, an isosceles non-equilateral target: one of the lines 2-7 of Table 3 holds
(line 1 is excluded).  Lines 2-5, 7 are the printed remaining work (see header); the conclusion "line 6" is NOT derived. -/
theorem cor8_reduction {N : ℕ} (D : CongruentDissection N) (hN : N.Prime) (h3 : 3 < N) (h4 : N % 4 = 3)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) (hne : ¬ Equilateral D) :
    Table3 D ∧ ¬ AngSim D :=
  ⟨table3 D hiso hne, line1_excluded D hN h3 h4⟩

/-- pieces of the hypotheses witnessed separately (the full hypothesis set is unwitnessed). -/
theorem cor8_hyp_pieces_witness :
    (Nat.Prime 7 ∧ 3 < 7 ∧ 7 % 4 = 3) ∧
    (∃ (N : ℕ) (D : CongruentDissection N),
      (∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) ∧ ¬ Equilateral D ∧ Table3 D) :=
  ⟨Erdos634.Draft.BeesonMap19c.cor8_arith_wit, table3_witness⟩

end Erdos634.BeesonMap34

#print axioms Erdos634.BeesonMap34.similarTM_of_angSim
#print axioms Erdos634.BeesonMap34.cor8_reduction
#print axioms Erdos634.BeesonMap34.cor8_hyp_pieces_witness
