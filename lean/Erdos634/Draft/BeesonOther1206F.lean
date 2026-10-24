import Mathlib
import Erdos634.Draft.BeesonMap36g
import Erdos634.Draft.LaczFormalSWWExist

/-!
# Beeson TT-I (arXiv 1206.2231) Lemma 20, rational base angle: printed statement REFUTED, corrected statement = `rat_branch`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.2231 Lemma 20; 1206.1974 v7 Thm 7.6/7.8), Beeson-Rosu, Laczkovich, Zhang, Herdt, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed TT-I Lemma 20: ABC isosceles tiled by a right triangle similar to half of ABC, alpha a rational multiple of pi
==> N even, and (i) N/2 a square, or (ii) N/2 twice a square and alpha = pi/4, or (iii) N/2 three times a square and alpha = pi/6.
Statement tested on the right isosceles reptile: the 3x3 subdivision of a right isosceles triangle has N = 9 (odd), tile angles
(pi/4, pi/4, pi/2), target angles (pi/4, pi/4, pi/2) = (beta, beta, 2 alpha).  So "N even" is false (`lemma20_N_even_false`).
Correct conclusion (already Lean, `BeesonMap36.rat_branch`): N is a square, or 2 k^2, or 6 k^2.  Same slip as the printed
Thm 7.6 Case 1 (see `BeesonMap36d` header): N = (p+r)^2 for alpha = pi/4, not N/2 = (p+r)^2/2.
-/

open scoped Classical

namespace Erdos634.BeesonOther1206F

open Erdos634.Geometry Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional

/-- The one-tile dissection of a triangle by itself. -/
noncomputable def selfD (S : Erdos634.Geometry.Tri) : CongruentDissection 1 :=
  ⟨⟨S, ![S], by ext x; simp, by intro i j hij; exact absurd (Subsingleton.elim i j) hij⟩, S,
    fun i => by fin_cases i; exact Tri.Congruent.refl S⟩

/-- A real 9-tile dissection (odd N) of a right isosceles triangle by right isosceles triangles, hypotheses of Lemma 20 with
alpha = pi/4. -/
theorem lemma20_witness9 :
    ∃ D : CongruentDissection 9, TileAngles D (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
      TgtAngles D (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) := by
  obtain ⟨N, D, -, -, ht, -⟩ := Erdos634.BeesonMap36.wit_thm78
  obtain ⟨E, hEm, hEo⟩ := ladder_opp (selfD D.model) 3 (by norm_num)
  have hμ : (0 : ℝ) < (3 : ℕ) := by norm_num
  have hang := fun k => angle_of_opp E.target (selfD D.model).target (3 : ℕ) hμ 1
    (fun k => by simpa using hEo k) k
  have hm : E.model = D.model := hEm
  obtain ⟨σ, h0, h1, h2⟩ := ht
  refine ⟨E, ⟨σ, by rw [hm]; exact h0, by rw [hm]; exact h1, by rw [hm]; exact h2⟩,
    ⟨σ, ?_, ?_, ?_⟩⟩
  · rw [hang]; exact h0
  · rw [hang]; exact h1
  · rw [hang]; exact h2

/-- **Printed TT-I Lemma 20 ("N is even") is false:** `N = 9`. -/
theorem lemma20_N_even_false :
    ∃ D : CongruentDissection 9, TileAngles D (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧
      TgtAngles D (Real.pi / 4) (Real.pi / 4) (Real.pi / 2) ∧ ¬ Even 9 := by
  obtain ⟨D, h1, h2⟩ := lemma20_witness9
  exact ⟨D, h1, h2, by decide⟩

/-- **Corrected Lemma 20** (rational alpha): N is a square, or `2k^2`, or `6k^2`.  Wrapper of `rat_branch`; non-vacuous by
`lemma20_witness9` (N = 9 is the first disjunct). -/
theorem lemma20_corrected {N : ℕ} (D : CongruentDissection N) {α β : ℝ}
    (ht : TileAngles D α β (Real.pi / 2)) (hg : TgtAngles D β β (2 * α)) (hq : ∃ q : ℚ, α = q * Real.pi) :
    IsSquare N ∨ (∃ k : ℕ, N = 2 * k ^ 2) ∨ (∃ k : ℕ, N = 6 * k ^ 2) :=
  Erdos634.BeesonMap36.rat_branch D ht hg hq

/-- Non-vacuity: the corrected statement applied to the 9-tile witness. -/
theorem lemma20_corrected_on_witness : ∃ D : CongruentDissection 9,
    IsSquare 9 ∨ (∃ k : ℕ, 9 = 2 * k ^ 2) ∨ (∃ k : ℕ, 9 = 6 * k ^ 2) := by
  obtain ⟨D, h1, h2⟩ := lemma20_witness9
  refine ⟨D, lemma20_corrected D (α := Real.pi / 4) (β := Real.pi / 4) h1
    (by rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring]; exact h2) ⟨1 / 4, by push_cast; ring⟩⟩

end Erdos634.BeesonOther1206F

#print axioms Erdos634.BeesonOther1206F.lemma20_N_even_false
#print axioms Erdos634.BeesonOther1206F.lemma20_corrected_on_witness
