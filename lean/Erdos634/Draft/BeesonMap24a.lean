import Mathlib

/-!
# Beeson map, batch 24a: Z-L3.6 and Z-T3.7 (Beeson-Zhang, arXiv 2604.01314, Lemma 3.6 and Theorem 3.7) for a GENERAL triangle

NOTE, UNAUDITED.  Credit: Michael Beeson and Yuxuan (Y. X.) Zhang (arXiv 2604.01314v1, Definition 3.3, Lemmas 3.4-3.6, Theorem 3.7),
Michael Beeson and Rosu, Miklos Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed Definition 3.3: an `a`-relation is `j a = p b + q c` with `j > 0`, `p, q >= 0` integers (`SideRel a b c`); a `b`-relation is
`j b = p a + q c` (`SideRel b a c`); a `c`-relation is `j c = p a + q b` (`SideRel c a b`).

Printed Lemma 3.6: a tiling with an `a`-relation and a `b`-relation has `a/b` rational.  `z_l36` is that statement for ARBITRARY
positive reals `a, b, c` (the printed proof is pure algebra and never uses the target, so it already holds for the general triangle; the
earlier Lean form `E120Irr.twoPiThree_ratio_rational` was the equilateral-target instance).

Printed Theorem 3.7 (any triangle, tile `(alpha, beta, 2pi/3)` with non-commensurable angles, `ABC` not similar to the tile): the tile has
commensurable sides unless the boundary conditions (i)-(ii) hold.  Its printed proof combines Lemma 3.4 (a `c`-relation or (i)-(ii)),
Lemma 3.5 (an `a`- and a `b`-relation) and Lemma 3.6.  `z_t37_of_lemmas` is that combination: Lemmas 3.4 and 3.5 enter as HYPOTHESES
(their graph arguments on stars and centres are not formalized for a general triangle; Lemma 3.5 is formalized for the equilateral
target in `E120Count.twoPiThree_has_a_relation`).  The hypotheses are satisfiable (`rel_witness`).
-/

namespace Erdos634.BeesonMap24

/-- Printed Definition 3.3: `x`-relation `j x = p y + q z`, `j > 0`, `p, q >= 0`. -/
def SideRel (x y z : ℝ) : Prop :=
  ∃ j p q : ℕ, 0 < j ∧ (j : ℝ) * x = p * y + q * z

/-- Printed Lemma 3.6 (Beeson-Zhang), for arbitrary reals: an `a`-relation and a `b`-relation make `a/b` rational. -/
theorem z_l36 {a b c : ℝ} (hb : b ≠ 0) (h1 : SideRel a b c) (h2 : SideRel b a c) :
    ∃ r : ℚ, a = (r : ℝ) * b := by
  obtain ⟨j, p, q, hj, e1⟩ := h1
  obtain ⟨J, P, Q, hJ, e2⟩ := h2
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  have hJR : (0 : ℝ) < J := by exact_mod_cast hJ
  by_cases hq : q = 0
  · subst hq
    refine ⟨(p : ℚ) / j, ?_⟩
    have e1' : (j : ℝ) * a = p * b := by simpa using e1
    push_cast
    field_simp
    linarith
  by_cases hQ : Q = 0
  · subst hQ
    have hP : P ≠ 0 := by
      rintro rfl
      simp at e2
      rcases e2 with h | h
      · exact absurd h (by exact_mod_cast hJ.ne')
      · exact hb h
    have hPR : (P : ℝ) ≠ 0 := by exact_mod_cast hP
    refine ⟨(J : ℚ) / P, ?_⟩
    have e2' : (J : ℝ) * b = P * a := by simpa using e2
    push_cast
    field_simp
    linarith
  · have hqR : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
    have hQR : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero hQ
    have key : ((j : ℝ) * Q + q * P) * a = ((J : ℝ) * q + p * Q) * b := by
      linear_combination (Q : ℝ) * e1 - (q : ℝ) * e2
    have hpos : (0 : ℝ) < (j : ℝ) * Q + q * P := by positivity
    refine ⟨((J : ℚ) * q + p * Q) / (j * Q + q * P), ?_⟩
    push_cast
    field_simp
    linarith

/-- Printed Theorem 3.7, final combination: with a `c`-relation (Lemma 3.4, else the boundary conditions `P` = (i)-(ii)), an `a`- and a
`b`-relation (Lemma 3.5) and Lemma 3.6, the sides are commensurable, `a = r b` and `c = s b` with `r, s` rational. -/
theorem z_t37_of_lemmas {a b c : ℝ} (P : Prop) (hb : b ≠ 0)
    (h34 : SideRel c a b ∨ P) (h35a : SideRel a b c) (h35b : SideRel b a c) :
    P ∨ ((∃ r : ℚ, a = (r : ℝ) * b) ∧ ∃ s : ℚ, c = (s : ℝ) * b) := by
  rcases h34 with ⟨j, p, q, hj, e⟩ | hP
  · right
    obtain ⟨r, hr⟩ := z_l36 hb h35a h35b
    refine ⟨⟨r, hr⟩, ((p : ℚ) * r + q) / j, ?_⟩
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj
    push_cast
    field_simp
    rw [hr] at e
    linarith
  · exact Or.inl hP

/-- The three relations are jointly satisfiable (non-vacuity): `(a, b, c) = (1, 2, 3)`. -/
theorem rel_witness : SideRel 1 2 3 ∧ SideRel 2 1 3 ∧ SideRel 3 1 2 := by
  refine ⟨⟨2, 1, 0, by norm_num, by norm_num⟩, ⟨1, 2, 0, by norm_num, by norm_num⟩, ⟨1, 1, 1, by norm_num, by norm_num⟩⟩

/-- Witness for the conclusion of Theorem 3.7 from the lemma hypotheses (with `P = False`). -/
theorem z_t37_witness :
    (∃ r : ℚ, (1 : ℝ) = (r : ℝ) * 2) ∧ ∃ s : ℚ, (3 : ℝ) = (s : ℝ) * 2 := by
  obtain ⟨h1, h2, h3⟩ := rel_witness
  rcases z_t37_of_lemmas False (by norm_num) (Or.inl h3) h1 h2 with h | h
  · exact h.elim
  · exact h

end Erdos634.BeesonMap24
