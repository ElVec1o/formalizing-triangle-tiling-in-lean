import Mathlib
import Erdos634.Draft.BeesonMap25b
import Erdos634.Draft.G3CEqui135Control

/-!
# Wk24Z52Print: Beeson-Zhang Theorem 5.2 in the printed form (equilateral target), with the pairwise conclusion and a witness (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Beeson-Zhang (arXiv 2604.01314v1, Theorem 5.2; Lemma 5.1 and the sawtooth proof), Zhang, Laczkovich (the invariant `Phi`, DCG 48 (2012)).

Printed Theorem 5.2: "Suppose the equilateral triangle ABC is tiled by (alpha, beta, 2 pi/3) with noncommensurable angles.  Then the tile has commensurable sides."

FINDING (checked 2026-11-22, before writing): the printed Theorem 5.2 and Theorem 5.3 are ALREADY Lean theorems:
* 5.2: `E120Irr.twoPiThree_commensurable` (hypothesis `Irr alpha`, conclusion `exists r s : Q`; witnessed by `E120Witness`),
  and `LaczFormalBZ6.bz_thm52` (Laczkovich-form copy);
* 5.3: `BeesonMap25b.z_t53` (`not CommAngles`, `Comm a b /\ Comm a c`, witness `witness_143_t53`);
* Theorem 1.1 for every triangle not similar to the tile: `LaczFormalBZL7d6.bz_thm11`.
Their route is the flux invariant of `bz_phi_gen` (not the printed sawtooth tiles).  The printed sawtooth route
(add one tile outside each boundary edge, `Phi(boundary of T') = 3X(b - a)`) is an alternative PROOF of a statement that is proved;
it is not formalized here and carries no new statement.  What was missing is only the printed FORM of 5.2 next to `z_t53`:
`not CommAngles` as the hypothesis "noncommensurable angles", `Comm` as the conclusion, and the pairwise third clause `Comm b c`.

* `comm_of_comm_comm`: `Comm a b`, `Comm a c` give `Comm b c`.
* `notSim_of_equilateral`: an equilateral target is not similar to a tile with an angle `2 pi/3` and `alpha` irrational.
* `z_t52`: the printed Theorem 5.2: the tile has pairwise commensurable sides.
* `witness_1215_t52`: every hypothesis of `z_t52` holds on the certified N = 1215 tiling (B. Herdt) of the equilateral triangle by the tile `1890 * (3, 5, 7)`;
  conclusion `Comm (1890 * 3) (1890 * 5)` etc.
-/

namespace Erdos634.Draft.Wk24Z52Print

open Erdos634.Geometry Erdos634.Draft.LaczFormal Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.Thm21
  Erdos634.Draft.LaczFormal.BZL7Wit Erdos634.Draft.BeesonMap25b Erdos634.Draft.G3CEqui135Control

theorem comm_of_comm_comm {a b c : ℝ} (hab : Comm a b) (hac : Comm a c) : Comm b c := by
  obtain ⟨p, q, hp, hq, h1⟩ := hab
  obtain ⟨r, s, hr, hs, h2⟩ := hac
  refine ⟨r * q, p * s, Nat.mul_pos hr hq, Nat.mul_pos hp hs, ?_⟩
  push_cast
  linear_combination (-(r : ℝ)) * h1 + (p : ℝ) * h2

/-- An equilateral target is not similar to the tile `(alpha, pi/3 - alpha, 2 pi/3)` when `alpha` is not a rational multiple of `pi`. -/
theorem notSim_of_equilateral {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (h : D.model.TwoPiThreeData α a b c) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hE : ∀ k, D.target.angleAt k = Real.pi / 3) : NotSim D := by
  have hpi := Real.pi_pos
  refine notSim_of_no_match D h 0 ?_ ?_ ?_
  · rw [hE]; intro e; exact hα ⟨1 / 3, by push_cast; linarith⟩
  · rw [hE]; intro e; exact hα ⟨0, by push_cast; linarith⟩
  · rw [hE]; intro e; linarith

/-- **Printed Beeson-Zhang Theorem 5.2**: the equilateral triangle tiled by `(alpha, beta, 2 pi/3)` with noncommensurable angles:
the tile has commensurable sides (pairwise). -/
theorem z_t52 {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ} (h : D.model.TwoPiThreeData α a b c)
    (hnc : ¬ CommAngles D.model) (hE : ∀ k, D.target.angleAt k = Real.pi / 3) :
    Comm a b ∧ Comm a c ∧ Comm b c := by
  have hα := notRat_of_notCommAngles h hnc
  obtain ⟨h1, h2⟩ := z_t11 D h hnc (notSim_of_equilateral D h hα hE)
  exact ⟨h1, h2, comm_of_comm_comm h1 h2⟩

/-- Every hypothesis of `z_t52` is met by the certified 1215-tiling of the equilateral triangle by `1890 * (3, 5, 7)`. -/
theorem hyp_1215 : ∃ (N : ℕ) (D : CongruentDissection N) (α : ℝ),
    D.model.TwoPiThreeData α (1890 * 3) (1890 * 5) (1890 * 7) ∧ ¬ CommAngles D.model ∧ (∀ k, D.target.angleAt k = Real.pi / 3) := by
  refine ⟨_, Erdos634.Draft.G3CEqui135Control.D, α, data, ?_, t_angle⟩
  intro hc
  obtain ⟨q, hq⟩ := (commAngles_iff _).1 hc (σm 0)
  exact α_irr ⟨q, hq⟩

/-- witness: the conclusion of `z_t52` on the 1215-tiling (sides `3 : 5 : 7`). -/
theorem witness_1215_t52 : Comm (1890 * 3) (1890 * 5) ∧ Comm (1890 * 3) (1890 * 7) ∧ Comm (1890 * 5) (1890 * 7) := by
  obtain ⟨N, D, α, data, hnc, hE⟩ := hyp_1215
  exact z_t52 D data hnc hE

end Erdos634.Draft.Wk24Z52Print

#print axioms Erdos634.Draft.Wk24Z52Print.comm_of_comm_comm
#print axioms Erdos634.Draft.Wk24Z52Print.notSim_of_equilateral
#print axioms Erdos634.Draft.Wk24Z52Print.z_t52
#print axioms Erdos634.Draft.Wk24Z52Print.hyp_1215
#print axioms Erdos634.Draft.Wk24Z52Print.witness_1215_t52
