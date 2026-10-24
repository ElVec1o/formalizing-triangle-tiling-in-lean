import Mathlib
import Erdos634.Draft.TheoremP6
import Erdos634.Draft.LaczFormalSWWExist

/-!
# Beeson map, batch 25a: R-T42 (Beeson-Rosu, main theorem, N prime), both halves

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229), Beeson-Rosu (Theorem 42; Theorem 5, Corollary 6), Snover-Waiveris-Williams
(existence: `N = a^2 + b^2`, `N = 3 m^2`), Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed statement: for `N` prime, a triangle can be cut into `N` congruent triangles iff `N = 2`, `N = 3` or `N = 1 (mod 4)`.
`r_t42` states exactly that, with `CongruentDissection N` as "a triangle cut into N congruent triangles".
Necessity: `N` odd prime has `N % 4 = 1` or `3`; the case `N % 4 = 3`, `N > 3` is `TheoremP6.theoremP_6` (internal audit 2026-10-06, no outside
check).  Existence: `N = 2 = 1^2+1^2`, `N = 3 = 3 * 1^2`, and `N = 1 (mod 4)` prime is `a^2 + b^2` with `a, b > 0` (Fermat, Mathlib
`Nat.Prime.sq_add_sq`), realized by `sww_sumsq_exists`.  No hypothesis is vacuous: the dissections are built, not assumed.
-/

namespace Erdos634.Draft.BeesonMap25a

open Erdos634.Geometry Erdos634.Draft.LaczFormal

/-- a prime `p` with `p % 4 ≠ 3` is `a*a + b*b` with `a, b > 0`. -/
theorem prime_sumsq_pos {p : ℕ} (hp : p.Prime) (h : p % 4 ≠ 3) : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = a * a + b * b := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq h
  have hpos : ∀ x y : ℕ, x ^ 2 + y ^ 2 = p → x = 0 → False := by
    intro x y hxy hx
    subst hx
    have : y * y = p := by nlinarith
    have hy : y ∣ p := ⟨y, this.symm⟩
    rcases (Nat.dvd_prime hp).mp hy with h1 | h1
    · subst h1; simp at this; exact hp.one_lt.ne' this.symm
    · subst h1; nlinarith [hp.two_le]
  have ha : 0 < a := Nat.pos_of_ne_zero (fun h0 => hpos a b hab h0)
  have hb : 0 < b := Nat.pos_of_ne_zero (fun h0 => hpos b a (by linarith) h0)
  exact ⟨a, b, ha, hb, by nlinarith⟩

/-- Printed Beeson-Rosu Theorem 42 (`R-T42`): for `N` prime, a triangle can be cut into `N` congruent triangles iff `N = 2`, `N = 3`,
or `N = 1 (mod 4)`. -/
theorem r_t42 {N : ℕ} (hN : N.Prime) :
    Nonempty (CongruentDissection N) ↔ (N = 2 ∨ N = 3 ∨ N % 4 = 1) := by
  constructor
  · rintro ⟨D⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨h2, h3, h1⟩ := hcon
    have hodd : N % 2 = 1 := by
      rcases hN.eq_two_or_odd with h | h
      · exact absurd h h2
      · exact h
    have h34 : N % 4 = 3 := by omega
    exact Erdos634.Draft.TheoremP6.theoremP_6 N D hN h34 (by have := hN.two_le; omega)
  · rintro (h | h | h)
    · subst h
      obtain ⟨D, -, -⟩ := sww_sumsq_exists 1 1 (by norm_num) (by norm_num)
      exact ⟨D⟩
    · subst h
      obtain ⟨D, -, -⟩ := sww_three_exists 1 (by norm_num)
      exact ⟨D⟩
    · obtain ⟨a, b, ha, hb, hab⟩ := prime_sumsq_pos hN (by omega)
      obtain ⟨D, -, -⟩ := sww_sumsq_exists a b ha hb
      rw [hab]
      exact ⟨D⟩

/-- witnesses: each of the three existence branches fires (`N = 2`, `3`, `13`), and `N = 7` is excluded. -/
theorem r_t42_wit : Nonempty (CongruentDissection 2) ∧ Nonempty (CongruentDissection 3) ∧ Nonempty (CongruentDissection 13)
    ∧ ¬ Nonempty (CongruentDissection 7) := by
  refine ⟨(r_t42 (by norm_num)).2 (Or.inl rfl), (r_t42 (by norm_num)).2 (Or.inr (Or.inl rfl)),
    (r_t42 (by norm_num)).2 (Or.inr (Or.inr (by norm_num))), ?_⟩
  intro h
  have := (r_t42 (N := 7) (by norm_num)).1 h
  omega

end Erdos634.Draft.BeesonMap25a

#print axioms Erdos634.Draft.BeesonMap25a.r_t42
#print axioms Erdos634.Draft.BeesonMap25a.r_t42_wit
