import Mathlib
import Erdos634.Draft.LaczFormalSWWExist

/-!
# BRPFOwn1: the converse half of the printed Theorem 42 (Beeson-Rosu), OWN ROUTE (no `theoremP_6`)

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Theorem 42, "Right to left"), Snover, Waiveris and Williams (the reptilings `N = a^2 + b^2`, `N = 3 m^2`), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

Printed (right to left): if `N = 2`, divide an isosceles triangle in two by its altitude; if `N = 3` the 30-60-90 triangle is 3-tiled; if `N > 3`, `N = 1 (mod 4)`, then `N = e^2 + f^2` and the right triangle with legs `e, f`
is reptiled by `N` copies of itself.  Lean: `sww_three_exists`, `sww_sumsq_exists` (construction in `LaczFormalSWWExist`), Fermat `Nat.Prime.sq_add_sq` (Mathlib).
This module does NOT import `TheoremP6`; its closure excludes `theoremP_6`, `RWStatementProof.rwStatement`, `BaseBetaFullUnc.basebeta_full_unc` (scan: `BRPFOwnDeps`).
-/

namespace Erdos634.Draft.BRPFOwn1

open Erdos634.Geometry Erdos634.Draft.LaczFormal

/-- a prime `p` with `p % 4 ≠ 3` is `a*a + b*b` with `a, b > 0` -/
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

/-- **Printed Theorem 42, right to left** (own route): a prime `N = 2`, `N = 3` or `N = 1 (mod 4)` is the tile count of some triangle. -/
theorem prime_tilings_converse {N : ℕ} (hN : N.Prime) (h : N = 2 ∨ N = 3 ∨ N % 4 = 1) :
    Nonempty (CongruentDissection N) := by
  rcases h with h | h | h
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

/-- witnesses: the three branches fire (`N = 2`, `3`, `13`) -/
theorem prime_tilings_converse_wit : Nonempty (CongruentDissection 2) ∧ Nonempty (CongruentDissection 3) ∧
    Nonempty (CongruentDissection 13) :=
  ⟨prime_tilings_converse (by norm_num) (Or.inl rfl), prime_tilings_converse (by norm_num) (Or.inr (Or.inl rfl)),
    prime_tilings_converse (by norm_num) (Or.inr (Or.inr (by norm_num)))⟩

end Erdos634.Draft.BRPFOwn1

#print axioms Erdos634.Draft.BRPFOwn1.prime_tilings_converse
#print axioms Erdos634.Draft.BRPFOwn1.prime_tilings_converse_wit
