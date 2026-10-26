-- Draft/LaczFormalDM140T51d8.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1 for SIMILAR pieces, rational angles, assembled modulo the conjugate-tiling data:
--   `thm51_modulo_conj` [audit CH4 N2: NOT in this file, which has only `nat_eq_of_real` and `gcd_perm`; `thm51_modulo_conj` is in T51d9, `thm51_modulo_conjP` in T51i8].  Input: the data of the front lemma `thm51_front` (tile angles m, target angles A = sum c m, vertex condition `hvc`,
--   now carrying an abstract "is a tile-vertex vector" predicate `Rz`), a common denominator n with m_l = na_l pi / n, gcd(na) = 1, and
--   the remaining hypotheses (listed in the theorem docstring).  Output: the printed conclusion `Out` (i)-(vi), or the case E1 (alpha = pi/4, p = 4, q = 0, T isosceles right).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51d7

namespace Erdos634.Draft.LaczFormal4
namespace T51d

theorem nat_eq_of_real {n L R : ℕ} (hn : 0 < n) (h : (L : ℝ) * (Real.pi / n) = (R : ℝ) * Real.pi) : L = R * n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hpi := Real.pi_pos
  have h2 : (L : ℝ) = R * n := by
    field_simp at h
    first | linarith | nlinarith [h, hpi]
  exact_mod_cast h2

theorem gcd_perm {x : Fin 3 → ℕ} (h : Nat.gcd (x 0) (Nat.gcd (x 1) (x 2)) = 1) (a b ℓ : Fin 3) (hab : a ≠ b)
    (hal : a ≠ ℓ) (hbl : b ≠ ℓ) : Nat.gcd (x a) (Nat.gcd (x b) (x ℓ)) = 1 := by
  have hcov : ∀ i : Fin 3, i = a ∨ i = b ∨ i = ℓ := by
    revert hab hal hbl; revert a b ℓ; decide
  have hd : Nat.gcd (x a) (Nat.gcd (x b) (x ℓ)) ∣ x 0 ∧ Nat.gcd (x a) (Nat.gcd (x b) (x ℓ)) ∣ x 1 ∧
      Nat.gcd (x a) (Nat.gcd (x b) (x ℓ)) ∣ x 2 := by
    have h1 : Nat.gcd (x a) (Nat.gcd (x b) (x ℓ)) ∣ x a := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (x a) (Nat.gcd (x b) (x ℓ)) ∣ x b := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have h3 : Nat.gcd (x a) (Nat.gcd (x b) (x ℓ)) ∣ x ℓ := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
    refine ⟨?_, ?_, ?_⟩ <;> [rcases hcov 0 with e | e | e; rcases hcov 1 with e | e | e; rcases hcov 2 with e | e | e] <;>
      rw [e] <;> assumption
  have := Nat.dvd_gcd hd.1 (Nat.dvd_gcd hd.2.1 hd.2.2)
  rw [h] at this
  exact Nat.eq_one_of_dvd_one this

end T51d
end Erdos634.Draft.LaczFormal4
