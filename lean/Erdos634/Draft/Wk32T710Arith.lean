import Mathlib

/-!
# Wk32: the arithmetic of Beeson 1206.1974 v9, proof of Theorem 7.10 (ii), "only if", irrational branch

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v9, Theorem 7.10 and its proof), Beeson-Rosu, Laczkovich, Zhang, Paliy.

Pure arithmetic, no geometry.  In the normal position `c = 1` (legs `a = x lambda`, `b = z lambda`, `x z` rational, `N = 2 lambda^2`),
the printed proof rescales to `a = e, b = f, c = w` and shows `N/2 = t^2 (e^2 + f^2)` with `t` an integer.  Here it is done directly on the data:

* `s` = number of `c` edges on `AC` (`|AC| = s`, and `|AC| = 2 a lambda`, so `s = x N`);
* `n_a, n_b` = numbers of `a`, `b` edges on `AB` (`lambda = n_a a + n_b b`, so `n_a x + n_b z = 1`);
* `a^2 + b^2 = 1` gives `(x^2 + z^2) N = 2`; `N` even.

Conclusion: `N = 2 t^2 (e^2 + f^2)` with `e/f = x/z` in lowest terms, `t >= 1` an integer.  (The printed parity argument "`h = 2` gives `N` odd" is replaced
by `4 does not divide e^2 + f^2` for coprime `e, f`.)
-/

namespace Erdos634.Wk32

theorem not_four_dvd_sq_add {e f : ℕ} (h : Nat.Coprime e f) : ¬ 4 ∣ e ^ 2 + f ^ 2 := by
  intro h4
  have he : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3 := by omega
  have hf : f % 4 = 0 ∨ f % 4 = 1 ∨ f % 4 = 2 ∨ f % 4 = 3 := by omega
  have h4' : (e ^ 2 + f ^ 2) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
  have hboth : e % 2 = 0 ∧ f % 2 = 0 := by
    rcases he with he | he | he | he <;> rcases hf with hf | hf | hf | hf <;>
      simp [Nat.add_mod, Nat.pow_mod, he, hf] at h4' ⊢ <;> omega
  have h2e : 2 ∣ e := Nat.dvd_of_mod_eq_zero hboth.1
  have h2f : 2 ∣ f := Nat.dvd_of_mod_eq_zero hboth.2
  have := Nat.dvd_gcd h2e h2f
  rw [h] at this
  omega

/-- the integer core: `s X = e N`, `(e^2 + f^2) N = 2 X^2`, `e, f` coprime, `N` even  =>  `N = 2 t^2 (e^2 + f^2)`. -/
theorem t710_int_core {e f s X N : ℕ} (hef : Nat.Coprime e f) (he : 0 < e) (hX : 0 < X) (hN : 0 < N) (hNe : Even N)
    (h1 : s * X = e * N) (h2 : (e ^ 2 + f ^ 2) * N = 2 * X ^ 2) :
    ∃ t : ℕ, 0 < t ∧ N = 2 * t ^ 2 * (e ^ 2 + f ^ 2) := by
  have hW : 0 < e ^ 2 + f ^ 2 := by positivity
  -- W s = 2 e X
  have h3 : (e ^ 2 + f ^ 2) * s = 2 * e * X := by
    have : ((e ^ 2 + f ^ 2) * s) * X = (2 * e * X) * X := by
      calc ((e ^ 2 + f ^ 2) * s) * X = (e ^ 2 + f ^ 2) * (s * X) := by ring
        _ = e * ((e ^ 2 + f ^ 2) * N) := by rw [h1]; ring
        _ = (2 * e * X) * X := by rw [h2]; ring
    exact Nat.eq_of_mul_eq_mul_right hX this
  -- e coprime to W
  have hcop : Nat.Coprime e (e ^ 2 + f ^ 2) := by
    have h5 : Nat.Coprime e (f ^ 2) := Nat.Coprime.pow_right 2 hef
    have : e ^ 2 + f ^ 2 = f ^ 2 + e * e := by ring
    rw [this, Nat.coprime_add_mul_right_right]
    exact h5
  have hes : e ∣ s := by
    have : e ∣ (e ^ 2 + f ^ 2) * s := ⟨2 * X, by rw [h3]; ring⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop this)
  obtain ⟨s', rfl⟩ := hes
  have h4 : (e ^ 2 + f ^ 2) * s' = 2 * X := by
    have : e * ((e ^ 2 + f ^ 2) * s') = e * (2 * X) := by
      calc e * ((e ^ 2 + f ^ 2) * s') = (e ^ 2 + f ^ 2) * (e * s') := by ring
        _ = 2 * e * X := h3
        _ = e * (2 * X) := by ring
    exact Nat.eq_of_mul_eq_mul_left he this
  -- 2 N = W s'^2
  have h6 : 2 * N = (e ^ 2 + f ^ 2) * s' ^ 2 := by
    have : (e ^ 2 + f ^ 2) * (2 * N) = (e ^ 2 + f ^ 2) * ((e ^ 2 + f ^ 2) * s' ^ 2) := by
      calc (e ^ 2 + f ^ 2) * (2 * N) = 2 * ((e ^ 2 + f ^ 2) * N) := by ring
        _ = 2 * (2 * X ^ 2) := by rw [h2]
        _ = (2 * X) ^ 2 := by ring
        _ = ((e ^ 2 + f ^ 2) * s') ^ 2 := by rw [h4]
        _ = (e ^ 2 + f ^ 2) * ((e ^ 2 + f ^ 2) * s' ^ 2) := by ring
    exact Nat.eq_of_mul_eq_mul_left hW this
  -- s' even
  obtain ⟨m, hm⟩ := hNe
  have hs'even : Even s' := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    obtain ⟨k, hk⟩ := hodd
    have hk2 : (e ^ 2 + f ^ 2) * s' ^ 2 = 4 * ((e ^ 2 + f ^ 2) * (k ^ 2 + k)) + (e ^ 2 + f ^ 2) := by
      rw [hk]; ring
    apply not_four_dvd_sq_add hef
    omega
  obtain ⟨t, ht⟩ := hs'even
  refine ⟨t, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; simp at ht; subst ht; simp at h6; omega
    · exact h0
  · have : 2 * N = 2 * (2 * t ^ 2 * (e ^ 2 + f ^ 2)) := by
      rw [h6, ht]; ring
    omega

end Erdos634.Wk32

#print axioms Erdos634.Wk32.not_four_dvd_sq_add
#print axioms Erdos634.Wk32.t710_int_core
