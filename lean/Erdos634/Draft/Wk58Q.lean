import Mathlib

/-!
# Wk58Q: the rational scales of the construction (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335: "Let `p_i` and `q` be positive integers such that `r_i = p_i / q`", every triangle of rational ratio is dissected into `p_i^2` copies).

`scales`: for `q = r/t` and `rho = a/b` (positive naturals) with `q^{k-1} <= rho`, `k >= 1`, there are naturals `n0, p, m, nn` with
`nn i = q^i n0` (`i <= k`), `p q = (1 + q^k) n0`, `m = (rho - q^{k-1}) n0` (so `m = 0` iff `rho = q^{k-1}`).
Here `n0` is the number of unit tiles along `V_0 V_1`, `p` the number of cells along `V_0 W`, `m` the number of cells along `W V_k`.
-/

namespace Erdos634.Draft.Wk58

theorem scales (k : ℕ) (hk : 1 ≤ k) (r t a b : ℕ) (hr : 0 < r) (ht : 0 < t) (ha : 0 < a) (hb : 0 < b)
    (hρ : ((r : ℝ) / t) ^ (k - 1) ≤ (a : ℝ) / b) :
    ∃ (n0 p m : ℕ) (nn : ℕ → ℕ), 1 ≤ n0 ∧ 1 ≤ p ∧ (∀ i ≤ k, (nn i : ℝ) = ((r : ℝ) / t) ^ i * n0) ∧
      (p : ℝ) * ((r : ℝ) / t) = (1 + ((r : ℝ) / t) ^ k) * n0 ∧ (m : ℝ) = ((a : ℝ) / b - ((r : ℝ) / t) ^ (k - 1)) * n0 := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hk' : k - 1 + 1 = k := by omega
  have hle : r ^ k * t ^ 2 * b ≤ a * r * t ^ (k + 1) := by
    have h1 : ((r : ℝ) / t) ^ (k - 1) * b ≤ a := by
      have := mul_le_mul_of_nonneg_right hρ hbR.le
      rwa [div_mul_cancel₀ _ hbR.ne'] at this
    rw [div_pow] at h1
    have h2 : (r : ℝ) ^ (k - 1) * b ≤ a * (t : ℝ) ^ (k - 1) := by
      have htp : (0 : ℝ) < (t : ℝ) ^ (k - 1) := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ htp] at h1
      exact h1
    have h3 : (r : ℝ) ^ k * (t : ℝ) ^ 2 * b ≤ a * r * (t : ℝ) ^ (k + 1) := by
      have e1 : (r : ℝ) ^ k = (r : ℝ) ^ (k - 1) * r := by rw [← pow_succ, hk']
      have e2 : (t : ℝ) ^ (k + 1) = (t : ℝ) ^ (k - 1) * (t : ℝ) ^ 2 := by rw [← pow_add]; congr 1; omega
      rw [e1, e2]
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (r : ℝ) * (t : ℝ) ^ 2)]
    exact_mod_cast h3
  refine ⟨r * t ^ (k + 1) * b, (t ^ k + r ^ k) * t ^ 2 * b, a * r * t ^ (k + 1) - r ^ k * t ^ 2 * b,
    fun i => r ^ (i + 1) * t ^ (k + 1 - i) * b, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 < r * t ^ (k + 1) * b := by positivity
    omega
  · have : 0 < (t ^ k + r ^ k) * t ^ 2 * b := by positivity
    omega
  · intro i hi
    have e : (t : ℝ) ^ (k + 1) = (t : ℝ) ^ (k + 1 - i) * (t : ℝ) ^ i := by rw [← pow_add]; congr 1; omega
    push_cast
    rw [div_pow, e]
    field_simp
    ring
  · push_cast
    have e : (t : ℝ) ^ (k + 1) = (t : ℝ) ^ k * t := by rw [pow_succ]
    rw [div_pow, e]
    field_simp
  · rw [Nat.cast_sub hle]
    push_cast
    have e1 : (r : ℝ) ^ k = (r : ℝ) ^ (k - 1) * r := by rw [← pow_succ, hk']
    have e2 : (t : ℝ) ^ (k + 1) = (t : ℝ) ^ (k - 1) * (t : ℝ) ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [div_pow, e1, e2]
    field_simp

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.scales
