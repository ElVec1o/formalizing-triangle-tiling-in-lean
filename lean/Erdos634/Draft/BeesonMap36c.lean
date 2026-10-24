import Mathlib
import Erdos634.Draft.BeesonMap18a
import Erdos634.Draft.BeesonMap24c

/-!
# Beeson 1206.1974 v7, Theorem 7.6 / 7.8 (rational angle branch): the arithmetic and the angle list (batch 36c)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 4.3, Theorem 7.6), Beeson-Rosu, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Pure arithmetic, no tilings:
* `quad_sqrt`: `sqrt r = x lam + y` (`r` prime, `lam` irrational, `2 lam^2 = N`) forces `y = 0`, `x != 0`, `N x^2 = 2 r`;
* `isSquare_of_N2`: `N x^2 = 4` gives `IsSquare N`;  `six_of_N3`: `N x^2 = 6` gives `N = 6 k^2`;
* `quad_minpoly`: `a = x lam + y` has `IsIntegral` and minimal polynomial of degree at most `2`;
* `alpha_cases`: `alpha = q pi` (`0 < alpha < pi/2`) with `sin alpha`, `cos alpha` both of degree at most `2` forces
  `alpha in {pi/3, pi/4, pi/6}` (this is `BeesonMap18a.lemma43_both` plus the bound `4 m < n`);
* `half_cases`: `alpha = q pi`, `sin(alpha)^2 = N / (2 p^2)`, `lam` irrational: `N = p^2` or `N = 6 m^2`.
-/

open scoped Classical

namespace Erdos634.BeesonMap36

theorem six_of_sq {N m : ℕ} (h : 6 * N = m * m) : ∃ k : ℕ, N = 6 * k ^ 2 := by
  have h2 : 2 ∣ m * m := ⟨3 * N, by omega⟩
  have h3 : 3 ∣ m * m := ⟨2 * N, by omega⟩
  have h2' : 2 ∣ m := (Nat.Prime.dvd_mul Nat.prime_two).mp h2 |>.elim id id
  have h3' : 3 ∣ m := (Nat.Prime.dvd_mul Nat.prime_three).mp h3 |>.elim id id
  have h6 : 6 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num : Nat.Coprime 2 3) h2' h3'
  obtain ⟨k, rfl⟩ := h6
  refine ⟨k, ?_⟩
  have : 6 * N = 6 * (6 * k ^ 2) := by rw [h]; ring
  exact Nat.eq_of_mul_eq_mul_left (by norm_num) this

theorem quad_sqrt {lam : ℝ} {N : ℕ} (hirr : Irrational lam) (hlam : 2 * lam ^ 2 = N) {x y : ℚ} {r : ℕ}
    (hr : r.Prime) (h : Real.sqrt r = x * lam + y) :
    x ≠ 0 ∧ y = 0 ∧ (N : ℚ) * x ^ 2 = 2 * r := by
  have hsq : (r : ℝ) = x ^ 2 * (N / 2) + y ^ 2 + 2 * x * y * lam := by
    have h1 : Real.sqrt r ^ 2 = r := Real.sq_sqrt (by positivity)
    rw [h] at h1
    have : lam ^ 2 = N / 2 := by linarith
    nlinarith [this]
  have hxy : x * y = 0 := by
    by_contra hne
    apply hirr
    have hne' : (2 * (x : ℝ) * y) ≠ 0 := by
      have h1 : ((x * y : ℚ) : ℝ) ≠ 0 := by exact_mod_cast hne
      push_cast at h1
      intro h0; apply h1; linarith
    have hlamq : lam = ((r : ℝ) - x ^ 2 * (N / 2) - y ^ 2) / (2 * x * y) := by
      rw [eq_div_iff hne']
      linear_combination (-1 : ℝ) * hsq
    refine ⟨((r : ℚ) - x ^ 2 * (N / 2) - y ^ 2) / (2 * x * y), ?_⟩
    push_cast
    exact hlamq.symm
  have hx : x ≠ 0 := by
    intro hx0
    subst hx0
    apply (Nat.Prime.irrational_sqrt hr)
    refine ⟨y, ?_⟩
    rw [h]; simp
  have hy : y = 0 := by
    rcases mul_eq_zero.mp hxy with h0 | h0
    · exact absurd h0 hx
    · exact h0
  refine ⟨hx, hy, ?_⟩
  subst hy
  have : (r : ℝ) = x ^ 2 * (N / 2) := by simpa using hsq
  have : ((N : ℚ) * x ^ 2 : ℚ) = ((2 * r : ℚ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

theorem isSquare_of_N2 {N : ℕ} {x : ℚ} (hx : x ≠ 0) (h : (N : ℚ) * x ^ 2 = 2 * (2 : ℕ)) : IsSquare N := by
  rw [← Rat.isSquare_natCast_iff]
  refine ⟨2 / x, ?_⟩
  push_cast at h
  field_simp
  linarith

theorem six_of_N3 {N : ℕ} {x : ℚ} (hx : x ≠ 0) (h : (N : ℚ) * x ^ 2 = 2 * (3 : ℕ)) : ∃ k : ℕ, N = 6 * k ^ 2 := by
  have : IsSquare (6 * N) := by
    rw [← Rat.isSquare_natCast_iff]
    refine ⟨6 / x, ?_⟩
    push_cast at h ⊢
    field_simp
    linarith
  obtain ⟨m, hm⟩ := this
  exact six_of_sq hm

open Polynomial in
theorem quad_minpoly {lam : ℝ} {N : ℕ} (hlam : 2 * lam ^ 2 = N) {a : ℝ} {x y : ℚ} (ha : a = x * lam + y) :
    IsIntegral ℚ a ∧ (minpoly ℚ a).natDegree ≤ 2 := by
  set p : ℚ[X] := X ^ 2 - C (2 * y) * X + C (y ^ 2 - x ^ 2 * (N / 2)) with hp
  have hmon : p.Monic := by rw [hp]; monicity!
  have hdeg : p.natDegree = 2 := by rw [hp]; compute_degree!
  have hroot : aeval a p = 0 := by
    have h1 : aeval a p = a ^ 2 - 2 * y * a + (y ^ 2 - x ^ 2 * (N / 2)) := by simp [hp]
    rw [h1, ha]
    have : lam ^ 2 = N / 2 := by linarith
    push_cast
    nlinarith [this]
  have hint : IsIntegral ℚ a := ⟨p, hmon, by rw [← Polynomial.aeval_def]; exact hroot⟩
  refine ⟨hint, ?_⟩
  have hle := minpoly.degree_le_of_ne_zero ℚ a hmon.ne_zero hroot
  have := Polynomial.natDegree_le_natDegree hle
  rw [hdeg] at this
  exact this

theorem alpha_cases {α : ℝ} (q : ℚ) (hq : α = q * Real.pi) (h0 : 0 < α) (h2 : α < Real.pi / 2)
    (hsi : IsIntegral ℚ (Real.sin α)) (hsd : (minpoly ℚ (Real.sin α)).natDegree ≤ 2)
    (hci : IsIntegral ℚ (Real.cos α)) (hcd : (minpoly ℚ (Real.cos α)).natDegree ≤ 2) :
    α = Real.pi / 3 ∨ α = Real.pi / 4 ∨ α = Real.pi / 6 := by
  have hpi := Real.pi_pos
  have hq0 : (0 : ℚ) < q := by
    by_contra hle
    push_neg at hle
    have : (q : ℝ) ≤ 0 := by exact_mod_cast hle
    nlinarith
  set r : ℚ := q / 2 with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hnum : 0 < r.num := Rat.num_pos.mpr hr0
  set m : ℕ := r.num.natAbs with hm
  set n : ℕ := r.den with hn
  have hn0 : 0 < n := r.den_pos
  have hcop : Nat.Coprime m n := r.reduced
  have hm1 : 1 ≤ m := by rw [hm]; omega
  have hmz : (m : ℤ) = r.num := by rw [hm]; exact Int.natAbs_of_nonneg hnum.le
  have hrR : (r : ℝ) = (m : ℝ) / (n : ℝ) := by
    have h1 : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
      exact_mod_cast (Rat.num_div_den r).symm
    rw [h1, ← hmz]; simp [hn]
  have key : α = 2 * (m : ℝ) * Real.pi / (n : ℝ) := by
    have : (q : ℝ) = 2 * (r : ℝ) := by rw [hr]; push_cast; ring
    rw [hq, this, hrR]; ring
  rw [key] at hsi hsd hci hcd
  have hlist := Erdos634.Draft.BeesonMap18a.lemma43_both m n hn0 hcop hci hcd hsi hsd
  have hlt : 4 * m < n := by
    rw [key] at h2
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_lt_iff₀ hn0'] at h2
    have : (4 * m : ℝ) < n := by nlinarith
    exact_mod_cast this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlist
  rcases hlist with h | h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · have hm1' : m = 1 := by omega
    have hn' : (n : ℝ) = 6 := by exact_mod_cast h
    have hm' : (m : ℝ) = 1 := by exact_mod_cast hm1'
    left; rw [key, hn', hm']; ring
  · have hm1' : m = 1 := by omega
    have hn' : (n : ℝ) = 8 := by exact_mod_cast h
    have hm' : (m : ℝ) = 1 := by exact_mod_cast hm1'
    right; left; rw [key, hn', hm']; ring
  · have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with hm1' | hm2'
    · have hn' : (n : ℝ) = 12 := by exact_mod_cast h
      have hm' : (m : ℝ) = 1 := by exact_mod_cast hm1'
      right; right; rw [key, hn', hm']; ring
    · exfalso
      rw [hm2', h] at hcop
      exact absurd hcop (by decide)

theorem half_cases {lam : ℝ} {N p : ℕ} (hirr : Irrational lam) (hlam0 : 0 < lam) (hlam : 2 * lam ^ 2 = N)
    {α : ℝ} (q : ℚ) (hq : α = q * Real.pi) (h0 : 0 < α) (h2 : α < Real.pi / 2) (hp : 0 < p)
    (hs : Real.sin α = lam / p) : IsSquare N ∨ ∃ k : ℕ, N = 6 * k ^ 2 := by
  have hpi := Real.pi_pos
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hc2 : Real.cos (2 * α) = 1 - (N : ℝ) / (p : ℝ) ^ 2 := by
    rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq α, hs]
    have : lam ^ 2 = N / 2 := by linarith
    field_simp
    nlinarith [this]
  have hmem := niven (θ := 2 * α) ⟨2 * q, by rw [hq]; push_cast; ring⟩ ⟨1 - (N : ℚ) / (p : ℚ) ^ 2, by rw [hc2]; push_cast; ring⟩
  have hlt1 : Real.cos (2 * α) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * α) le_rfl (by linarith) (by linarith)
    simpa using this
  have hgt1 : -1 < Real.cos (2 * α) := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 2 * α) (y := Real.pi) (by linarith) le_rfl (by linarith)
    simpa using this
  rw [hc2] at hmem hlt1 hgt1
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
  rcases hmem with h | h | h | h | h
  · exfalso; linarith
  · -- 2N = 3 p^2
    right
    have h1 : (N : ℝ) / (p : ℝ) ^ 2 = 3 / 2 := by linarith
    have h3 := (div_eq_iff hp2.ne').mp h1
    have h3' : 2 * N = 3 * p ^ 2 := by
      have : (2 * N : ℝ) = 3 * (p : ℝ) ^ 2 := by linarith
      exact_mod_cast this
    have hd : 2 ∣ 3 * p ^ 2 := h3' ▸ dvd_mul_right 2 N
    have hd2 : 2 ∣ p := by
      rcases (Nat.Prime.dvd_mul Nat.prime_two).mp hd with h | h
      · omega
      · exact Nat.prime_two.dvd_of_dvd_pow h
    obtain ⟨k, rfl⟩ := hd2
    refine ⟨k, ?_⟩
    have : 2 * N = 2 * (6 * k ^ 2) := by rw [h3']; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
  · -- N = p^2
    left
    have h1 : (N : ℝ) / (p : ℝ) ^ 2 = 1 := by linarith
    have h3 := (div_eq_iff hp2.ne').mp h1
    refine ⟨p, ?_⟩
    have : (N : ℝ) = (p * p : ℕ) := by push_cast; nlinarith
    exact_mod_cast this
  · -- 2N = p^2: lam rational
    exfalso
    have h1 : (N : ℝ) / (p : ℝ) ^ 2 = 1 / 2 := by linarith
    have h3 := (div_eq_iff hp2.ne').mp h1
    apply hirr
    refine ⟨(p : ℚ) / 2, ?_⟩
    have hl2 : lam ^ 2 = ((p : ℝ) / 2) ^ 2 := by
      have : lam ^ 2 = N / 2 := by linarith
      rw [this]; nlinarith
    have := (pow_left_inj₀ hlam0.le (by positivity) two_ne_zero).mp hl2
    push_cast; linarith
  · exfalso; linarith

end Erdos634.BeesonMap36
