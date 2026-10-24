import Mathlib

/-!
# Beeson, "Tilings of an isosceles triangle" (arXiv 1206.1974 v7), Lemma 11.9: the arithmetic core (internal working notes, an earlier work stream)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 11.9; arXiv 1206.2229), Rosu, Zhang, Laczkovich (DCG 48 (2012)),
Paliy.  Formalization debt, not progress on the /goal outcomes.

REPAIR OF A PRINTED GAP (see internal working notes).  The printed proof of Lemma 11.9 ends by "taking `x`, `y` to be two of the edges supported by `RP`" and
comparing with the edge `RP` of `T`; the facts "one is not `a`, one is not `b`" were proved for the edges supported by `AR`, not `RP`, and no relation between `|RP|` and
`|AR|` is stated.  The repair used here does not use the edges on `RP` at all.  Put `A` at the base angle `alpha` (`cos alpha = c/(2a) = m/(2k)`), the tile `T = P Q R` with
`P`, `Q` on the base `AC` (`P` nearer `A`) and `R` on the leg `AB`.  Write `x = |AP|`, `s = |AR|` in units of the tile scale `t` (both are sums of tile edges, hence
integers) and `(l, q, n) = (|PR|, |PQ|, |QR|)`, a permutation of `(a, b, c) = (k^2, m^2-k^2, km)`.  The law of cosines in `APR` and `AQR` gives the two integer equations
`E1: k s^2 + k x^2 = m s x + k l^2`, `E2: k s^2 + k (x+q)^2 = m s (x+q) + k n^2`.
`l119_arith`: for `x, s > 0` the only solution of `E1, E2` with `(l,q,n)` a permutation of `(a,b,c)` is `l = a`, `x = a`, `s = c` (the other five permutations give a non-integer
`x` or `s` because `k | m^3` is impossible, or `x <= 0`).  `l119_x_ne_a`: `x = a` is impossible if `x` is a sum of tile edges whose first edge is not an `a` edge.
-/

namespace Erdos634.Draft.BeesonRF22A

/-- `k >= 2`, `gcd(k, m) = 1`: `k` does not divide `m^3`... in the shapes we need. -/
theorem not_dvd_pow {k m : ℤ} (hk : 2 ≤ k) (hc : IsCoprime k m) (n : ℕ) (hn : 1 ≤ n) : ¬ k ∣ m ^ n := by
  intro h
  have h1 : IsCoprime k (m ^ n) := hc.pow_right
  have h2 : IsUnit k := h1.isUnit_of_dvd' (dvd_refl k) h
  have := Int.isUnit_iff.mp h2
  omega

theorem l119_arith (k m : ℤ) (hk : 2 ≤ k) (hkm : k < m) (hm2 : m < 2 * k) (hcop : IsCoprime k m)
    (x s l q n : ℤ) (hx : 0 < x) (hs : 0 < s)
    (hperm : (l = k ^ 2 ∧ q = m ^ 2 - k ^ 2 ∧ n = k * m) ∨ (l = k ^ 2 ∧ q = k * m ∧ n = m ^ 2 - k ^ 2) ∨
      (l = m ^ 2 - k ^ 2 ∧ q = k ^ 2 ∧ n = k * m) ∨ (l = m ^ 2 - k ^ 2 ∧ q = k * m ∧ n = k ^ 2) ∨
      (l = k * m ∧ q = k ^ 2 ∧ n = m ^ 2 - k ^ 2) ∨ (l = k * m ∧ q = m ^ 2 - k ^ 2 ∧ n = k ^ 2))
    (E1 : k * s ^ 2 + k * x ^ 2 = m * s * x + k * l ^ 2)
    (E2 : k * s ^ 2 + k * (x + q) ^ 2 = m * s * (x + q) + k * n ^ 2) :
    l = k ^ 2 ∧ x = k ^ 2 ∧ s = k * m := by
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  have hmm : 0 < m ^ 2 - k ^ 2 := by nlinarith
  have h2k : (2 * k - m) * (2 * k + m) ≠ 0 := by
    apply mul_ne_zero <;> omega
  have hnk1 : ¬ k ∣ m := fun h => by simpa using not_dvd_pow hk hcop 1 le_rfl (by simpa using h)
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- (a, b, c)
    have hlin : m * s = k * (m ^ 2 - 2 * k ^ 2 + 2 * x) := by
      have hD : (m ^ 2 - k ^ 2) * (k * (m ^ 2 - 2 * k ^ 2 + 2 * x) - m * s) = 0 := by linear_combination E2 - E1
      have := (mul_eq_zero.mp hD).resolve_left hmm.ne'
      linarith
    have hQ : k * ((2 * k - m) * (2 * k + m)) * ((x - k ^ 2) * (x - k ^ 2 + m ^ 2)) = 0 := by
      linear_combination m ^ 2 * E1 - (k * (m * s + k * (m ^ 2 - 2 * k ^ 2 + 2 * x)) - m ^ 2 * x) * hlin
    have hne : k * ((2 * k - m) * (2 * k + m)) ≠ 0 := mul_ne_zero hk0.ne' h2k
    have h3 := (mul_eq_zero.mp hQ).resolve_left hne
    rcases mul_eq_zero.mp h3 with h | h
    · refine ⟨rfl, by linarith, ?_⟩
      have hxx : x = k ^ 2 := by linarith
      subst hxx
      have : m * s = m * (k * m) := by rw [hlin]; ring
      exact mul_left_cancel₀ hm0.ne' this
    · exfalso; nlinarith
  · -- (a, c, b)
    have hlin : m * s = 3 * k ^ 2 * m + 2 * k * x - m ^ 3 := by
      have hD : (k * m) * (3 * k ^ 2 * m + 2 * k * x - m ^ 3 - m * s) = 0 := by linear_combination E2 - E1
      have := (mul_eq_zero.mp hD).resolve_left (mul_ne_zero hk0.ne' hm0.ne')
      linarith
    have hQ : ((2 * k - m) * (2 * k + m)) * ((k * m + x) * (2 * k ^ 2 * m + k * x - m ^ 3)) = 0 := by
      linear_combination m ^ 2 * E1 - (k * (m * s + (3 * k ^ 2 * m + 2 * k * x - m ^ 3)) - m ^ 2 * x) * hlin
    have h3 := (mul_eq_zero.mp hQ).resolve_left h2k
    have h4 : 2 * k ^ 2 * m + k * x - m ^ 3 = 0 := (mul_eq_zero.mp h3).resolve_left (by positivity)
    exfalso
    apply not_dvd_pow hk hcop 3 (by norm_num)
    exact ⟨x + 2 * k * m, by linear_combination (-1 : ℤ) * h4⟩
  · -- (b, a, c)
    have hlin : k * m * s = 2 * k ^ 4 - 3 * k ^ 2 * m ^ 2 + 2 * k ^ 2 * x + m ^ 4 := by
      have hD : k * (2 * k ^ 4 - 3 * k ^ 2 * m ^ 2 + 2 * k ^ 2 * x - k * m * s + m ^ 4) = 0 := by linear_combination E2 - E1
      have := (mul_eq_zero.mp hD).resolve_left hk0.ne'
      linarith
    have hQ : k * (((2 * k - m) * (2 * k + m)) * ((k ^ 2 - m ^ 2 + x) * (k ^ 4 - 2 * k ^ 2 * m ^ 2 + k ^ 2 * x + m ^ 4))) = 0 := by
      linear_combination (k * m) ^ 2 * E1 - (k * (k * m * s + (2 * k ^ 4 - 3 * k ^ 2 * m ^ 2 + 2 * k ^ 2 * x + m ^ 4)) - k * m ^ 2 * x) * hlin
    have h3 := (mul_eq_zero.mp hQ).resolve_left hk0.ne'
    have h4 := (mul_eq_zero.mp h3).resolve_left h2k
    rcases mul_eq_zero.mp h4 with h | h
    · exfalso
      have hxb : x = m ^ 2 - k ^ 2 := by linarith
      subst hxb
      have h5 : k * s = m * (m ^ 2 - k ^ 2) := by
        have : k * m * s = m * (m * (m ^ 2 - k ^ 2)) := by rw [hlin]; ring
        have : m * (k * s) = m * (m * (m ^ 2 - k ^ 2)) := by linear_combination this
        exact mul_left_cancel₀ hm0.ne' this
      apply not_dvd_pow hk hcop 3 (by norm_num)
      exact ⟨s + k * m, by linear_combination (-1 : ℤ) * h5⟩
    · exfalso; nlinarith [sq_nonneg (k ^ 2 - m ^ 2)]
  · -- (b, c, a)
    have hlin : m * s = -k ^ 2 * m + 2 * k * x + m ^ 3 := by
      have hD : (k * m) * (-k ^ 2 * m + 2 * k * x + m ^ 3 - m * s) = 0 := by linear_combination E2 - E1
      have := (mul_eq_zero.mp hD).resolve_left (mul_ne_zero hk0.ne' hm0.ne')
      linarith
    have hQ : x * ((2 * k - m) * (2 * k + m)) * (-k ^ 2 * m + k * x + m ^ 3) = 0 := by
      linear_combination m ^ 2 * E1 - (k * (m * s + (-k ^ 2 * m + 2 * k * x + m ^ 3)) - m ^ 2 * x) * hlin
    have h3 := (mul_eq_zero.mp hQ).resolve_left (mul_ne_zero hx.ne' h2k)
    exfalso; nlinarith
  · -- (c, a, b)
    have hlin : k * m * s = 3 * k ^ 2 * m ^ 2 + 2 * k ^ 2 * x - m ^ 4 := by
      have hD : k * (3 * k ^ 2 * m ^ 2 + 2 * k ^ 2 * x - k * m * s - m ^ 4) = 0 := by linear_combination E2 - E1
      have := (mul_eq_zero.mp hD).resolve_left hk0.ne'
      linarith
    have hQ : k * (((2 * k - m) * (2 * k + m)) * ((m ^ 2 + x) * (2 * k ^ 2 * m ^ 2 + k ^ 2 * x - m ^ 4))) = 0 := by
      linear_combination (k * m) ^ 2 * E1 - (k * (k * m * s + (3 * k ^ 2 * m ^ 2 + 2 * k ^ 2 * x - m ^ 4)) - k * m ^ 2 * x) * hlin
    have h3 := (mul_eq_zero.mp hQ).resolve_left hk0.ne'
    have h4 := (mul_eq_zero.mp h3).resolve_left h2k
    have h5 : 2 * k ^ 2 * m ^ 2 + k ^ 2 * x - m ^ 4 = 0 := (mul_eq_zero.mp h4).resolve_left (by positivity)
    exfalso
    apply not_dvd_pow hk hcop 4 (by norm_num)
    exact ⟨k * x + 2 * k * m ^ 2, by linear_combination (-1 : ℤ) * h5⟩
  · -- (c, b, a)
    have hlin : m * s = k * m ^ 2 + 2 * k * x := by
      have hD : (m ^ 2 - k ^ 2) * (k * m ^ 2 + 2 * k * x - m * s) = 0 := by linear_combination E2 - E1
      have := (mul_eq_zero.mp hD).resolve_left hmm.ne'
      linarith
    have hQ : k * x * ((2 * k - m) * (2 * k + m)) * (m ^ 2 + x) = 0 := by
      linear_combination m ^ 2 * E1 - (k * (m * s + (k * m ^ 2 + 2 * k * x)) - m ^ 2 * x) * hlin
    have hpos : 0 < k * x * ((2 * k - m) * (2 * k + m)) * (m ^ 2 + x) := by
      have h1 : 0 < 2 * k - m := by omega
      have h2 : 0 < 2 * k + m := by omega
      have h3 : 0 < m ^ 2 + x := by positivity
      positivity
    exfalso; linarith

/-- A sum of tile edges `x = u a + v b + w c` (naturals, `a = k^2`, `b = m^2-k^2`, `c = km`) with `x = a` and a first edge that is not an `a` edge (`v + w >= 1`): impossible. -/
theorem l119_x_ne_a (k m : ℤ) (hk : 2 ≤ k) (hkm : k < m) (hm2 : m < 2 * k) (hcop : IsCoprime k m)
    (u v w : ℕ) (hvw : 1 ≤ v + w) (h : (u : ℤ) * k ^ 2 + v * (m ^ 2 - k ^ 2) + w * (k * m) = k ^ 2) : False := by
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  have hmm : 2 * k + 1 ≤ m ^ 2 - k ^ 2 := by nlinarith
  have hu : (0 : ℤ) ≤ u * k ^ 2 := by positivity
  have hv : (0 : ℤ) ≤ v * (m ^ 2 - k ^ 2) := mul_nonneg (by positivity) (by omega)
  have hwc : (0 : ℤ) ≤ w * (k * m) := by positivity
  by_cases hw : 1 ≤ w
  · have h1 : (1 : ℤ) ≤ w := by exact_mod_cast hw
    nlinarith [mul_pos hk0 hm0]
  · have hw0 : w = 0 := by omega
    subst hw0
    have hv1 : (1 : ℤ) ≤ v := by exact_mod_cast (by omega : 1 ≤ v)
    have hu0 : (u : ℤ) = 0 := by
      by_contra hne
      have : (1 : ℤ) ≤ u := by
        have : (0 : ℤ) ≤ u := by positivity
        omega
      nlinarith
    have h' : (v : ℤ) * (m ^ 2 - k ^ 2) = k ^ 2 := by simpa [hu0] using h
    have hdiv : k ∣ (v : ℤ) * m ^ 2 := ⟨k * (1 + v), by linear_combination h'⟩
    have hkv : k ∣ (v : ℤ) := (hcop.pow_right (n := 2)).dvd_of_dvd_mul_right hdiv
    have := Int.le_of_dvd (by omega) hkv
    nlinarith


/-- Real-`s` form of `l119_arith`: `x, l, q, n` are integers, `s = |AR|/t` is only a real number.  Two solutions survive (as the sixth cases show):
`(l, q, n) = (a, b, c)` with `x = a`, `s = c`, and `(l, q, n) = (b, a, c)` with `x = b` (here `s = m(m^2-k^2)/k` is not an integer, which the caller does not need). -/
theorem l119_arith_r (k m : ℤ) (hk : 2 ≤ k) (hkm : k < m) (hm2 : m < 2 * k) (hcop : IsCoprime k m)
    (x l q n : ℤ) (s : ℝ) (hx : 0 < x)
    (hperm : (l = k ^ 2 ∧ q = m ^ 2 - k ^ 2 ∧ n = k * m) ∨ (l = k ^ 2 ∧ q = k * m ∧ n = m ^ 2 - k ^ 2) ∨
      (l = m ^ 2 - k ^ 2 ∧ q = k ^ 2 ∧ n = k * m) ∨ (l = m ^ 2 - k ^ 2 ∧ q = k * m ∧ n = k ^ 2) ∨
      (l = k * m ∧ q = k ^ 2 ∧ n = m ^ 2 - k ^ 2) ∨ (l = k * m ∧ q = m ^ 2 - k ^ 2 ∧ n = k ^ 2))
    (E1 : (k : ℝ) * s ^ 2 + k * (x : ℝ) ^ 2 = m * s * x + k * (l : ℝ) ^ 2)
    (E2 : (k : ℝ) * s ^ 2 + k * ((x : ℝ) + q) ^ 2 = m * s * ((x : ℝ) + q) + k * (n : ℝ) ^ 2) :
    (l = k ^ 2 ∧ x = k ^ 2 ∧ s = k * m ∧ q = m ^ 2 - k ^ 2 ∧ n = k * m) ∨
      (l = m ^ 2 - k ^ 2 ∧ x = m ^ 2 - k ^ 2 ∧ q = k ^ 2 ∧ n = k * m) := by
  have hk0 : 0 < k := by omega
  have hm0 : 0 < m := by omega
  have hK : (0 : ℝ) < k := by exact_mod_cast hk0
  have hM : (0 : ℝ) < m := by exact_mod_cast hm0
  have hX : (0 : ℝ) < x := by exact_mod_cast hx
  have hmk : (k : ℝ) < m := by exact_mod_cast hkm
  have hm2' : (m : ℝ) < 2 * k := by exact_mod_cast hm2
  have hmm : (0 : ℝ) < (m : ℝ) ^ 2 - (k : ℝ) ^ 2 := by nlinarith
  have h2k : ((2 * (k : ℝ) - m) * (2 * k + m)) ≠ 0 := by
    apply mul_ne_zero <;> linarith
  rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals push_cast at E1 E2
  · -- (a, b, c)
    left
    have hlin : (m : ℝ) * s = k * (m ^ 2 - 2 * k ^ 2 + 2 * x) := by
      have hD : ((m : ℝ) ^ 2 - k ^ 2) * (k * (m ^ 2 - 2 * k ^ 2 + 2 * x) - m * s) = 0 := by linear_combination E2 - E1
      have := (mul_eq_zero.mp hD).resolve_left hmm.ne'
      linarith
    have hQ : (k : ℝ) * ((2 * k - m) * (2 * k + m)) * ((x - k ^ 2) * (x - k ^ 2 + m ^ 2)) = 0 := by
      linear_combination (m : ℝ) ^ 2 * E1 - (k * (m * s + k * (m ^ 2 - 2 * k ^ 2 + 2 * x)) - m ^ 2 * x) * hlin
    have h3 := (mul_eq_zero.mp hQ).resolve_left (mul_ne_zero hK.ne' h2k)
    rcases mul_eq_zero.mp h3 with h | h
    · have hxx : (x : ℝ) = k ^ 2 := by linarith
      have hxz : x = k ^ 2 := by exact_mod_cast hxx
      refine ⟨rfl, hxz, ?_, rfl, rfl⟩
      have : (m : ℝ) * s = m * (k * m) := by rw [hlin, hxx]; ring
      exact mul_left_cancel₀ hM.ne' this
    · exfalso; nlinarith
  · -- (a, c, b)
    exfalso
    have hlin : (m : ℝ) * s = 3 * k ^ 2 * m + 2 * k * x - m ^ 3 := by
      have hD : ((k : ℝ) * m) * (3 * k ^ 2 * m + 2 * k * x - m ^ 3 - m * s) = 0 := by linear_combination E2 - E1
      have := (mul_eq_zero.mp hD).resolve_left (mul_ne_zero hK.ne' hM.ne')
      linarith
    have hQ : ((2 * (k : ℝ) - m) * (2 * k + m)) * ((k * m + x) * (2 * k ^ 2 * m + k * x - m ^ 3)) = 0 := by
      linear_combination (m : ℝ) ^ 2 * E1 - (k * (m * s + (3 * k ^ 2 * m + 2 * k * x - m ^ 3)) - m ^ 2 * x) * hlin
    have h3 := (mul_eq_zero.mp hQ).resolve_left h2k
    have h4r : 2 * (k : ℝ) ^ 2 * m + k * x - m ^ 3 = 0 := (mul_eq_zero.mp h3).resolve_left (by positivity)
    have h4 : 2 * k ^ 2 * m + k * x - m ^ 3 = 0 := by exact_mod_cast h4r
    apply not_dvd_pow hk hcop 3 (by norm_num)
    exact ⟨x + 2 * k * m, by linear_combination (-1 : ℤ) * h4⟩
  · -- (b, a, c)
    right
    have hlin : (k : ℝ) * m * s = 2 * k ^ 4 - 3 * k ^ 2 * m ^ 2 + 2 * k ^ 2 * x + m ^ 4 := by
      have hD : (k : ℝ) * (2 * k ^ 4 - 3 * k ^ 2 * m ^ 2 + 2 * k ^ 2 * x - k * m * s + m ^ 4) = 0 := by linear_combination E2 - E1
      have := (mul_eq_zero.mp hD).resolve_left hK.ne'
      linarith
    have hQ : (k : ℝ) * (((2 * k - m) * (2 * k + m)) * ((k ^ 2 - m ^ 2 + x) * (k ^ 4 - 2 * k ^ 2 * m ^ 2 + k ^ 2 * x + m ^ 4))) = 0 := by
      linear_combination ((k : ℝ) * m) ^ 2 * E1 - (k * (k * m * s + (2 * k ^ 4 - 3 * k ^ 2 * m ^ 2 + 2 * k ^ 2 * x + m ^ 4)) - k * m ^ 2 * x) * hlin
    have h3 := (mul_eq_zero.mp hQ).resolve_left hK.ne'
    have h4 := (mul_eq_zero.mp h3).resolve_left h2k
    rcases mul_eq_zero.mp h4 with h | h
    · have hxb : x = m ^ 2 - k ^ 2 := by
        have : (x : ℝ) = (m : ℝ) ^ 2 - k ^ 2 := by linarith
        exact_mod_cast this
      exact ⟨rfl, hxb, rfl, rfl⟩
    · exfalso; nlinarith [sq_nonneg ((k : ℝ) ^ 2 - m ^ 2)]
  · -- (b, c, a)
    exfalso
    have hlin : (m : ℝ) * s = -k ^ 2 * m + 2 * k * x + m ^ 3 := by
      have hD : ((k : ℝ) * m) * (-k ^ 2 * m + 2 * k * x + m ^ 3 - m * s) = 0 := by linear_combination E2 - E1
      have := (mul_eq_zero.mp hD).resolve_left (mul_ne_zero hK.ne' hM.ne')
      linarith
    have hQ : (x : ℝ) * ((2 * k - m) * (2 * k + m)) * (-k ^ 2 * m + k * x + m ^ 3) = 0 := by
      linear_combination (m : ℝ) ^ 2 * E1 - (k * (m * s + (-k ^ 2 * m + 2 * k * x + m ^ 3)) - m ^ 2 * x) * hlin
    have h3 := (mul_eq_zero.mp hQ).resolve_left (mul_ne_zero hX.ne' h2k)
    nlinarith
  · -- (c, a, b)
    exfalso
    have hlin : (k : ℝ) * m * s = 3 * k ^ 2 * m ^ 2 + 2 * k ^ 2 * x - m ^ 4 := by
      have hD : (k : ℝ) * (3 * k ^ 2 * m ^ 2 + 2 * k ^ 2 * x - k * m * s - m ^ 4) = 0 := by linear_combination E2 - E1
      have := (mul_eq_zero.mp hD).resolve_left hK.ne'
      linarith
    have hQ : (k : ℝ) * (((2 * k - m) * (2 * k + m)) * ((m ^ 2 + x) * (2 * k ^ 2 * m ^ 2 + k ^ 2 * x - m ^ 4))) = 0 := by
      linear_combination ((k : ℝ) * m) ^ 2 * E1 - (k * (k * m * s + (3 * k ^ 2 * m ^ 2 + 2 * k ^ 2 * x - m ^ 4)) - k * m ^ 2 * x) * hlin
    have h3 := (mul_eq_zero.mp hQ).resolve_left hK.ne'
    have h4 := (mul_eq_zero.mp h3).resolve_left h2k
    have h5r : 2 * (k : ℝ) ^ 2 * m ^ 2 + k ^ 2 * x - m ^ 4 = 0 := (mul_eq_zero.mp h4).resolve_left (by positivity)
    have h5 : 2 * k ^ 2 * m ^ 2 + k ^ 2 * x - m ^ 4 = 0 := by exact_mod_cast h5r
    apply not_dvd_pow hk hcop 4 (by norm_num)
    exact ⟨k * x + 2 * k * m ^ 2, by linear_combination (-1 : ℤ) * h5⟩
  · -- (c, b, a)
    exfalso
    have hlin : (m : ℝ) * s = k * m ^ 2 + 2 * k * x := by
      have hD : ((m : ℝ) ^ 2 - k ^ 2) * (k * m ^ 2 + 2 * k * x - m * s) = 0 := by linear_combination E2 - E1
      have := (mul_eq_zero.mp hD).resolve_left hmm.ne'
      linarith
    have hQ : (k : ℝ) * x * ((2 * k - m) * (2 * k + m)) * (m ^ 2 + x) = 0 := by
      linear_combination (m : ℝ) ^ 2 * E1 - (k * (m * s + (k * m ^ 2 + 2 * k * x)) - m ^ 2 * x) * hlin
    have hpos : 0 < (k : ℝ) * x * ((2 * k - m) * (2 * k + m)) * (m ^ 2 + x) := by
      have h1 : 0 < 2 * (k : ℝ) - m := by linarith
      have h2 : 0 < 2 * (k : ℝ) + m := by linarith
      positivity
    linarith

end Erdos634.Draft.BeesonRF22A

#print axioms Erdos634.Draft.BeesonRF22A.l119_arith
#print axioms Erdos634.Draft.BeesonRF22A.l119_arith_r
#print axioms Erdos634.Draft.BeesonRF22A.l119_x_ne_a
