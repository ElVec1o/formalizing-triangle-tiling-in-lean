import Mathlib

/-!
# Wk69E: the rational family of side data with a fixed rational cosine (item 15c, atom R10.4a)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 337: infinitely many triples `(alpha, beta, delta)` with commensurable sines, from rational points of an ellipse).

For `rc` rational with `-1 < rc < 1` (the cosine of the angle `delta`), the sides `(a, b, c) = (t, b, 1)` of a triangle with the angle `delta` between `a` and `c` satisfy `b^2 = 1 + t^2 - 2 rc t`.
The conic is parametrised from its rational point `(t, b) = (0, 1)`: the line `b = 1 + s t` gives `t = 2 (rc + s) / (1 - s^2)`.  Take `s = eps - rc` with `eps = kap/(n+1)`, `kap = (1 - rc^2)/8`:
`epsF`, `sF`, `tF`, `bF`.  This is the same rational-points construction as the print's ellipse `x^2 + d y^2 = 1` (a different parametrisation, the sides `a, b` instead of the sines).
Proved: `0 < tF < 1`, `bF^2 = 1 + tF^2 - 2 rc tF`, `0 < bF`, the three strict triangle inequalities, and injectivity of `n |-> tF n` (`tF_inj`).
-/

namespace Erdos634.Draft.Wk69

def kap (rc : ℚ) : ℚ := (1 - rc ^ 2) / 8
def epsF (rc : ℚ) (n : ℕ) : ℚ := kap rc / ((n : ℚ) + 1)
def sF (rc : ℚ) (n : ℕ) : ℚ := epsF rc n - rc
def tF (rc : ℚ) (n : ℕ) : ℚ := 2 * epsF rc n / (1 - sF rc n ^ 2)
def bF (rc : ℚ) (n : ℕ) : ℚ := |1 + sF rc n * tF rc n|

variable {rc : ℚ}

theorem kap_pos (h1 : -1 < rc) (h2 : rc < 1) : 0 < kap rc := by
  unfold kap; nlinarith

theorem epsF_pos (h1 : -1 < rc) (h2 : rc < 1) (n : ℕ) : 0 < epsF rc n := by
  unfold epsF; have := kap_pos h1 h2; positivity

theorem epsF_le (h1 : -1 < rc) (h2 : rc < 1) (n : ℕ) : epsF rc n ≤ kap rc := by
  unfold epsF
  have := kap_pos h1 h2
  rw [div_le_iff₀ (by positivity)]
  have : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem two_eps_lt (h1 : -1 < rc) (h2 : rc < 1) (n : ℕ) : 2 * epsF rc n < 1 - sF rc n ^ 2 := by
  have he0 := epsF_pos h1 h2 n
  have he1 := epsF_le h1 h2 n
  have hk : kap rc = (1 - rc ^ 2) / 8 := rfl
  unfold sF
  set e := epsF rc n
  have hk1 : kap rc < 1 := by rw [hk]; nlinarith
  have : e < 1 := lt_of_le_of_lt he1 hk1
  rw [hk] at he1
  nlinarith [mul_pos he0 he0, mul_pos he0 (sub_pos.mpr h2), mul_pos he0 (by linarith : (0 : ℚ) < 1 + rc)]

theorem one_sub_sq_pos (h1 : -1 < rc) (h2 : rc < 1) (n : ℕ) : 0 < 1 - sF rc n ^ 2 := by
  have := two_eps_lt h1 h2 n
  have := epsF_pos h1 h2 n
  linarith

theorem tF_pos (h1 : -1 < rc) (h2 : rc < 1) (n : ℕ) : 0 < tF rc n := by
  unfold tF
  have := one_sub_sq_pos h1 h2 n
  have := epsF_pos h1 h2 n
  positivity

theorem tF_lt_one (h1 : -1 < rc) (h2 : rc < 1) (n : ℕ) : tF rc n < 1 := by
  unfold tF
  rw [div_lt_one (one_sub_sq_pos h1 h2 n)]
  exact two_eps_lt h1 h2 n

theorem bF_sq_aux (h1 : -1 < rc) (h2 : rc < 1) (n : ℕ) :
    (1 + sF rc n * tF rc n) ^ 2 = 1 + tF rc n ^ 2 - 2 * rc * tF rc n := by
  have hD := (one_sub_sq_pos h1 h2 n).ne'
  have hs : sF rc n = epsF rc n - rc := rfl
  have ht : tF rc n = 2 * epsF rc n / (1 - sF rc n ^ 2) := rfl
  rw [ht]
  field_simp
  rw [hs]
  ring

theorem bF_sq (h1 : -1 < rc) (h2 : rc < 1) (n : ℕ) : bF rc n ^ 2 = 1 + tF rc n ^ 2 - 2 * rc * tF rc n := by
  unfold bF
  rw [sq_abs]
  exact bF_sq_aux h1 h2 n

theorem bF_pos (h1 : -1 < rc) (h2 : rc < 1) (n : ℕ) : 0 < bF rc n := by
  have h := bF_sq h1 h2 n
  have ht0 := tF_pos h1 h2 n
  have hne : bF rc n ≠ 0 := by
    intro h0
    rw [h0] at h
    nlinarith [sq_nonneg (1 - tF rc n), mul_pos ht0 (sub_pos.mpr h2)]
  exact lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)

/-- the strict triangle inequalities for `(a, b, c) = (tF, bF, 1)` -/
theorem tri_ineq (h1 : -1 < rc) (h2 : rc < 1) (n : ℕ) :
    tF rc n < bF rc n + 1 ∧ bF rc n < tF rc n + 1 ∧ (1 : ℚ) < tF rc n + bF rc n := by
  have h := bF_sq h1 h2 n
  have hb := bF_pos h1 h2 n
  have ht0 := tF_pos h1 h2 n
  have ht1 := tF_lt_one h1 h2 n
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_pos ht0 (sub_pos.mpr h2)]
  · nlinarith [mul_pos ht0 (by linarith : (0 : ℚ) < 1 + rc)]
  · nlinarith [mul_pos ht0 (sub_pos.mpr h2)]

/-- `t b'^2 - t' b^2 = (t - t')(1 - t t')` for two points of the conic -/
theorem conic_cross (t t' b b' : ℚ) (h : b ^ 2 = 1 + t ^ 2 - 2 * rc * t) (h' : b' ^ 2 = 1 + t' ^ 2 - 2 * rc * t') :
    t * b' ^ 2 - t' * b ^ 2 = (t - t') * (1 - t * t') := by
  rw [h, h']; ring

/-- `t_n = t_m` forces `eps_n = eps_m` -/
theorem tF_eps_inj (h1 : -1 < rc) (h2 : rc < 1) (n m : ℕ) (h : tF rc n = tF rc m) : epsF rc n = epsF rc m := by
  have hn := one_sub_sq_pos h1 h2 n
  have hm := one_sub_sq_pos h1 h2 m
  unfold tF at h
  rw [div_eq_div_iff hn.ne' hm.ne'] at h
  have e1 := epsF_pos h1 h2 n
  have e2 := epsF_pos h1 h2 m
  have hs1 : sF rc n = epsF rc n - rc := rfl
  have hs2 : sF rc m = epsF rc m - rc := rfl
  rw [hs1, hs2] at h
  have hk : 0 < 1 + epsF rc n * epsF rc m - rc ^ 2 := by nlinarith [mul_pos e1 e2]
  have : (epsF rc n - epsF rc m) * (1 + epsF rc n * epsF rc m - rc ^ 2) = 0 := by nlinarith [h]
  rcases mul_eq_zero.mp this with h0 | h0
  · linarith
  · linarith

theorem epsF_inj (h1 : -1 < rc) (h2 : rc < 1) (n m : ℕ) (h : epsF rc n = epsF rc m) : n = m := by
  have hk := kap_pos h1 h2
  unfold epsF at h
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  have : ((n : ℚ) + 1) = (m : ℚ) + 1 := by
    have := mul_left_cancel₀ hk.ne' (by linarith : kap rc * ((m : ℚ) + 1) = kap rc * ((n : ℚ) + 1))
    exact this.symm
  exact_mod_cast (by linarith : (n : ℚ) = m)

theorem tF_inj (h1 : -1 < rc) (h2 : rc < 1) : Function.Injective (tF rc) :=
  fun n m h => epsF_inj h1 h2 n m (tF_eps_inj h1 h2 n m h)

/-- witness: `rc = 0` (angle `pi/2`), `n = 0`: `kap = 1/8`, `eps = 1/8`, `s = 1/8`, `t = (1/4)/(63/64) = 16/63`, `b = 1 + 2/63 = 65/63`: the Pythagorean triple `(16, 65, 63)` -/
theorem family_witness : tF 0 0 = 16 / 63 ∧ bF 0 0 = 65 / 63 := by
  constructor
  · unfold tF sF epsF kap; norm_num
  · unfold bF tF sF epsF kap; norm_num [abs_of_pos]

/-- negative control: the family needs `|rc| < 1` (for `rc = 1` the `kap` vanishes, there is no positive `eps`) -/
theorem kap_one : kap 1 = 0 := by unfold kap; norm_num

#print axioms Erdos634.Draft.Wk69.tF_inj
#print axioms Erdos634.Draft.Wk69.tri_ineq
#print axioms Erdos634.Draft.Wk69.bF_sq
#print axioms Erdos634.Draft.Wk69.family_witness

end Erdos634.Draft.Wk69
