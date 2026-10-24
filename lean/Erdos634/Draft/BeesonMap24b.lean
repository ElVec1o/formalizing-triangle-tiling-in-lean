import Mathlib

/-!
# Beeson map, batch 24b: arithmetic cores of I-L7.4 and I-L7.5 (Beeson, arXiv 1206.1974 v7, Lemmas 7.4 and 7.5)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Section 7), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Setting of both lemmas: isosceles `ABC` with base angles `beta`, `N`-tiled by `(alpha, beta, gamma)`, sides `(a, b, 1)`, `lambda = sqrt(N/2)`
irrational (`2 lambda^2 = N`).  Printed Lemma 7.4: if `beta != pi/6` then `a, b in Q(lambda)`.  Printed Lemma 7.5: `a, b` are rational multiples
of `lambda`, `AC` is made of `c` edges only, no `c` edges on `AB, BC`.

What is formalized here is exactly the field arithmetic in the printed proofs, with the tiling data (counts of edges along `AB` and `AC`)
as HYPOTHESES:
* `l74_core`: from `lambda = p a + q b + r`, `2 a lambda = s a + t b + u` (non-negative integers): either `a, b in Q(lambda)` (determinant
  `D != 0`), or `q = t = s = r = 0` and `a = lambda / p in Q(lambda)` (printed case `D = 0`).  The remaining part of the printed proof
  (`2 alpha = m beta`, `m = 3, 4`, Lemmas 4.3, 7.2, Cor 7.3) is geometric and NOT formalized here.
* `l75_signs`, `l75_norel`: the printed Case 1 of Lemma 7.5 (`xy != 0`): `x > 0`, `z > 0`, and no relation `j = u a + v b`.
Witnesses of the hypotheses: `l74_witness`, `l75_norel_witness`.
-/

namespace Erdos634.BeesonMap24b

open IntermediateField

/-- `x + y lambda = 0` with `x, y` rational and `lambda` irrational forces `x = y = 0`. -/
theorem irr_lin {lam : ℝ} (hirr : Irrational lam) (x y : ℚ) (h : (x : ℝ) + y * lam = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    simp at h
    exact ⟨by exact_mod_cast h, rfl⟩
  · exfalso
    apply hirr
    refine ⟨-x / y, ?_⟩
    have hyR : (y : ℝ) ≠ 0 := by exact_mod_cast hy
    push_cast
    field_simp
    linarith

/-- Printed Lemma 7.4, field arithmetic. -/
theorem l74_core {lam a b : ℝ} {N : ℕ} (hirr : Irrational lam) (hlam : 2 * lam ^ 2 = N)
    {p q r s t u : ℕ} (h1 : lam = p * a + q * b + r) (h2 : 2 * a * lam = s * a + t * b + u) :
    ((a ∈ adjoin ℚ {lam} ∧ b ∈ adjoin ℚ {lam}) ∨
      (q = 0 ∧ t = 0 ∧ s = 0 ∧ r = 0 ∧ 0 < p ∧ a = lam / p ∧ a ∈ adjoin ℚ {lam})) := by
  have hl : lam ∈ adjoin ℚ {lam} := subset_adjoin ℚ {lam} (Set.mem_singleton lam)
  have hnat : ∀ n : ℕ, (n : ℝ) ∈ adjoin ℚ {lam} := fun n => IntermediateField.natCast_mem _ n
  by_cases hD : ((p : ℝ) * t - q * (s - 2 * lam)) = 0
  · right
    have hD' : (((p * t : ℤ) - (q * s : ℤ) : ℤ) : ℚ) = 0 ∧ ((2 * q : ℤ) : ℚ) = 0 := by
      apply irr_lin hirr
      push_cast
      linarith
    have hq : q = 0 := by
      have := hD'.2
      have : (q : ℚ) = 0 := by push_cast at this; linarith
      exact_mod_cast this
    subst hq
    have hpt : p * t = 0 := by
      have := hD'.1
      push_cast at this
      have : ((p * t : ℕ) : ℚ) = 0 := by push_cast; linarith
      exact_mod_cast this
    have hp : p ≠ 0 := by
      rintro rfl
      apply hirr
      exact ⟨r, by simp at h1 ⊢; linarith⟩
    have ht : t = 0 := by
      rcases Nat.mul_eq_zero.mp hpt with h | h
      · exact absurd h hp
      · exact h
    subst ht
    have hpR : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero hp
    have e1 : (p : ℝ) * a = lam - r := by simp at h1; linarith
    have e2 : ((s : ℝ) - 2 * lam) * a = -u := by simp at h2; linarith
    have key : ((s : ℝ) - 2 * lam) * (lam - r) = -(p * u) := by
      calc ((s : ℝ) - 2 * lam) * (lam - r) = ((s : ℝ) - 2 * lam) * (p * a) := by rw [e1]
        _ = p * (((s : ℝ) - 2 * lam) * a) := by ring
        _ = -(p * u) := by rw [e2]; ring
    have key2 : (-( (N : ℚ)) - s * r + p * u : ℚ) + ((s + 2 * r : ℤ) : ℚ) * lam = 0 := by
      push_cast
      have : (2 : ℝ) * lam ^ 2 = N := hlam
      nlinarith
    have hz := irr_lin hirr _ _ (by exact_mod_cast key2)
    have hsr : s + 2 * r = 0 := by
      have := hz.2
      have : ((s + 2 * r : ℕ) : ℚ) = 0 := by push_cast at this ⊢; linarith
      exact_mod_cast this
    have hs : s = 0 := by omega
    have hr : r = 0 := by omega
    subst hs; subst hr
    have ha : a = lam / p := by field_simp; simp at e1; linarith
    refine ⟨rfl, rfl, rfl, rfl, Nat.pos_of_ne_zero hp, ha, ?_⟩
    rw [ha]; exact div_mem hl (hnat p)
  · left
    have h2l : (2 : ℝ) * lam ∈ adjoin ℚ {lam} := mul_mem (by simpa using hnat 2) hl
    have hsl : (s : ℝ) - 2 * lam ∈ adjoin ℚ {lam} := sub_mem (hnat s) h2l
    have hDm : (p : ℝ) * t - q * (s - 2 * lam) ∈ adjoin ℚ {lam} :=
      sub_mem (mul_mem (hnat p) (hnat t)) (mul_mem (hnat q) hsl)
    have hlr : lam - r ∈ adjoin ℚ {lam} := sub_mem hl (hnat r)
    have hna : (t : ℝ) * (lam - r) + q * u ∈ adjoin ℚ {lam} :=
      add_mem (mul_mem (hnat t) hlr) (mul_mem (hnat q) (hnat u))
    have hnb : -((p : ℝ) * u) - (s - 2 * lam) * (lam - r) ∈ adjoin ℚ {lam} :=
      sub_mem (neg_mem (mul_mem (hnat p) (hnat u))) (mul_mem hsl hlr)
    have E1 : (p : ℝ) * a + q * b = lam - r := by linarith
    have E2 : ((s : ℝ) - 2 * lam) * a + t * b = -u := by linarith
    constructor
    · have : a = ((t : ℝ) * (lam - r) + q * u) / ((p : ℝ) * t - q * (s - 2 * lam)) := by
        rw [eq_div_iff hD]
        linear_combination (t : ℝ) * E1 - (q : ℝ) * E2
      rw [this]; exact div_mem hna hDm
    · have : b = (-((p : ℝ) * u) - (s - 2 * lam) * (lam - r)) / ((p : ℝ) * t - q * (s - 2 * lam)) := by
        rw [eq_div_iff hD]
        linear_combination (p : ℝ) * E2 - ((s : ℝ) - 2 * lam) * E1
      rw [this]; exact div_mem hnb hDm

/-- Witness for `l74_core`'s hypotheses: `N = 4`, `lam = sqrt 2` (`2 lam^2 = 4`), `a = b = lam/2`, `(p,q,r) = (2,0,0)`,
`(s,t,u) = (0,0,2)` (`2 a lam = lam^2 = 2`). -/
theorem l74_witness :
    ∃ (lam a b : ℝ) (N p q r s t u : ℕ), Irrational lam ∧ 2 * lam ^ 2 = N ∧ lam = p * a + q * b + r ∧
      2 * a * lam = s * a + t * b + u := by
  refine ⟨Real.sqrt 2, Real.sqrt 2 / 2, Real.sqrt 2 / 2, 4, 2, 0, 0, 0, 0, 2, irrational_sqrt_two, ?_, ?_, ?_⟩
  · have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    push_cast; linarith
  · push_cast; ring
  · have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    push_cast; nlinarith

/-- Printed Lemma 7.5, Case 1 signs: `xy != 0` gives `x > 0` and `z > 0`. -/
theorem l75_signs {lam x y z w a b : ℝ} {p q r : ℕ} (hlam : 0 < lam) (ha : a = x * lam + y) (hb : b = z * lam + w)
    (ha0 : 0 < a) (hb0 : 0 < b) (hxy : x * y + z * w = 0) (hxy0 : x * y ≠ 0)
    (h1 : (p : ℝ) * y + q * w + r = 0) (hqr : q ≠ 0 ∨ r ≠ 0) : 0 < x ∧ 0 < z := by
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hqr' : (0 : ℝ) < q ∨ (0 : ℝ) < r := by
    rcases hqr with h | h
    · left; exact_mod_cast Nat.pos_of_ne_zero h
    · right; exact_mod_cast Nat.pos_of_ne_zero h
  rcases lt_or_gt_of_ne hxy0 with hneg | hpos
  · -- xy < 0 : zw > 0
    have hzw : 0 < z * w := by linarith
    have hz : 0 < z ∧ 0 < w := by
      rcases lt_or_gt_of_ne (show z ≠ 0 by rintro rfl; simp at hzw) with hz | hz
      · exfalso
        have : w < 0 := by nlinarith
        nlinarith
      · refine ⟨hz, ?_⟩
        by_contra hw; push Not at hw
        nlinarith
    obtain ⟨hz, hw⟩ := hz
    have hqwr : 0 < (q : ℝ) * w + r := by
      rcases hqr' with h | h
      · nlinarith
      · nlinarith [mul_nonneg hq0 hw.le]
    have hpy : (p : ℝ) * y < 0 := by linarith
    have hy : y < 0 := by
      by_contra hy; push Not at hy
      nlinarith [mul_nonneg hp0 hy]
    refine ⟨?_, hz⟩
    by_contra hx; push Not at hx
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hx hy.le]
  · -- xy > 0
    have hx : 0 < x ∧ 0 < y := by
      rcases lt_or_gt_of_ne (show x ≠ 0 by rintro rfl; simp at hpos) with hx | hx
      · exfalso
        have : y < 0 := by nlinarith
        nlinarith
      · refine ⟨hx, ?_⟩
        by_contra hy; push Not at hy
        nlinarith
    obtain ⟨hx, hy⟩ := hx
    have hzw : z * w < 0 := by linarith
    have hpy0 : 0 ≤ (p : ℝ) * y := mul_nonneg hp0 hy.le
    have hq : (0 : ℝ) < q := by
      rcases hqr' with h | h
      · exact h
      · by_contra hq; push Not at hq
        have : (q : ℝ) = 0 := le_antisymm hq hq0
        rw [this] at h1
        linarith
    have hw : w < 0 := by
      have hw0 : w ≤ 0 := by
        by_contra hw; push Not at hw
        nlinarith [mul_pos hq hw]
      rcases hw0.lt_or_eq with h | h
      · exact h
      · rw [h] at hzw; simp at hzw
    refine ⟨hx, ?_⟩
    by_contra hz; push Not at hz
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hz hw.le]

/-- Printed Lemma 7.5: with `x, z > 0` there is no relation `j = u a + v b` (`j > 0`, `u, v >= 0` integers). -/
theorem l75_norel {lam a b : ℝ} (hirr : Irrational lam) {x y z w : ℚ} (hx : 0 < x) (hz : 0 < z)
    (ha : a = x * lam + y) (hb : b = z * lam + w) {j u v : ℕ} (hj : 0 < j) (h : (j : ℝ) = u * a + v * b) : False := by
  have key : ((u * y + v * w - j : ℚ)) + ((u * x + v * z : ℚ)) * lam = 0 := by
    push_cast
    rw [ha, hb] at h
    linarith
  obtain ⟨-, h2⟩ := irr_lin hirr _ _ (by exact_mod_cast key)
  have hu : (0 : ℚ) ≤ u := Nat.cast_nonneg u
  have hv : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  have hu0 : (u : ℚ) = 0 := by nlinarith [mul_nonneg hu hx.le, mul_nonneg hv hz.le]
  have hv0 : (v : ℚ) = 0 := by nlinarith [mul_nonneg hu hx.le, mul_nonneg hv hz.le]
  have hu1 : u = 0 := by exact_mod_cast hu0
  have hv1 : v = 0 := by exact_mod_cast hv0
  subst hu1; subst hv1
  simp at h
  omega

/-- Witness for the hypotheses of `l75_signs` / `l75_norel`: `lam = sqrt 2`, `x = z = 1/2`, `y = w = 0`, `p = 2`, `q = 0`, `r = 0`...
the sign hypothesis `xy != 0` fails, so the witness here is for `l75_norel`: `a = b = lam / 2`. -/
theorem l75_norel_witness :
    ∃ (lam a b : ℝ) (x y z w : ℚ), Irrational lam ∧ 0 < x ∧ 0 < z ∧ a = x * lam + y ∧ b = z * lam + w :=
  ⟨Real.sqrt 2, _, _, 1 / 2, 0, 1 / 2, 0, irrational_sqrt_two, by norm_num, by norm_num, rfl, rfl⟩

end Erdos634.BeesonMap24b
