import Mathlib
import Erdos634.Draft.BeesonRow4B
import Erdos634.Draft.BeesonCol6Phi

/-!
# Beeson map batch 18c: Lemma 11.12 (arXiv 1206.1974 v7, full statement) and Lemma 20 uniqueness (arXiv 1206.2229 v4)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7 Lemmas 11.2, 11.11, 11.12; 1206.2229 v4 Lemmas 20, 21, Def. 6),
Beeson-Rosu, Beeson-Zhang, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

* `l11_12_full`: Lemma 11.12 as printed: tile `(a,b,c) = (k^2, m^2-k^2, mk)` (Lemma 11.2), `X = pa+qb+rc`, `X^2 = N a b`,
  and the Lemma 11.11 bound `p+q+r < (N+1)/4` (a HYPOTHESIS, in the printed proof "we may assume": Lemma 11.11 itself is
  geometric and is not proved here).  Conclusion: `a, b, c < m^2` and `m < N + (N+1)^2/16` (as `16 m < 16N + (N+1)^2`).
  Witness `wit_l11_12_full`: tile `(4,5,6)`, `(k,m)=(2,3)`, `N=20`, `(p,q,r)=(1,2,1)`.
* `lemma20_unique`: the uniqueness sentence of Lemma 20.  `Φ(nδ+επ) = (-1)^ε χ(n)`, `χ : ℤ → {±1}`; if `|a χ(n)+b χ(n+1)+c χ(n+3)|`
  does not depend on `n` (a,b,c >0 distinct), then `χ(n) = χ(0)` for all `n` or `χ(n) = χ(0) (-1)^n` for all `n`.
  `lemma20_unique_phi`: normalised `χ(0)=1` gives exactly `Φ1` or `Φ2`.  Witness `wit_lemma20` (tile `(6,5,9)`, `s = 2/3`, both `Φ1`, `Φ2`
  satisfy the hypothesis).
-/

namespace Erdos634.Draft.BeesonMap18c

open Erdos634.BeesonCol6

theorem l11_12_full (k m p q r X N : ℤ) (hk : 0 < k) (hkm : k < m) (hcop : IsCoprime k m) (hN : 0 < N)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hX : X = p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k))
    (hA : X ^ 2 = N * k ^ 2 * (m ^ 2 - k ^ 2)) (h11 : 4 * (p + q + r) < N + 1) :
    k ^ 2 < m ^ 2 ∧ m ^ 2 - k ^ 2 < m ^ 2 ∧ m * k < m ^ 2 ∧ m ≤ N + (p - q) ^ 2 ∧
      16 * m < 16 * N + (N + 1) ^ 2 ∧ (16 * m) ^ 2 < (16 * N + (N + 1) ^ 2) ^ 2 := by
  have hm : 0 < m := by omega
  have hd := Erdos634.Draft.BeesonRow4B.l11_12_dvd k m p q r X N hX hA hcop
  obtain ⟨h1, h2⟩ := Erdos634.Draft.BeesonRow4B.l11_12_bound m p q r N hm hN hp hq hr h11 hd
  refine ⟨by nlinarith, by nlinarith, by nlinarith, h1, h2, ?_⟩
  exact pow_lt_pow_left₀ h2 (by positivity) (by norm_num)

theorem wit_l11_12_full : ∃ k m p q r X N : ℤ, 0 < k ∧ k < m ∧ IsCoprime k m ∧ 0 < N ∧ 0 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r ∧
    X = p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k) ∧ X ^ 2 = N * k ^ 2 * (m ^ 2 - k ^ 2) ∧ 4 * (p + q + r) < N + 1 := by
  refine ⟨2, 3, 1, 2, 1, 20, 20, by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num⟩
  exact (Int.isCoprime_iff_gcd_eq_one).mpr (by decide)

theorem sg_mul_add (a b : ℤ) : sg (a + b) = sg a * sg b := by
  unfold sg
  by_cases ha : Even a <;> by_cases hb : Even b <;> simp [ha, hb, Int.even_add]

/-- sign-pattern core: the absolute value `|a s + b t + c u|` determines `(s t, s u)`. -/
theorem core {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    {s t u s' t' u' : ℤ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (hu : u = 1 ∨ u = -1)
    (hs' : s' = 1 ∨ s' = -1) (ht' : t' = 1 ∨ t' = -1) (hu' : u' = 1 ∨ u' = -1)
    (h : |a * s + b * t + c * u| = |a * s' + b * t' + c * u'|) : s * t = s' * t' ∧ s * u = s' * u' := by
  rcases abs_eq_abs.mp h with h | h <;>
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> rcases hu with rfl | rfl <;>
  rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl <;> rcases hu' with rfl | rfl <;>
  all_goals simp only [Int.cast_neg, Int.cast_one] at h
  all_goals first
    | (constructor <;> norm_num; done)
    | (exfalso; exact hab (by linarith))
    | (exfalso; exact hac (by linarith))
    | (exfalso; exact hbc (by linarith))
    | (exfalso; linarith)

theorem lemma20_unique {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (χ : ℤ → ℤ) (hχ : ∀ n, χ n = 1 ∨ χ n = -1)
    (hind : ∀ n m : ℤ, |a * χ n + b * χ (n + 1) + c * χ (n + 3)| = |a * χ m + b * χ (m + 1) + c * χ (m + 3)|) :
    (∀ n, χ n = χ 0) ∨ (∀ n, χ n = χ 0 * sg n) := by
  have key : ∀ n, χ n * χ (n + 1) = χ 0 * χ 1 := fun n =>
    (core ha hb hc hab hac hbc (hχ n) (hχ (n + 1)) (hχ (n + 3)) (hχ 0) (hχ (0 + 1)) (hχ (0 + 3)) (hind n 0)).1
  have step : ∀ n, χ (n + 1) = (χ 0 * χ 1) * χ n := by
    intro n
    have h := key n
    have hn := hχ n
    have hn1 := hχ (n + 1)
    rcases hn with hn | hn <;> rcases hn1 with hn1 | hn1 <;> simp [hn, hn1] at h ⊢ <;> omega
  rcases hχ 0 with h0 | h0 <;> rcases hχ 1 with h1 | h1
  · left
    have hp : χ 0 * χ 1 = 1 := by rw [h0, h1]; norm_num
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [step, hp, one_mul, ih]
    | pred i ih =>
      have := step (-(i : ℤ) - 1)
      rw [show -(i : ℤ) - 1 + 1 = -i by ring, hp, one_mul] at this
      rw [← this, ih]
  · right
    have hp : χ 0 * χ 1 = -1 := by rw [h0, h1]; norm_num
    intro n
    induction n using Int.induction_on with
    | zero => simp [sg]
    | succ i ih => rw [step, hp, ih, sg_add_one]; ring
    | pred i ih =>
      have := step (-(i : ℤ) - 1)
      rw [show -(i : ℤ) - 1 + 1 = -i by ring, hp, ih] at this
      have e : sg (-(i : ℤ) - 1) = - sg (-(i : ℤ)) := sg_sub_one _
      rw [e]
      nlinarith [hχ (-(i : ℤ) - 1), hχ 0, sg_cases (-(i : ℤ))]
  · right
    have hp : χ 0 * χ 1 = -1 := by rw [h0, h1]; norm_num
    intro n
    induction n using Int.induction_on with
    | zero => simp [sg]
    | succ i ih => rw [step, hp, ih, sg_add_one]; ring
    | pred i ih =>
      have := step (-(i : ℤ) - 1)
      rw [show -(i : ℤ) - 1 + 1 = -i by ring, hp, ih] at this
      have e : sg (-(i : ℤ) - 1) = - sg (-(i : ℤ)) := sg_sub_one _
      rw [e]
      nlinarith [hχ (-(i : ℤ) - 1), hχ 0, sg_cases (-(i : ℤ))]
  · left
    have hp : χ 0 * χ 1 = 1 := by rw [h0, h1]; norm_num
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ i ih => rw [step, hp, one_mul, ih]
    | pred i ih =>
      have := step (-(i : ℤ) - 1)
      rw [show -(i : ℤ) - 1 + 1 = -i by ring, hp, one_mul] at this
      rw [← this, ih]

/-- normalised `χ 0 = 1`: `Φ(nδ+επ) = (-1)^ε χ(n)` is `Φ1` or `Φ2`. -/
theorem lemma20_unique_phi {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (χ : ℤ → ℤ) (hχ : ∀ n, χ n = 1 ∨ χ n = -1) (h0 : χ 0 = 1)
    (hind : ∀ n m : ℤ, |a * χ n + b * χ (n + 1) + c * χ (n + 3)| = |a * χ m + b * χ (m + 1) + c * χ (m + 3)|) :
    (∀ n ε, sg ε * χ n = phi1 n ε) ∨ (∀ n ε, sg ε * χ n = phi2 n ε) := by
  rcases lemma20_unique ha hb hc hab hac hbc χ hχ hind with h | h
  · left; intro n ε; rw [h n, h0]; simp [phi1]
  · right; intro n ε; rw [h n, h0]; unfold phi2; rw [sg_mul_add]; push_cast; ring

/-- witness: tile `(6,5,9)` (`s = 2/3`): `χ = 1` and `χ = sg` satisfy the independence hypothesis. -/
theorem wit_lemma20 : (0 < (6:ℝ) ∧ 0 < (5:ℝ) ∧ 0 < (9:ℝ) ∧ (6:ℝ) ≠ 5 ∧ (6:ℝ) ≠ 9 ∧ (5:ℝ) ≠ 9) ∧
    (∀ n m : ℤ, |(6:ℝ) * (1:ℤ) + 5 * (1:ℤ) + 9 * (1:ℤ)| = |(6:ℝ) * (1:ℤ) + 5 * (1:ℤ) + 9 * (1:ℤ)|) ∧
    (∀ n m : ℤ, |(6:ℝ) * sg n + 5 * sg (n + 1) + 9 * sg (n + 3)| = |(6:ℝ) * sg m + 5 * sg (m + 1) + 9 * sg (m + 3)|) := by
  have key : ∀ n : ℤ, |(6:ℝ) * sg n + 5 * sg (n + 1) + 9 * sg (n + 3)| = 8 := by
    intro n
    have e1 : sg (n + 1 + 0) = - sg n := by simpa using sg_add_one n
    have e3 : sg (n + 3) = - sg n := by
      rw [show n + 3 = (n + 1) + 2 by ring, sg_add_two, sg_add_one]
    rw [show n + 1 = n + 1 from rfl, sg_add_one, e3]
    rcases sg_cases n with h | h <;> rw [h] <;> norm_num [abs_of_neg]
  refine ⟨by norm_num, fun _ _ => rfl, fun n m => by rw [key n, key m]⟩

end Erdos634.Draft.BeesonMap18c

#print axioms Erdos634.Draft.BeesonMap18c.l11_12_full
#print axioms Erdos634.Draft.BeesonMap18c.lemma20_unique
#print axioms Erdos634.Draft.BeesonMap18c.lemma20_unique_phi
#print axioms Erdos634.Draft.BeesonMap18c.wit_lemma20
#print axioms Erdos634.Draft.BeesonMap18c.wit_l11_12_full
