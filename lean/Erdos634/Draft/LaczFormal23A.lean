import Mathlib

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part A: the number-theoretic step (23)-(24), p.297

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), proof of Theorem 23, pp.296-297; DCG 48 (2012),
Theorem 3.6), Beeson-Zhang.  Formalization debt, not progress on the /goal outcomes.

Statement (`quarter_frac_lemma`).  Let `0 < a`, `4a <= n`.  Suppose that for every `k` prime to `n` the fractional part
`{ak/n}` lies in `[0,1/4] u [3/4,1)` (stated with natural-number remainders: `4 (ak mod n) <= n` or `3n <= 4 (ak mod n)`).
Then `a/n = 1/4` or `a/n = 1/6`.

The paper proves this with Bertrand's postulate; the proof here is elementary and avoids it:
for the reduced denominator `q`, `q` odd >= 3 is killed by `k = (q-1)/2`, `q = 2m` with `m` even >= 4 by `k = m-1`, `q = 2m` with
`m` odd >= 5 by `k = m-2`, and `q = 2` by `k = 1`.  The reduction from `n` to the reduced denominator `q` uses the surjectivity
`(Z/n)^x -> (Z/q)^x` (`ZMod.unitsMap_surjective`).  Witnesses: `quarter_witness_4`, `quarter_witness_6`.
-/

namespace Erdos634.Laczkovich.L23A

theorem cop_aux (x q c e : ℕ) (hq : q = c * x + e) (he : ∀ g, g ∣ e → g ∣ x → g = 1) :
    Nat.Coprime x q := by
  have h1 : Nat.gcd x q ∣ x := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd x q ∣ c * x + e := by rw [← hq]; exact Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd x q ∣ c * x := Dvd.dvd.mul_left h1 c
  exact he _ ((Nat.dvd_add_right h3).mp h2) h1

/-- The core, for the reduced fraction `a1/q`. -/
theorem core_q (q : ℕ) (hq4 : 4 ≤ q)
    (H : ∀ j : ℕ, Nat.Coprime j q → (j % q) * 4 ≤ q ∨ 3 * q ≤ 4 * (j % q)) : q = 4 ∨ q = 6 := by
  by_contra hne
  push Not at hne
  rcases Nat.even_or_odd' q with ⟨m, hm | hm⟩
  · rcases Nat.even_or_odd' m with ⟨t, ht | ht⟩
    · have hcop : Nat.Coprime (m - 1) q := by
        refine cop_aux (m - 1) q 2 2 (by omega) ?_
        intro g hg h1
        have hle : g ≤ 2 := Nat.le_of_dvd (by norm_num) hg
        interval_cases g <;> omega
      have h1 := H (m - 1) hcop
      have hlt : m - 1 < q := by omega
      rw [Nat.mod_eq_of_lt hlt] at h1
      omega
    · have hcop : Nat.Coprime (m - 2) q := by
        refine cop_aux (m - 2) q 2 4 (by omega) ?_
        intro g hg h1
        have hle : g ≤ 4 := Nat.le_of_dvd (by norm_num) hg
        interval_cases g <;> omega
      have h1 := H (m - 2) hcop
      have hlt : m - 2 < q := by omega
      rw [Nat.mod_eq_of_lt hlt] at h1
      omega
  · have hcop : Nat.Coprime m q := by
      refine cop_aux m q 2 1 (by omega) ?_
      intro g hg _
      exact Nat.dvd_one.mp hg
    have h1 := H m hcop
    have hlt : m < q := by omega
    rw [Nat.mod_eq_of_lt hlt] at h1
    omega

/-- **The quarter-fraction lemma** (p.297, (23)-(24)). -/
theorem quarter_frac_lemma (n a : ℕ) (ha : 0 < a) (h4 : 4 * a ≤ n)
    (h : ∀ k : ℕ, Nat.Coprime k n → (k * a) % n * 4 ≤ n ∨ 3 * n ≤ 4 * ((k * a) % n)) :
    4 * a = n ∨ 6 * a = n := by
  have hn : 0 < n := by omega
  set d := Nat.gcd a n with hd
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_left _ ha
  obtain ⟨a1, ha1⟩ : d ∣ a := Nat.gcd_dvd_left _ _
  obtain ⟨q, hq⟩ : d ∣ n := Nat.gcd_dvd_right _ _
  have hcop : Nat.Coprime a1 q := by
    have := Nat.coprime_div_gcd_div_gcd (m := a) (n := n) (Nat.gcd_pos_of_pos_left _ ha)
    rw [← hd] at this
    have e1 : a / d = a1 := by rw [ha1]; exact Nat.mul_div_cancel_left _ hdpos
    have e2 : n / d = q := by rw [hq]; exact Nat.mul_div_cancel_left _ hdpos
    rwa [e1, e2] at this
  have ha1pos : 0 < a1 := by
    rcases Nat.eq_zero_or_pos a1 with h0 | h0
    · rw [h0] at ha1; omega
    · exact h0
  have h4' : 4 * a1 ≤ q := by
    have : d * (4 * a1) ≤ d * q := by rw [ha1, hq] at h4; linarith
    exact Nat.le_of_mul_le_mul_left this hdpos
  have hqpos : 0 < q := by omega
  -- the condition for the reduced fraction
  have hdvd : q ∣ n := ⟨d, by rw [hq]; ring⟩
  haveI : NeZero n := ⟨by omega⟩
  haveI : NeZero q := ⟨by omega⟩
  have H : ∀ j : ℕ, Nat.Coprime j q → (j % q) * 4 ≤ q ∨ 3 * q ≤ 4 * (j % q) := by
    intro j hj
    obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hdvd
      (ZMod.unitOfCoprime j hj * (ZMod.unitOfCoprime a1 hcop)⁻¹)
    have hk : Nat.Coprime (v : ZMod n).val n := ZMod.val_coe_unit_coprime v
    have hcast : (((v : ZMod n).val : ℕ) : ZMod q)
        = ((ZMod.unitOfCoprime j hj * (ZMod.unitOfCoprime a1 hcop)⁻¹ : (ZMod q)ˣ) : ZMod q) := by
      rw [← hv, ZMod.unitsMap_def]
      simp only [Units.coe_map, MonoidHom.coe_coe]
      rw [← ZMod.natCast_zmod_val (v : ZMod n)]
      simp [ZMod.castHom_apply]
    have hmod : ((v : ZMod n).val * a1) % q = j % q := by
      rw [← ZMod.natCast_eq_natCast_iff']
      push_cast
      rw [hcast]
      simp [ZMod.coe_unitOfCoprime, mul_assoc]
      rw [show (a1 : ZMod q) = ((ZMod.unitOfCoprime a1 hcop : (ZMod q)ˣ) : ZMod q) from
        (ZMod.coe_unitOfCoprime _ _).symm, Units.inv_mul, mul_one]
    have h1 := h _ hk
    have hmul : ((v : ZMod n).val * a) % n = d * (((v : ZMod n).val * a1) % q) := by
      have e : ((v : ZMod n).val * a) % n = ((v : ZMod n).val * (d * a1)) % (d * q) := by
        rw [← ha1, ← hq]
      rw [e, show (v : ZMod n).val * (d * a1) = d * ((v : ZMod n).val * a1) by ring,
        Nat.mul_mod_mul_left]
    rw [hmul, hmod, hq] at h1
    rcases h1 with h1 | h1
    · left
      have : d * ((j % q) * 4) ≤ d * q := by linarith
      exact Nat.le_of_mul_le_mul_left this hdpos
    · right
      have : d * (3 * q) ≤ d * (4 * (j % q)) := by linarith
      exact Nat.le_of_mul_le_mul_left this hdpos
  have hq46 := core_q q (by omega) H
  have ha1one : a1 = 1 := by
    rcases hq46 with rfl | rfl
    · have : a1 ≤ 1 := by omega
      omega
    · have : a1 ≤ 1 := by omega
      omega
  subst ha1one
  rcases hq46 with rfl | rfl
  · left; rw [ha1, hq]; ring
  · right; rw [ha1, hq]; ring

/-- Witnesses: the hypotheses are satisfiable in both conclusions. -/
theorem quarter_witness_4 :
    ∀ k : ℕ, Nat.Coprime k 4 → (k * 1) % 4 * 4 ≤ 4 ∨ 3 * 4 ≤ 4 * ((k * 1) % 4) := by
  intro k hk
  have : k % 2 = 1 := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · exfalso
      have : 2 ∣ Nat.gcd k 4 := Nat.dvd_gcd ⟨m, by omega⟩ (by norm_num)
      rw [hk] at this; omega
    · omega
  omega

theorem quarter_witness_6 :
    ∀ k : ℕ, Nat.Coprime k 6 → (k * 1) % 6 * 4 ≤ 6 ∨ 3 * 6 ≤ 4 * ((k * 1) % 6) := by
  intro k hk
  have h2 : k % 2 = 1 := by
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · exfalso
      have : 2 ∣ Nat.gcd k 6 := Nat.dvd_gcd ⟨m, by omega⟩ (by norm_num)
      rw [hk] at this; omega
    · omega
  have h3 : k % 3 ≠ 0 := by
    intro h0
    have : 3 ∣ Nat.gcd k 6 := Nat.dvd_gcd (by omega) (by norm_num)
    rw [hk] at this; omega
  omega

end Erdos634.Laczkovich.L23A
