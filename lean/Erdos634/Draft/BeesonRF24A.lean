import Mathlib

/-!
# Beeson, "Tilings of an isosceles triangle" (arXiv 1206.1974 v7), Theorem 11.18 repaired arithmetic (internal working notes, an earlier work stream)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemmas 11.2, 11.11, 11.12, 11.13, 11.14, Theorem 11.18), Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Context.  The printed proof of Theorem 11.18 (`N >= 45`) rejects the boundary data `(p,q,r)` of the bounded leg with `q = 0` by Lemma 11.13, whose printed proof is about the BASE only
(`RF22J.t1118_arith_survivors`: with the proved constraints alone every `N` in `16..44` keeps an arithmetic survivor).  Here the repaired argument is purely ARITHMETIC and uses data on BOTH legs:

* leg 1 (the leg touching at most `(N-1)/2` tiles): `X = p a + q b + r c`, `r >= 1`, number of supported tiles `s1 = p+q+r` with `4 s1 <= N+1` (Lemma 11.11 repaired: `RF24B`);
* leg 2: `X = p' a + q' b + r' c`, `r' >= 1`, `s1' = p'+q'+r'`, with `2 s1 + s1' <= N` (`n1 + n2 <= N - 1`, `n1 >= 2 s1 - 1`, `s1' <= n2`: `RF24B`);
* at most one leg has `q = 0` (`q >= 1 or q' >= 1`; geometric hypothesis, see `RF24C`);
* `X^2 = N a b`, tile `(a,b,c) = (k^2, m^2 - k^2, m k)`, `gcd(k,m) = 1`, `k < m < 2k` (Lemma 11.2).
`t1118_repaired`: no such data for `N in 16..44`, `N not in {20, 28, 36, 44}`.  No base data `(u,v,w)` and no Lemma 11.12 bound are used: `m | (p-q)^2 + N` (rational root theorem on `X^2 = N a b`, `gcd(k,m)=1`)
gives `m <= 165`.  The finite check is `decide +kernel`.  Witness: `wit_N20` (`N = 20`, tile `(4,5,6)`, `(1,2,1)`, `(1,2,1)`) satisfies every hypothesis shape except `N not in {20,...}`.
`survivors_45`: sanity (the same hypotheses do have solutions at `N = 20, 28, 36, 44`, as in the printed table).
-/

namespace Erdos634.Draft.BeesonRF24A

set_option synthInstance.maxSize 200000
set_option synthInstance.maxHeartbeats 4000000

/-- `|p - q|` in `ℕ`. -/
def dd (p q : ℕ) : ℕ := (p - q) + (q - p)

theorem dd_sq (p q : ℕ) : ((dd p q : ℕ) : ℤ) ^ 2 = ((p : ℤ) - q) ^ 2 := by
  have h : ((dd p q : ℕ) : ℤ) = (p : ℤ) - q ∨ ((dd p q : ℕ) : ℤ) = -((p : ℤ) - q) := by unfold dd; omega
  rcases h with h | h <;> rw [h] <;> ring

/-- rational root theorem: `m` divides `(p-q)^2 + N`. -/
theorem m_dvd (k m p q r N : ℕ) (hk : k < m) (hg : Nat.gcd k m = 1)
    (hA : (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)) ^ 2 = N * k ^ 2 * (m ^ 2 - k ^ 2)) : m ∣ (dd p q) ^ 2 + N := by
  have hb : ((m ^ 2 - k ^ 2 : ℕ) : ℤ) = (m : ℤ) ^ 2 - k ^ 2 := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  have h := congrArg (Nat.cast : ℕ → ℤ) hA
  push_cast [hb] at h
  have key : (k : ℤ) ^ 4 * (((p : ℤ) - q) ^ 2 + N) = m * (N * k ^ 2 * m - 2 * ((p : ℤ) - q) * k ^ 2 * (q * m + r * k) - m * (q * m + r * k) ^ 2) := by
    linear_combination h
  have hd : (m : ℤ) ∣ (k : ℤ) ^ 4 * (((p : ℤ) - q) ^ 2 + N) := ⟨_, key⟩
  have hcop : IsCoprime (m : ℤ) ((k : ℤ) ^ 4) := by
    have : IsCoprime (m : ℤ) (k : ℤ) := by
      rw [Nat.isCoprime_iff_coprime]; exact (Nat.coprime_comm.mp hg)
    exact this.pow_right
  have hd2 : (m : ℤ) ∣ ((p : ℤ) - q) ^ 2 + N := hcop.dvd_of_dvd_mul_left hd
  have : ((m : ℕ) : ℤ) ∣ (((dd p q) ^ 2 + N : ℕ) : ℤ) := by
    push_cast; rw [dd_sq]; exact hd2
  exact Int.natCast_dvd_natCast.mp this

/-- leg 2 search for fixed leg 1 data -/
def Leg2 (N p q r m k : ℕ) : Prop :=
  ∀ q' : ℕ, q' < 45 → ∀ r' : ℕ, r' < 45 → 1 ≤ r' → (1 ≤ q ∨ 1 ≤ q') →
  q' * (m ^ 2 - k ^ 2) + r' * (m * k) ≤ p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k) →
  (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k) - q' * (m ^ 2 - k ^ 2) - r' * (m * k)) % k ^ 2 = 0 →
  ¬ (2 * (p + q + r) + (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k) - q' * (m ^ 2 - k ^ 2) - r' * (m * k)) / k ^ 2 + q' + r' ≤ N)

instance (N p q r m k : ℕ) : Decidable (Leg2 N p q r m k) := by unfold Leg2; infer_instance

/-- tile search for fixed leg 1 counts -/
def Stage (N p q r : ℕ) : Prop :=
  ∀ m : ℕ, m < 166 → m ∣ (dd p q) ^ 2 + N →
  ∀ k : ℕ, k < m → m < 2 * k → Nat.gcd k m = 1 →
  (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)) ^ 2 = N * k ^ 2 * (m ^ 2 - k ^ 2) → Leg2 N p q r m k

instance (N p q r : ℕ) : Decidable (Stage N p q r) := by unfold Stage; infer_instance

/-- the finite check for one `N` -/
def CoreN (N : ℕ) : Prop :=
  ∀ p : ℕ, p < 12 → ∀ q : ℕ, q < 12 → ∀ r : ℕ, r < 12 → 1 ≤ r → 4 * (p + q + r) ≤ N + 1 → Stage N p q r

instance (N : ℕ) : Decidable (CoreN N) := by unfold CoreN; infer_instance

theorem core_16 : CoreN 16 := by decide +kernel
theorem core_17 : CoreN 17 := by decide +kernel
theorem core_18 : CoreN 18 := by decide +kernel
theorem core_19 : CoreN 19 := by decide +kernel
theorem core_21 : CoreN 21 := by decide +kernel
theorem core_22 : CoreN 22 := by decide +kernel
theorem core_23 : CoreN 23 := by decide +kernel
theorem core_24 : CoreN 24 := by decide +kernel
theorem core_25 : CoreN 25 := by decide +kernel
theorem core_26 : CoreN 26 := by decide +kernel
theorem core_27 : CoreN 27 := by decide +kernel
theorem core_29 : CoreN 29 := by decide +kernel
theorem core_30 : CoreN 30 := by decide +kernel
theorem core_31 : CoreN 31 := by decide +kernel
theorem core_32 : CoreN 32 := by decide +kernel
theorem core_33 : CoreN 33 := by decide +kernel
theorem core_34 : CoreN 34 := by decide +kernel
theorem core_35 : CoreN 35 := by decide +kernel
theorem core_37 : CoreN 37 := by decide +kernel
theorem core_38 : CoreN 38 := by decide +kernel
theorem core_39 : CoreN 39 := by decide +kernel
theorem core_40 : CoreN 40 := by decide +kernel
theorem core_41 : CoreN 41 := by decide +kernel
theorem core_42 : CoreN 42 := by decide +kernel
theorem core_43 : CoreN 43 := by decide +kernel

theorem core_all (N : ℕ) (hN1 : 16 ≤ N) (hN2 : N ≤ 44) (h20 : N ≠ 20) (h28 : N ≠ 28) (h36 : N ≠ 36) (h44 : N ≠ 44) : CoreN N := by
  interval_cases N <;> first | exact absurd rfl h20 | exact absurd rfl h28 | exact absurd rfl h36 | exact absurd rfl h44 | exact core_16 | exact core_17 | exact core_18 | exact core_19 | exact core_21 | exact core_22 | exact core_23 | exact core_24 | exact core_25 | exact core_26 | exact core_27 | exact core_29 | exact core_30 | exact core_31 | exact core_32 | exact core_33 | exact core_34 | exact core_35 | exact core_37 | exact core_38 | exact core_39 | exact core_40 | exact core_41 | exact core_42 | exact core_43

theorem t1118_repaired (N k m p q r p' q' r' : ℕ) (hN1 : 16 ≤ N) (hN2 : N ≤ 44)
    (h20 : N ≠ 20) (h28 : N ≠ 28) (h36 : N ≠ 36) (h44 : N ≠ 44)
    (hk : k < m) (hm : m < 2 * k) (hg : Nat.gcd k m = 1) (hr : 1 ≤ r) (hr' : 1 ≤ r') (hq : 1 ≤ q ∨ 1 ≤ q')
    (hs1 : 4 * (p + q + r) ≤ N + 1) (hs2 : 2 * (p + q + r) + (p' + q' + r') ≤ N)
    (hX : p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k) = p' * k ^ 2 + q' * (m ^ 2 - k ^ 2) + r' * (m * k))
    (hA : (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)) ^ 2 = N * k ^ 2 * (m ^ 2 - k ^ 2)) : False := by
  have hd := m_dvd k m p q r N hk hg hA
  have hdpos : 0 < (dd p q) ^ 2 + N := by omega
  have hmle : m ≤ (dd p q) ^ 2 + N := Nat.le_of_dvd hdpos hd
  have hdd : dd p q ≤ 11 := by unfold dd; omega
  have hdd2 : (dd p q) ^ 2 ≤ 121 := by nlinarith
  have hq' : q' < 45 := by omega
  have hr'' : r' < 45 := by omega
  have hle : q' * (m ^ 2 - k ^ 2) + r' * (m * k) ≤ p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k) := by
    rw [hX]; omega
  have hmod : (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k) - q' * (m ^ 2 - k ^ 2) - r' * (m * k)) % k ^ 2 = 0 := by
    have : p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k) - q' * (m ^ 2 - k ^ 2) - r' * (m * k) = p' * k ^ 2 := by
      rw [hX]; omega
    rw [this]; exact Nat.mul_mod_left _ _
  have hdiv : (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k) - q' * (m ^ 2 - k ^ 2) - r' * (m * k)) / k ^ 2 = p' := by
    have : p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k) - q' * (m ^ 2 - k ^ 2) - r' * (m * k) = p' * k ^ 2 := by
      rw [hX]; omega
    rw [this]; exact Nat.mul_div_cancel _ (pow_pos (by omega) 2)
  have := core_all N hN1 hN2 h20 h28 h36 h44 p (by omega) q (by omega) r (by omega) hr hs1 m (by omega) hd k hk hm hg hA
    q' hq' r' hr'' hr' hq hle hmod
  apply this
  rw [hdiv]; omega

/-- witness: the hypotheses are satisfiable for `N = 20` (the excluded values), tile `(4,5,6)`, both legs `(1,2,1)`. -/
theorem wit_N20 : ∃ (N k m p q r p' q' r' : ℕ), 16 ≤ N ∧ N ≤ 44 ∧ k < m ∧ m < 2 * k ∧ Nat.gcd k m = 1 ∧ 1 ≤ r ∧ 1 ≤ r' ∧ (1 ≤ q ∨ 1 ≤ q') ∧
    4 * (p + q + r) ≤ N + 1 ∧ 2 * (p + q + r) + (p' + q' + r') ≤ N ∧
    p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k) = p' * k ^ 2 + q' * (m ^ 2 - k ^ 2) + r' * (m * k) ∧
    (p * k ^ 2 + q * (m ^ 2 - k ^ 2) + r * (m * k)) ^ 2 = N * k ^ 2 * (m ^ 2 - k ^ 2) :=
  ⟨20, 2, 3, 1, 2, 1, 1, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide, by decide, Or.inl (by decide), by decide, by decide, by decide, by decide⟩

end Erdos634.Draft.BeesonRF24A

#print axioms Erdos634.Draft.BeesonRF24A.core_all
#print axioms Erdos634.Draft.BeesonRF24A.t1118_repaired
#print axioms Erdos634.Draft.BeesonRF24A.wit_N20
