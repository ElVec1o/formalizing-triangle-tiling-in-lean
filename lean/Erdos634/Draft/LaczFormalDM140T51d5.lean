-- Draft/LaczFormalDM140T51d5.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1, A3: "one of the numbers 18, 24, 30 is a common denominator"
--   (printed p. 92), for the tile with a/n = 1/6, p = 6, q = 0, in the minimal denominator n (gcd(a,b,c) = 1), as `n | 18 or n | 24 or n | 30`.
--   Branch z >= 6 or y >= 6: conjugate bound (Lemma 5.2 applied to c, resp. b) gives n | 6, 12 or 30 (print: "12 and 30", read: n | 24 or 30).
--   Branch y, z <= 5: the explicit denominator 6z (x > 0, y = 0) or 6(z-y) (x = 0).  Printed slip noted: in the print "6 z divides one of 18, 24, 30"
--   needs z <= 5 only; here the case x = 0, y = z is excluded by 6v - 5y /= 0 (arithmetic below).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51d4

namespace Erdos634.Draft.LaczFormal4
namespace T51d

theorem dvd_of_all {n D a b c : ℕ} (hg : Nat.gcd a (Nat.gcd b c) = 1) (h1 : n ∣ D * a) (h2 : n ∣ D * b)
    (h3 : n ∣ D * c) : n ∣ D := by
  have := Nat.dvd_gcd h1 (Nat.dvd_gcd h2 h3)
  rwa [Nat.gcd_mul_left, Nat.gcd_mul_left, hg, mul_one] at this

theorem den_L {n a b c d n1 c1 L m1 m2 : ℕ} (hn6 : n = 6 * a) (hsum : a + b + c = n)
    (hg : Nat.gcd a (Nat.gcd b c) = 1) (hd : n = d * n1) (hc1 : c = d * c1) (hL1 : L = n1 * m1)
    (hL2 : L = 6 * m2) : n ∣ L := by
  have hLa : n ∣ L * a := ⟨m2, by rw [hL2, hn6]; ring⟩
  have hLc : n ∣ L * c := ⟨m1 * c1, by rw [hL1, hc1, hd]; ring⟩
  have hLb : n ∣ L * b := by
    have e : L * a + L * c + L * b = L * n := by rw [← hsum]; ring
    have : n ∣ L * a + L * c + L * b := by rw [e]; exact ⟨L, by ring⟩
    exact (Nat.dvd_add_right (dvd_add hLa hLc)).mp this
  exact dvd_of_all hg hLa hLb hLc

theorem den_far {n a b c : ℕ} (hn6 : n = 6 * a) (hsum : a + b + c = n) (hg : Nat.gcd a (Nat.gcd b c) = 1)
    (hc0 : 0 < c) (hcn : c < n)
    (hFar : ∀ k : ℕ, Nat.Coprime k (2 * n) → 3 * ((k * c) % n) ≤ n ∨ 2 * n ≤ 3 * ((k * c) % n)) :
    n ∣ 18 ∨ n ∣ 24 ∨ n ∣ 30 := by
  obtain ⟨n1, hn1, hcases⟩ := Erdos634.Draft.LaczFormal.lacz_lemma_5_2 hc0 hcn hFar
  obtain ⟨c1, hc1⟩ : Nat.gcd c n ∣ c := Nat.gcd_dvd_left c n
  rcases hcases with rfl | rfl | rfl | rfl
  · left; exact dvd_trans (den_L hn6 hsum hg hn1 hc1 (L := 6) (m1 := 2) (m2 := 1) rfl rfl) (by norm_num)
  · right; left; exact dvd_trans (den_L hn6 hsum hg hn1 hc1 (L := 12) (m1 := 3) (m2 := 2) rfl rfl) (by norm_num)
  · left; exact dvd_trans (den_L hn6 hsum hg hn1 hc1 (L := 6) (m1 := 1) (m2 := 1) rfl rfl) (by norm_num)
  · right; right; exact den_L hn6 hsum hg hn1 hc1 (L := 30) (m1 := 3) (m2 := 5) rfl rfl

theorem far_of_coef {n e k m : ℕ} (hn : 0 < n) (hm : 6 ≤ m) (hb : m * cjk n k e ≤ 2 * n) :
    3 * ((k * e) % n) ≤ n ∨ 2 * n ≤ 3 * ((k * e) % n) := by
  have h6 : 6 * cjk n k e ≤ 2 * n := le_trans (Nat.mul_le_mul_right _ hm) hb
  have hlt := Nat.mod_lt (k * e) hn
  unfold cjk at h6
  split_ifs at h6
  · left; omega
  · right; omega

theorem far_of_CK {n a b c x y z : ℕ} (hn : 0 < n) (hP : Cdat n a b c) (hCK : CK n a b c x y z) :
    (6 ≤ z → ∀ k : ℕ, Nat.Coprime k (2 * n) → 3 * ((k * c) % n) ≤ n ∨ 2 * n ≤ 3 * ((k * c) % n)) ∧
    (6 ≤ y → ∀ k : ℕ, Nat.Coprime k (2 * n) → 3 * ((k * b) % n) ≤ n ∨ 2 * n ≤ 3 * ((k * b) % n)) := by
  constructor
  · intro hz k hk
    refine far_of_coef hn hz ?_
    have := hCK k hk
    omega
  · intro hy k hk
    refine far_of_coef hn hy ?_
    have := hCK k hk
    omega

theorem den_core {n a u w t δ x v : ℕ} (hn6 : n = 6 * a) (hsum : u + w = 5 * a)
    (hg : Nat.gcd a (Nat.gcd u w) = 1) (hδ1 : 1 ≤ δ) (hδ5 : δ ≤ 5)
    (heq : t * (u + w) + δ * w + x * a = v * n) : n ∣ 18 ∨ n ∣ 24 ∨ n ∣ 30 := by
  have e1 : 6 * δ * w + 5 * t * n + x * n = 6 * v * n := by
    subst hn6
    rw [hsum] at heq
    nlinarith [heq]
  have h1 : n ∣ 6 * δ * w := by
    have h2 : n ∣ 6 * δ * w + 5 * t * n + x * n := by rw [e1]; exact ⟨6 * v, by ring⟩
    have h3 : n ∣ 5 * t * n + x * n := ⟨5 * t + x, by ring⟩
    have : n ∣ 6 * δ * w + (5 * t * n + x * n) := by rw [← add_assoc]; exact h2
    exact (Nat.dvd_add_left h3).mp this
  have h2 : n ∣ (6 * δ) * a := ⟨δ, by rw [hn6]; ring⟩
  have h3 : n ∣ (6 * δ) * u := by
    have e : 6 * δ * u + 6 * δ * w = 5 * δ * n := by rw [hn6, ← mul_add, hsum]; ring
    have : n ∣ 6 * δ * u + 6 * δ * w := by rw [e]; exact ⟨5 * δ, by ring⟩
    exact (Nat.dvd_add_left h1).mp this
  have hD := dvd_of_all hg h2 h3 (by simpa [mul_assoc] using h1)
  interval_cases δ
  · left; exact dvd_trans hD (by norm_num)
  · right; left; exact dvd_trans hD (by norm_num)
  · left; exact dvd_trans hD (by norm_num)
  · right; left; exact dvd_trans hD (by norm_num)
  · right; right; exact hD

/-- **A3** (denominators): `n = 6a`, vertex equation with `x < z`, `min(x,y) = 0`, conjugate sums in `{n, 2n}`  ==>  `n | 18, 24` or `30`. -/
theorem den_case4 {n a b c x y z v : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn6 : n = 6 * a)
    (hsum : a + b + c = n) (hg : Nat.gcd a (Nat.gcd b c) = 1) (hxz : x < z) (hmin : x = 0 ∨ y = 0)
    (hv : v = 1 ∨ v = 2) (heq : x * a + y * b + z * c = v * n) (hP : Cdat n a b c) (hCK : CK n a b c x y z) :
    n ∣ 18 ∨ n ∣ 24 ∨ n ∣ 30 := by
  have hn : 0 < n := by omega
  obtain ⟨hFc, hFb⟩ := far_of_CK hn hP hCK
  by_cases hz6 : 6 ≤ z
  · exact den_far hn6 hsum hg hc (by omega) (hFc hz6)
  by_cases hy6 : 6 ≤ y
  · have hg' : Nat.gcd a (Nat.gcd c b) = 1 := by rw [Nat.gcd_comm c b]; exact hg
    exact den_far hn6 (by omega) hg' hb (by omega) (hFb hy6)
  push Not at hz6 hy6
  have hbc : b + c = 5 * a := by omega
  have hbc' : c + b = 5 * a := by omega
  have hg' : Nat.gcd a (Nat.gcd c b) = 1 := by rw [Nat.gcd_comm c b]; exact hg
  by_cases hy0 : y = 0
  · subst hy0
    refine den_core (u := b) (w := c) (t := 0) (δ := z) (x := x) (v := v) hn6 hbc hg (by omega) (by omega) ?_
    simpa using (by linarith : z * c + x * a = v * n)
  · have hx0 : x = 0 := by omega
    subst hx0
    rcases lt_trichotomy y z with hlt | heq' | hgt
    · obtain ⟨δ, hδ⟩ : ∃ δ, z = y + δ := ⟨z - y, by omega⟩
      refine den_core (u := b) (w := c) (t := y) (δ := δ) (x := 0) (v := v) hn6 hbc hg (by omega) (by omega) ?_
      subst hδ; nlinarith [heq]
    · exfalso
      subst heq'
      have : y * (b + c) = v * n := by nlinarith [heq]
      rw [hbc, hn6] at this
      have : y * 5 = v * 6 := by
        have h' : (y * 5) * a = (v * 6) * a := by nlinarith [this]
        exact Nat.eq_of_mul_eq_mul_right ha h'
      omega
    · obtain ⟨δ, hδ⟩ : ∃ δ, y = z + δ := ⟨y - z, by omega⟩
      refine den_core (u := c) (w := b) (t := z) (δ := δ) (x := 0) (v := v) hn6 hbc' hg' (by omega) (by omega) ?_
      subst hδ; nlinarith [heq]

end T51d
end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.T51d.den_case4
