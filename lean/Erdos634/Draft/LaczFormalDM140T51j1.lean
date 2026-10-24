-- Draft/LaczFormalDM140T51j1.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1, the corner count (p,q) = (3,0), a/n = 1/3 (printed p. 91-92, "case (4)"), arithmetic part.
--   `conj_cdat3` (orientation lemma for n = 3a), `den_case3` (n | 18, 24 or 30), `check3B` (finite check, n = 18, 24, 30, a = n/3: the survivors are exactly the tile triples
--   (pi/3, pi/6, pi/2), (pi/3,pi/3,pi/3), (pi/3, pi/12, 7pi/12), (pi/3, pi/30, 19pi/30), (pi/3, 7pi/30, 13pi/30)), `case3_printed` (integer level, `NPrintP`).
--   PRINTED-TEXT GAP (found while formalising, 2026-10-24): the print treats a/n = 1/3 "in the same way" as 1/6, but for 1/3 the vertex equation (0,3,3 ; v = 2), i.e. 3 beta + 3 gamma = 2 pi,
--   is a consequence of 3 alpha = pi and alpha + beta + gamma = pi, so it carries no information (the denominator step "6z | 18,24,30" breaks at y = z = 3, 6v - 5y -> 2y = 3v).
--   The counting argument of Thm 4.1 does NOT force an independent equation when the angles are rational.  Hence `case3_printed` assumes a vertex equation OTHER than (0,3,3 ; 2)
--   (hypothesis `hvec`).  Whether such an equation exists in every dissection with 3 alpha = pi is NOT proved here.
--   STATUS (header refreshed 2026-10-24, comment-only): SUPERSEDED, not imported by the final theorems.  The 'PRINTED-TEXT GAP' claim above (the three triples survive only
--   through the information-free equation (0,3,3;2)) was WITHDRAWN by batch Q27: the printed list for (3,0) is CORRECT (`T51k.adm_survivors`, T51k1; all n: `T51m.thm51_case_iii_exact`, T51m2);
--   only the printed denominator step is defective.  the final unconditional printed-form statement is `T51p.thm51_similar_printed` (Draft/LaczFormalDM140T51p0.lean; also `T51n.thm51_similar_exact`).
--   HYGIENE NOTE (2026-10-24, comment-only; audits internal working notes and batch4): this file (with j1, j3) is UNUSED by the final chain;
--   the withdrawn claim about the information-free equation (0,3,3;2) must not be cited.  Internal audit SOUND WITH GAPS (not VERIFIED; no outside check).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51i7

namespace Erdos634.Draft.LaczFormal4
namespace T51j
open T51d T51dP

theorem conj_cdat3 {n a b c : ℕ} {V : ℕ × ℕ × ℕ → Prop} (ha : 0 < a) (hn3 : n = 3 * a)
    (h : ConjTile n a b c 3 0 V) : Cdat n a b c ∧ ∀ v, V v → CK n a b c v.1 v.2.1 v.2.2 := by
  have key : ∀ k, Nat.Coprime k (2 * n) → ∃ η : Bool, η = decide (k % 6 = 1) ∧
      0 < cj n k a η ∧ 0 < cj n k b η ∧ 0 < cj n k c η ∧ cj n k a η + cj n k b η + cj n k c η = n ∧
      ∀ v, V v → (v.1 * cj n k a η + v.2.1 * cj n k b η + v.2.2 * cj n k c η = n ∨
        v.1 * cj n k a η + v.2.1 * cj n k b η + v.2.2 * cj n k c η = 2 * n) := by
    intro k hk
    obtain ⟨η, h1, h2, h3, h4, h5, h6⟩ := h k hk
    refine ⟨η, ?_, h1, h2, h3, h4, h6⟩
    have hk2 : k % 2 = 1 := by
      have hk' : Nat.Coprime k 2 := Nat.Coprime.coprime_dvd_right (dvd_mul_right 2 n) hk
      have : ¬ 2 ∣ k := fun hd => by
        have := Nat.eq_one_of_dvd_coprimes hk' hd (dvd_refl 2)
        omega
      omega
    have hmod : k * a % n = (k % 3) * a := by rw [hn3]; exact Nat.mul_mod_mul_right a k 3
    have hr : k % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have hlt : (k % 3) * a < 3 * a := Nat.mul_lt_mul_of_pos_right hr ha
    cases η
    · simp only [cj, hmod, Bool.false_eq_true, if_false] at h5
      have : (k % 3) * a = 2 * a := by omega
      have : k % 3 = 2 := Nat.eq_of_mul_eq_mul_right ha this
      simp only [Bool.false_eq, decide_eq_false_iff_not]; omega
    · simp only [cj, hmod, if_true] at h5
      have : (k % 3) * a = 1 * a := by omega
      have : k % 3 = 1 := Nat.eq_of_mul_eq_mul_right ha this
      simp only [Bool.true_eq, decide_eq_true_eq]; omega
  have hc : ∀ (k : ℕ) (η : Bool), η = decide (k % 6 = 1) → ∀ e, cj n k e η = cjk n k e := by
    intro k η hη e; subst hη; unfold cj cjk; by_cases hk : k % 6 = 1 <;> simp [hk]
  refine ⟨fun k hk => ?_, fun v hv k hk => ?_⟩
  · obtain ⟨η, hη, h1, h2, h3, h4, -⟩ := key k hk
    simp only [hc k η hη] at h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  · obtain ⟨η, hη, -, -, -, -, h6⟩ := key k hk
    have := h6 v hv
    simp only [hc k η hη] at this
    exact this

theorem den_L3 {n a b c d n1 c1 L m1 m2 : ℕ} (hn3 : n = 3 * a) (hsum : a + b + c = n)
    (hg : Nat.gcd a (Nat.gcd b c) = 1) (hd : n = d * n1) (hc1 : c = d * c1) (hL1 : L = n1 * m1)
    (hL2 : L = 3 * m2) : n ∣ L := by
  have hLa : n ∣ L * a := ⟨m2, by rw [hL2, hn3]; ring⟩
  have hLc : n ∣ L * c := ⟨m1 * c1, by rw [hL1, hc1, hd]; ring⟩
  have hLb : n ∣ L * b := by
    have e : L * a + L * c + L * b = L * n := by rw [← hsum]; ring
    have : n ∣ L * a + L * c + L * b := by rw [e]; exact ⟨L, by ring⟩
    exact (Nat.dvd_add_right (dvd_add hLa hLc)).mp this
  exact dvd_of_all hg hLa hLb hLc

theorem den_far3 {n a b c : ℕ} (hn3 : n = 3 * a) (hsum : a + b + c = n) (hg : Nat.gcd a (Nat.gcd b c) = 1)
    (hc0 : 0 < c) (hcn : c < n)
    (hFar : ∀ k : ℕ, Nat.Coprime k (2 * n) → 3 * ((k * c) % n) ≤ n ∨ 2 * n ≤ 3 * ((k * c) % n)) :
    n ∣ 18 ∨ n ∣ 24 ∨ n ∣ 30 := by
  obtain ⟨n1, hn1, hcases⟩ := Erdos634.Draft.LaczFormal.lacz_lemma_5_2 hc0 hcn hFar
  obtain ⟨c1, hc1⟩ : Nat.gcd c n ∣ c := Nat.gcd_dvd_left c n
  rcases hcases with rfl | rfl | rfl | rfl
  · left; exact dvd_trans (den_L3 hn3 hsum hg hn1 hc1 (L := 6) (m1 := 2) (m2 := 2) rfl rfl) (by norm_num)
  · right; left; exact dvd_trans (den_L3 hn3 hsum hg hn1 hc1 (L := 12) (m1 := 3) (m2 := 4) rfl rfl) (by norm_num)
  · left; exact dvd_trans (den_L3 hn3 hsum hg hn1 hc1 (L := 6) (m1 := 1) (m2 := 2) rfl rfl) (by norm_num)
  · right; right; exact den_L3 hn3 hsum hg hn1 hc1 (L := 30) (m1 := 3) (m2 := 10) rfl rfl

theorem den_core3 {n a u w t δ x v : ℕ} (hn3 : n = 3 * a) (hsum : u + w = 2 * a)
    (hg : Nat.gcd a (Nat.gcd u w) = 1) (hδ1 : 1 ≤ δ) (hδ5 : δ ≤ 5)
    (heq : t * (u + w) + δ * w + x * a = v * n) : n ∣ 18 ∨ n ∣ 24 ∨ n ∣ 30 := by
  have e1 : 3 * δ * w + 2 * t * n + x * n = 3 * v * n := by
    subst hn3
    rw [hsum] at heq
    nlinarith [heq]
  have h1 : n ∣ 3 * δ * w := by
    have h2 : n ∣ 3 * δ * w + 2 * t * n + x * n := by rw [e1]; exact ⟨3 * v, by ring⟩
    have h3 : n ∣ 2 * t * n + x * n := ⟨2 * t + x, by ring⟩
    have : n ∣ 3 * δ * w + (2 * t * n + x * n) := by rw [← add_assoc]; exact h2
    exact (Nat.dvd_add_left h3).mp this
  have h2 : n ∣ (3 * δ) * a := ⟨δ, by rw [hn3]; ring⟩
  have h3 : n ∣ (3 * δ) * u := by
    have e : 3 * δ * u + 3 * δ * w = 2 * δ * n := by rw [hn3, ← mul_add, hsum]; ring
    have : n ∣ 3 * δ * u + 3 * δ * w := by rw [e]; exact ⟨2 * δ, by ring⟩
    exact (Nat.dvd_add_left h1).mp this
  have hD := dvd_of_all hg h2 h3 (by simpa [mul_assoc] using h1)
  interval_cases δ
  · left; exact dvd_trans hD (by norm_num)
  · left; exact dvd_trans hD (by norm_num)
  · left; exact dvd_trans hD (by norm_num)
  · right; left; exact dvd_trans hD (by norm_num)
  · right; right; exact dvd_trans hD (by norm_num)

/-- **Denominators for `n = 3a`**: a vertex equation with `x < z`, `min(x,y) = 0` other than `(0,3,3 ; 2)` forces `n | 18, 24` or `30`. -/
theorem den_case3 {n a b c x y z v : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn3 : n = 3 * a)
    (hsum : a + b + c = n) (hg : Nat.gcd a (Nat.gcd b c) = 1) (hxz : x < z) (hmin : x = 0 ∨ y = 0)
    (hv : v = 1 ∨ v = 2) (heq : x * a + y * b + z * c = v * n) (hnd : ¬ (x = 0 ∧ y = 3 ∧ z = 3 ∧ v = 2))
    (hP : Cdat n a b c) (hCK : CK n a b c x y z) :
    n ∣ 18 ∨ n ∣ 24 ∨ n ∣ 30 := by
  have hn : 0 < n := by omega
  obtain ⟨hFc, hFb⟩ := far_of_CK hn hP hCK
  by_cases hz6 : 6 ≤ z
  · exact den_far3 hn3 hsum hg hc (by omega) (hFc hz6)
  by_cases hy6 : 6 ≤ y
  · have hg' : Nat.gcd a (Nat.gcd c b) = 1 := by rw [Nat.gcd_comm c b]; exact hg
    exact den_far3 hn3 (by omega) hg' hb (by omega) (hFb hy6)
  push Not at hz6 hy6
  have hbc : b + c = 2 * a := by omega
  have hbc' : c + b = 2 * a := by omega
  have hg' : Nat.gcd a (Nat.gcd c b) = 1 := by rw [Nat.gcd_comm c b]; exact hg
  by_cases hy0 : y = 0
  · subst hy0
    refine den_core3 (u := b) (w := c) (t := 0) (δ := z) (x := x) (v := v) hn3 hbc hg (by omega) (by omega) ?_
    simpa using (by linarith : z * c + x * a = v * n)
  · have hx0 : x = 0 := by omega
    subst hx0
    rcases lt_trichotomy y z with hlt | heq' | hgt
    · obtain ⟨δ, hδ⟩ : ∃ δ, z = y + δ := ⟨z - y, by omega⟩
      refine den_core3 (u := b) (w := c) (t := y) (δ := δ) (x := 0) (v := v) hn3 hbc hg (by omega) (by omega) ?_
      subst hδ; nlinarith [heq]
    · exfalso
      subst heq'
      have : y * (b + c) = v * n := by nlinarith [heq]
      rw [hbc, hn3] at this
      have : y * 2 = v * 3 := by
        have h' : (y * 2) * a = (v * 3) * a := by nlinarith [this]
        exact Nat.eq_of_mul_eq_mul_right ha h'
      apply hnd
      rcases hv with rfl | rfl <;> omega
    · obtain ⟨δ, hδ⟩ : ∃ δ, y = z + δ := ⟨y - z, by omega⟩
      refine den_core3 (u := c) (w := b) (t := z) (δ := δ) (x := 0) (v := v) hn3 hbc' hg' (by omega) (by omega) ?_
      subst hδ; nlinarith [heq]

end T51j
end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.T51j.conj_cdat3
#print axioms Erdos634.Draft.LaczFormal4.T51j.den_case3
