-- Draft/LaczFormalDM140T51d3.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1, A2 assembled: `a2_reduction`.
--   a/n = 1/3: impossible (front lemma excludes (p,q) = (3,0)); 1/4: p = 4 (E1) or the families; 1/6: p = 6 (case (4)) or families;
--   1/10: q = 0 killed by k = 3 mod 10 (CRT lift), else families; 3/10: q = 0 impossible (3p = 10), else families.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51d2

namespace Erdos634.Draft.LaczFormal4
namespace T51d

theorem a2_reduction {n a b c p q : ℕ} {V : ℕ × ℕ × ℕ → Prop}
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = n)
    (hg : Nat.gcd a (Nat.gcd b c) = 1) (hp : 3 ≤ p) (hqp : q ≤ p) (hnot : ¬ (p = 3 ∧ q = 0))
    (hpq : p * a + q * b = n) (hconj : ConjTile n a b c p q V)
    (u0 u1 u2 w0 w1 w2 : ℕ) (hu : u0 + u1 + u2 = p) (hw : w0 + w1 + w2 = q)
    (h0 : 0 < u0 + w0) (h1 : 0 < u1 + w1) (h2 : 0 < u2 + w2) :
    (p = 4 ∧ q = 0 ∧ n = 4 * a ∧ T3z (tg a b u0 u1 u2 w0 w1 w2) a a (2 * a)) ∨
    NOutP (n : ℤ) a b c (tg a b u0 u1 u2 w0 w1 w2) ∨ (p = 6 ∧ q = 0 ∧ n = 6 * a) := by
  have hvals := a2_values hn ha hb hsum hp hpq hconj
  have hfam : ∀ (e M s : ℕ), caseB e M = true → M ≤ 10 → 1 ≤ e → a = e * s → n = M * s → 0 < q →
      NOutP (n : ℤ) a b c (tg a b u0 u1 u2 w0 w1 w2) := fun e M s hcB hM he ha_ hn_ hq0 =>
    fam_gen hcB hM he ha_ hn_ (Nat.pos_of_ne_zero (by rintro rfl; omega)) hb hc hsum hg hp
      hq0 hqp hpq hconj u0 u1 u2 w0 w1 w2 hu hw h0 h1 h2
  have hq0 : ∀ M : ℕ, n = M * a → q = 0 → p = M := by
    intro M hM hq
    subst hq
    have : p * a = M * a := by omega
    exact Nat.eq_of_mul_eq_mul_right ha this
  rcases hvals with h | h | h | h | h
  · exfalso
    have : p = 3 := by
      by_contra hne
      have := Nat.mul_le_mul_right a (show 4 ≤ p by omega)
      omega
    have hq : q = 0 := by
      subst this
      have : q * b = 0 := by omega
      rcases Nat.mul_eq_zero.mp this with h' | h'
      · exact h'
      · omega
    exact hnot ⟨this, hq⟩
  · rcases Nat.eq_zero_or_pos q with hq | hq
    · left
      have hp4 := hq0 4 (by omega) hq
      subst hq
      refine ⟨hp4, rfl, h, ?_⟩
      have hw0 : w0 = 0 := by omega
      have hw1 : w1 = 0 := by omega
      have hw2 : w2 = 0 := by omega
      subst hw0 hw1 hw2
      have : (u0 = 1 ∧ u1 = 1 ∧ u2 = 2) ∨ (u0 = 1 ∧ u1 = 2 ∧ u2 = 1) ∨ (u0 = 2 ∧ u1 = 1 ∧ u2 = 1) := by omega
      rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [T3z, tg]
    · right; left; exact hfam 1 4 a caseB_4 (by norm_num) le_rfl (by ring) (by omega) hq
  · rcases Nat.eq_zero_or_pos q with hq | hq
    · right; right
      exact ⟨hq0 6 (by omega) hq, hq, h⟩
    · right; left; exact hfam 1 6 a caseB_6 (by norm_num) le_rfl (by ring) (by omega) hq
  · rcases Nat.eq_zero_or_pos q with hq | hq
    · exfalso
      have hp10 := hq0 10 (by omega) hq
      subst hq hp10
      obtain ⟨k, hk1, hk2⟩ := lift_coprime 3 10 (2 * n) (by decide) (by norm_num) (by omega)
      obtain ⟨η, -, -, -, -, h5, -⟩ := hconj k hk2
      have hka : k * a % n = 3 * a := by
        obtain ⟨j, hj⟩ : ∃ j, k = 10 * j + 3 := ⟨k / 10, by omega⟩
        have : k * a = n * j + 3 * a := by rw [hj, h]; ring
        rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      cases η <;> simp [cj, hka] at h5 <;> omega
    · right; left; exact hfam 1 10 a caseB_10 le_rfl le_rfl (by ring) (by omega) hq
  · rcases Nat.eq_zero_or_pos q with hq | hq
    · exfalso
      subst hq
      obtain ⟨s, hs1, hs2⟩ : ∃ s, a = 3 * s ∧ n = 10 * s := ⟨a / 3, by omega, by omega⟩
      have : p * 3 = 10 := by
        have : p * (3 * s) = 10 * s := by rw [← hs1, ← hs2]; omega
        have h' : (p * 3) * s = 10 * s := by rw [mul_assoc]; exact this
        exact Nat.eq_of_mul_eq_mul_right (by omega) h'
      omega
    · right; left
      obtain ⟨s, hs1, hs2⟩ : ∃ s, a = 3 * s ∧ n = 10 * s := ⟨a / 3, by omega, by omega⟩
      exact hfam 3 10 s caseB_3_10 le_rfl (by norm_num) hs1 hs2 hq

end T51d
end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.T51d.a2_reduction
