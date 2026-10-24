-- Draft/LaczFormalDM140T51i7.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1: the PRINTED output for rational angles (integer level), part 2.
--   `a2_reductionP`, `thm51_arith_reductionP`: `T51d.a2_reduction`, `T51d.thm51_arith_reduction` with the conclusion `NPrintP` (the printed list) instead of `NOutP`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51i6

namespace Erdos634.Draft.LaczFormal4
namespace T51dP
open T51d

theorem a2_reductionP {n a b c p q : ℕ} {V : ℕ × ℕ × ℕ → Prop}
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = n)
    (hg : Nat.gcd a (Nat.gcd b c) = 1) (hp : 3 ≤ p) (hqp : q ≤ p) (hnot : ¬ (p = 3 ∧ q = 0))
    (hpq : p * a + q * b = n) (hconj : ConjTile n a b c p q V)
    (u0 u1 u2 w0 w1 w2 : ℕ) (hu : u0 + u1 + u2 = p) (hw : w0 + w1 + w2 = q)
    (h0 : 0 < u0 + w0) (h1 : 0 < u1 + w1) (h2 : 0 < u2 + w2) :
    (p = 4 ∧ q = 0 ∧ n = 4 * a ∧ T3z (tg a b u0 u1 u2 w0 w1 w2) a a (2 * a)) ∨
    NPrintP (n : ℤ) a b c (tg a b u0 u1 u2 w0 w1 w2) ∨ (p = 6 ∧ q = 0 ∧ n = 6 * a) := by
  have hvals := a2_values hn ha hb hsum hp hpq hconj
  have hfam : ∀ (e M s : ℕ), caseP e M = true → M ≤ 10 → 1 ≤ e → a = e * s → n = M * s → 0 < q →
      NPrintP (n : ℤ) a b c (tg a b u0 u1 u2 w0 w1 w2) := fun e M s hcB hM he ha_ hn_ hq0 =>
    fam_genP hcB hM he ha_ hn_ (Nat.pos_of_ne_zero (by rintro rfl; omega)) hb hc hsum hg hp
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
    · right; left; exact hfam 1 4 a caseP_4 (by norm_num) le_rfl (by ring) (by omega) hq
  · rcases Nat.eq_zero_or_pos q with hq | hq
    · right; right
      exact ⟨hq0 6 (by omega) hq, hq, h⟩
    · right; left; exact hfam 1 6 a caseP_6 (by norm_num) le_rfl (by ring) (by omega) hq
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
    · right; left; exact hfam 1 10 a caseP_10 le_rfl le_rfl (by ring) (by omega) hq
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
      exact hfam 3 10 s caseP_3_10 le_rfl (by norm_num) hs1 hs2 hq

def shapeP : Bool :=
  (List.range 6).all fun a => !decide (0 < a) ||
    (tgtP (6 * a) a a (4 * a) 6 0 && tgtP (6 * a) a (4 * a) a 6 0 && tgtP (6 * a) a (2 * a) (3 * a) 6 0 &&
      tgtP (6 * a) a (3 * a) (2 * a) 6 0)

theorem shapeP_true : shapeP = true := by decide +kernel

theorem shape_soundP {a : ℕ} (ha : 0 < a) (ha5 : a ≤ 5) :
    tgtP (6 * a) a a (4 * a) 6 0 = true ∧ tgtP (6 * a) a (4 * a) a 6 0 = true ∧
    tgtP (6 * a) a (2 * a) (3 * a) 6 0 = true ∧ tgtP (6 * a) a (3 * a) (2 * a) 6 0 = true := by
  have h := shapeP_true
  simp only [shapeP, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, Bool.and_eq_true] at h
  rcases h a (by omega) with hh | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  · exact absurd ha hh
  · exact ⟨h1, h2, h3, h4⟩

theorem thm51_arith_reductionP {n a b c p q : ℕ} {V : ℕ × ℕ × ℕ → Prop}
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hsum : a + b + c = n)
    (hg : Nat.gcd a (Nat.gcd b c) = 1) (hp : 3 ≤ p) (hqp : q ≤ p) (hnot : ¬ (p = 3 ∧ q = 0))
    (hpq : p * a + q * b = n) (hconj : ConjTile n a b c p q V)
    (u0 u1 u2 w0 w1 w2 : ℕ) (hu : u0 + u1 + u2 = p) (hw : w0 + w1 + w2 = q)
    (h0 : 0 < u0 + w0) (h1 : 0 < u1 + w1) (h2 : 0 < u2 + w2)
    (hvec1 : ∃ x y z v : ℕ, x < z ∧ (v = 1 ∨ v = 2) ∧ x * a + y * b + z * c = v * n ∧ V (x, y, z))
    (hvec2 : q = 0 → ∃ x y z v : ℕ, x < y ∧ (v = 1 ∨ v = 2) ∧ x * a + y * b + z * c = v * n ∧ V (x, y, z)) :
    (p = 4 ∧ q = 0 ∧ n = 4 * a ∧ T3z (tg a b u0 u1 u2 w0 w1 w2) a a (2 * a)) ∨
    NPrintP (n : ℤ) a b c (tg a b u0 u1 u2 w0 w1 w2) ∨ Resid n a b c := by
  rcases a2_reductionP hn ha hb hc hsum hg hp hqp hnot hpq hconj u0 u1 u2 w0 w1 w2 hu hw h0 h1 h2 with
    e1 | hN | ⟨hp6, hq0, hn6⟩
  · exact Or.inl e1
  · exact Or.inr (Or.inl hN)
  · subst hp6 hq0
    obtain ⟨hP, hV⟩ := conj_cdat ha hn6 hconj
    obtain ⟨x, y, z, v, hxz, hv, heq, hVx⟩ := hvec1
    obtain ⟨x', y', z', v', hxy', hv', heq', hVx'⟩ := hvec2 rfl
    have hCK := hV _ hVx
    have hCK' := hV _ hVx'
    obtain ⟨h5, hcase⟩ := case4_reduction ha hb hc hn6 hsum hg hP hxz hv heq hCK hxy' hv' heq' hCK'
    have hsh := shape_soundP ha h5
    rcases hcase with ⟨s1, s2⟩ | ⟨s1, s2⟩ | ⟨s1, s2⟩ | ⟨s1, s2⟩ | hr
    · right; left; rw [hn6, s1, s2]; exact tgtP_sound hsh.1 u0 u1 u2 w0 w1 w2 hu hw h0 h1 h2
    · right; left; rw [hn6, s1, s2]; exact tgtP_sound hsh.2.1 u0 u1 u2 w0 w1 w2 hu hw h0 h1 h2
    · right; left; rw [hn6, s1, s2]; exact tgtP_sound hsh.2.2.1 u0 u1 u2 w0 w1 w2 hu hw h0 h1 h2
    · right; left; rw [hn6, s1, s2]; exact tgtP_sound hsh.2.2.2 u0 u1 u2 w0 w1 w2 hu hw h0 h1 h2
    · right; right; exact hr

end T51dP
end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.T51dP.thm51_arith_reductionP
