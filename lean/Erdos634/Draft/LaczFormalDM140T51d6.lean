-- Draft/LaczFormalDM140T51d6.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1, A4: from the case-(4) data (n = 6a, tile (a,b,c)/n, vertex equation
--   x < z, conjugate sums) to the finite check `thm51_finite_check` (n = 18, 24, 30 after scaling) and its output.
--   `case4_core` (oriented b <= c): tile shape (a,a,4a), (a,2a,3a)  [print: cases (i)-(iv) among the known triples]  or the residue
--   (4,6,14)/24, (4,2,18)/24, (4,10,10)/24, and a <= 5.  `case4_reduction` handles both orientations (the second zero column gives x' < y').
--   Printed notes: the finite list reads "n = 18, 24, 30" because n | 18, 24 or 30 and the data scales up (`surv_of_CK`, equations (5),(6) scale).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51d5

namespace Erdos634.Draft.LaczFormal4
namespace T51d

theorem cj_scale (f n k a : ℕ) : cjk (f * n) k (f * a) = f * cjk n k a := by
  unfold cjk
  split_ifs
  · rw [show k * (f * a) = f * (k * a) by ring, Nat.mul_mod_mul_left]
  · rw [show k * (f * a) = f * (k * a) by ring, Nat.mul_mod_mul_left]
    exact (Nat.mul_sub f n _).symm

theorem surv_of_CK {n a b c x y z v f : ℕ} (hxz : x < z) (hmin : x = 0 ∨ y = 0) (hv : v = 1 ∨ v = 2)
    (heq : x * a + y * b + z * c = v * n) (hCK : CK n a b c x y z) :
    T51c.Surv (f * n) (f * a) (f * b) (f * c) := by
  refine ⟨x, y, z, v, hxz, hmin, hv, ?_, ?_⟩
  · calc x * (f * a) + y * (f * b) + z * (f * c) = f * (x * a + y * b + z * c) := by ring
      _ = v * (f * n) := by rw [heq]; ring
  · have key : ∀ k, T51c.okk (f * n) (f * a) (f * b) (f * c) x y z k := by
      intro k
      unfold T51c.okk
      intro hk
      have hk' : Nat.Coprime k (2 * n) := Nat.Coprime.coprime_dvd_right ⟨f, by ring⟩ hk
      have h := hCK k hk'
      simp only [sumK_eq, cj_scale]
      have e : x * (f * cjk n k a) + y * (f * cjk n k b) + z * (f * cjk n k c) =
          f * (x * cjk n k a + y * cjk n k b + z * cjk n k c) := by ring
      rw [e]
      rcases h with h | h
      · left; rw [h]
      · right; rw [h]; ring
    exact ⟨key 5, key 7, key 11, key 13⟩

theorem known6 {N A B C : ℕ} (hN : N = 18 ∨ N = 24 ∨ N = 30) (hA : 6 * A = N) (hs : A + B + C = N) (hbc : B ≤ C)
    (h : T51c.known N A B C = true) : (B = A ∧ C = 4 * A) ∨ (B = 2 * A ∧ C = 3 * A) := by
  obtain rfl : C = N - A - B := by omega
  rcases hN with rfl | rfl | rfl
  · obtain rfl : A = 3 := by omega
    have : B ≤ 18 := by omega
    interval_cases B <;> first | (left; omega) | (right; omega) | (exfalso; revert h; decide)
  · obtain rfl : A = 4 := by omega
    have : B ≤ 24 := by omega
    interval_cases B <;> first | (left; omega) | (right; omega) | (exfalso; revert h; decide)
  · obtain rfl : A = 5 := by omega
    have : B ≤ 30 := by omega
    interval_cases B <;> first | (left; omega) | (right; omega) | (exfalso; revert h; decide)

theorem cross {f n b N K : ℕ} (h1 : f * n = N) (h2 : f * b = K) : N * b = K * n := by
  rw [← h1, ← h2]; ring

/-- **A3 + A4 (oriented).** -/
theorem case4_core {n a b c x y z v : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn6 : n = 6 * a)
    (hsum : a + b + c = n) (hg : Nat.gcd a (Nat.gcd b c) = 1) (hbc : b ≤ c) (hxz : x < z) (hv : v = 1 ∨ v = 2)
    (heq : x * a + y * b + z * c = v * n) (hP : Cdat n a b c) (hCK : CK n a b c x y z) :
    a ≤ 5 ∧ ((b = a ∧ c = 4 * a) ∨ (b = 2 * a ∧ c = 3 * a) ∨
      (24 * a = 4 * n ∧ ((24 * b = 6 * n ∧ 24 * c = 14 * n) ∨ (24 * b = 2 * n ∧ 24 * c = 18 * n) ∨
        (24 * b = 10 * n ∧ 24 * c = 10 * n)))) := by
  obtain ⟨x', y', z', v', hxz', hmin', hv', heq', hCK'⟩ := red_min ha hb hc hsum hxz hv heq hP hCK
  have hden := den_case4 ha hb hc hn6 hsum hg hxz' hmin' hv' heq' hP hCK'
  have hmain : ∀ N f : ℕ, (N = 18 ∨ N = 24 ∨ N = 30) → f * n = N →
      a ≤ 5 ∧ ((b = a ∧ c = 4 * a) ∨ (b = 2 * a ∧ c = 3 * a) ∨
      (24 * a = 4 * n ∧ ((24 * b = 6 * n ∧ 24 * c = 14 * n) ∨ (24 * b = 2 * n ∧ 24 * c = 18 * n) ∨
        (24 * b = 10 * n ∧ 24 * c = 10 * n)))) := by
    intro N f hN hfN
    have hf : 0 < f := by
      rcases Nat.eq_zero_or_pos f with h | h
      · subst h; omega
      · exact h
    have ha5 : a ≤ 5 := by
      have : n ≤ N := by rw [← hfN]; exact Nat.le_mul_of_pos_left n hf
      omega
    refine ⟨ha5, ?_⟩
    have hS := surv_of_CK (f := f) hxz' hmin' hv' heq' hCK'
    rw [hfN] at hS
    have hfa : 6 * (f * a) = N := by rw [← hfN, hn6]; ring
    have hfin := T51c.thm51_finite_check (n := N) (a := f * a) (b := f * b) (c := f * c) hN (Or.inr hfa)
      (Nat.mul_pos hf ha) (Nat.mul_pos hf hb) (Nat.mul_pos hf hc) (by rw [← hfN, ← hsum]; ring)
      (Nat.mul_le_mul_left f hbc) hS
    rcases hfin with hk | ⟨hN24, hA4, hr⟩
    · have := known6 hN hfa (by rw [← hfN, ← hsum]; ring) (Nat.mul_le_mul_left f hbc) hk
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨Nat.eq_of_mul_eq_mul_left hf h1, Nat.eq_of_mul_eq_mul_left hf (by rw [h2]; ring)⟩
      · right; left; exact ⟨Nat.eq_of_mul_eq_mul_left hf (by rw [h1]; ring), Nat.eq_of_mul_eq_mul_left hf (by rw [h2]; ring)⟩
    · right; right
      subst hN24
      refine ⟨cross hfN hA4, ?_⟩
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨cross hfN h1, cross hfN h2⟩
      · right; left; exact ⟨cross hfN h1, cross hfN h2⟩
      · right; right; exact ⟨cross hfN h1, cross hfN h2⟩
  rcases hden with ⟨f, hf⟩ | ⟨f, hf⟩ | ⟨f, hf⟩
  · exact hmain 18 f (by simp) (by rw [mul_comm]; exact hf.symm)
  · exact hmain 24 f (by simp) (by rw [mul_comm]; exact hf.symm)
  · exact hmain 30 f (by simp) (by rw [mul_comm]; exact hf.symm)

/-- **Case (4), both orientations.** `vec1`: `x < z` (zero column `c`); `vec2`: `x' < y'` (zero column `b`). -/
theorem case4_reduction {n a b c x y z v x' y' z' v' : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn6 : n = 6 * a)
    (hsum : a + b + c = n) (hg : Nat.gcd a (Nat.gcd b c) = 1) (hP : Cdat n a b c)
    (hxz : x < z) (hv : v = 1 ∨ v = 2) (heq : x * a + y * b + z * c = v * n) (hCK : CK n a b c x y z)
    (hxy' : x' < y') (hv' : v' = 1 ∨ v' = 2) (heq' : x' * a + y' * b + z' * c = v' * n) (hCK' : CK n a b c x' y' z') :
    a ≤ 5 ∧ ((b = a ∧ c = 4 * a) ∨ (b = 4 * a ∧ c = a) ∨ (b = 2 * a ∧ c = 3 * a) ∨ (b = 3 * a ∧ c = 2 * a) ∨
      (24 * a = 4 * n ∧ ((24 * b = 6 * n ∧ 24 * c = 14 * n) ∨ (24 * b = 14 * n ∧ 24 * c = 6 * n) ∨
        (24 * b = 2 * n ∧ 24 * c = 18 * n) ∨ (24 * b = 18 * n ∧ 24 * c = 2 * n) ∨
        (24 * b = 10 * n ∧ 24 * c = 10 * n)))) := by
  rcases le_total b c with hbc | hcb
  · obtain ⟨h5, h⟩ := case4_core ha hb hc hn6 hsum hg hbc hxz hv heq hP hCK
    refine ⟨h5, ?_⟩
    rcases h with h | h | ⟨h0, h | h | h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, Or.inl h⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, Or.inr (Or.inr (Or.inl h))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩)))
  · have hg' : Nat.gcd a (Nat.gcd c b) = 1 := by rw [Nat.gcd_comm c b]; exact hg
    have hP' : Cdat n a c b := fun k hk => by
      obtain ⟨p1, p2, p3, p4⟩ := hP k hk
      exact ⟨p1, p3, p2, by omega⟩
    have hCK2 : CK n a c b x' z' y' := fun k hk => by
      rcases hCK' k hk with h | h
      · left; omega
      · right; omega
    obtain ⟨h5, h⟩ := case4_core (b := c) (c := b) (x := x') (y := z') (z := y') (v := v') ha hc hb hn6 (by omega) hg' hcb
      hxy' hv' (by omega) hP' hCK2
    refine ⟨h5, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h0, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, Or.inr (Or.inl ⟨h2, h1⟩)⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))⟩)))

end T51d
end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.T51d.case4_reduction
