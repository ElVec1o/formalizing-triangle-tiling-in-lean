-- Draft/LaczFormal4s.lean -- Laczkovich, DCG 19 (1998), LEMMA 13, formal:
--   `lemma13` : S a system of minimal N (corner values a_i < 2, n >= 1, x,y,z > 0, x+y+z = 1) with N > 120 n.  Then x, y, z are rational with denominator <= 2100
--   (each coordinate l has d <= 2100 with d * v_l an integer).   Cases: z (the largest) = 1/3 (x=y=z), z > 2/3 (`lemma13_a`), 1/3 < z <= 2/3 (`lemma13_b`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemma 13), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4r

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

theorem exists_sorted (v : Fin 3 → ℝ) : ∃ a0 a1 a2 : Fin 3, a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 ∧ v a0 ≤ v a1 ∧ v a1 ≤ v a2 := by
  rcases le_total (v 0) (v 1) with h01 | h01 <;> rcases le_total (v 1) (v 2) with h12 | h12 <;> rcases le_total (v 0) (v 2) with h02 | h02
  · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h12⟩
  · exact ⟨0, 1, 2, by decide, by decide, by decide, h01, h12⟩
  · exact ⟨0, 2, 1, by decide, by decide, by decide, h02, h12⟩
  · exact ⟨2, 0, 1, by decide, by decide, by decide, h02, h01⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, h01, h02⟩
  · exact ⟨1, 2, 0, by decide, by decide, by decide, h12, h02⟩
  · exact ⟨1, 0, 2, by decide, by decide, by decide, h01, h02⟩
  · exact ⟨2, 1, 0, by decide, by decide, by decide, h12, h01⟩

/-- **Laczkovich DCG 19 (1998), Lemma 13.** -/
theorem lemma13 {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1) (hcor : ∀ i, a i < 2)
    (S : MSys n a v) (hmin : S.IsMin) (hn : 0 < n) (hN : 120 * n < S.N) :
    ∀ l, ∃ d : ℕ, 0 < d ∧ d ≤ 2100 ∧ Den (v l) d := by
  obtain ⟨a0, a1, a2, h01, h02, h12, hxy, hyz⟩ := exists_sorted v
  have hs' : v a0 + v a1 + v a2 = 1 := by rw [← sum3' v a0 a1 a2 h01 h02 h12, Fin.sum_univ_three]; exact hs
  have hz3 : 1 / 3 ≤ v a2 := by linarith
  rcases eq_or_lt_of_le hz3 with hz | hz
  · -- z = 1/3, hence x = y = z = 1/3
    have hy : v a1 = 1 / 3 := by linarith [hv a0, hv a1]
    have hx : v a0 = 1 / 3 := by linarith [hv a0, hv a1]
    intro l
    rcases cases3' a0 a1 a2 l h01 h02 h12 with e | e | e <;> rw [e]
    · exact ⟨3, by norm_num, by norm_num, 1, by rw [hx]; norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, 1, by rw [hy]; norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, 1, by rw [← hz]; norm_num⟩
  · by_cases hz2 : v a2 ≤ 2 / 3
    · exact lemma13_b hv hs hcor S hmin hn hN a0 a1 a2 h01 h02 h12 hxy hz hz2
    · push Not at hz2
      obtain ⟨d, hd0, hd, hden⟩ := lemma13_a hv hs hcor S hmin hn hN a0 a1 a2 h01 h02 h12 hz2
      intro l
      exact ⟨d, hd0, by omega, hden l⟩

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.lemma13
