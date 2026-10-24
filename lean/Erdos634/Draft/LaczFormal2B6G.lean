import Mathlib
import Erdos634.Draft.LaczFormal2B6F

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.8, irregular right-triangle case, part G: `assemble`, `assemble_pi3`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.8, p.341-342), Beeson-Zhang.
Scale-free passage from "rectangle sides are non-negative integer combinations of the three tile sides, and the area is `N` tile
areas" to "one side is a positive integer multiple of one leg, the other of the other leg" (the conclusion of Lemma 3.8).
-/

open scoped Classical

namespace Erdos634.Laczkovich.L2B6G

open Erdos634.Laczkovich.Combi2 Erdos634.Laczkovich.L2B6F

theorem assemble {α h W H : ℝ} (hcore : Core38 α) (hc : 0 < Real.cos α) (hs : 0 < Real.sin α) (hh : 0 < h)
    (hW : 0 < W) (hH : 0 < H) (n0 n1 n2 m0 m1 m2 N : ℕ) (hN : 0 < N)
    (hWs : W = n0 * (h * Real.sin α) + n1 * h + n2 * (h * Real.cos α))
    (hHs : H = m0 * (h * Real.sin α) + m1 * h + m2 * (h * Real.cos α))
    (harea : W * H = N * ((h * Real.sin α) * (h * Real.cos α)) / 2) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      ((W = a * (h * Real.sin α) ∧ H = b * (h * Real.cos α)) ∨
       (W = a * (h * Real.cos α) ∧ H = b * (h * Real.sin α))) := by
  have heq : ((n2 : ℝ) * Real.cos α + n0 * Real.sin α + n1) * ((m2 : ℝ) * Real.cos α + m0 * Real.sin α + m1)
      = (N / 2) * Real.cos α * Real.sin α := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hh.ne')
    rw [hWs, hHs] at harea
    linear_combination harea
  rcases hcore n2 n0 n1 m2 m0 m1 N hN heq with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · subst h1; subst h2; subst h3; subst h4
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at hWs hHs
    have ha : 0 < n0 := by
      rcases Nat.eq_zero_or_pos n0 with h0 | h0
      · subst h0; simp at hWs; linarith
      · exact h0
    have hb : 0 < m2 := by
      rcases Nat.eq_zero_or_pos m2 with h0 | h0
      · subst h0; simp at hHs; linarith
      · exact h0
    exact ⟨n0, m2, ha, hb, Or.inl ⟨hWs, hHs⟩⟩
  · subst h1; subst h2; subst h3; subst h4
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at hWs hHs
    have ha : 0 < n2 := by
      rcases Nat.eq_zero_or_pos n2 with h0 | h0
      · subst h0; simp at hWs; linarith
      · exact h0
    have hb : 0 < m0 := by
      rcases Nat.eq_zero_or_pos m0 with h0 | h0
      · subst h0; simp at hHs; linarith
      · exact h0
    exact ⟨n2, m0, ha, hb, Or.inr ⟨hWs, hHs⟩⟩

theorem assemble_pi3 {h W H : ℝ} (hh : 0 < h) (hW : 0 < W) (hH : 0 < H) (n0 n1 n2 m0 m1 m2 N : ℕ) (hN : 0 < N)
    (hWs : W = n0 * (h * Real.sin (Real.pi / 3)) + n1 * h + n2 * (h * Real.cos (Real.pi / 3)))
    (hHs : H = m0 * (h * Real.sin (Real.pi / 3)) + m1 * h + m2 * (h * Real.cos (Real.pi / 3)))
    (harea : W * H = N * ((h * Real.sin (Real.pi / 3)) * (h * Real.cos (Real.pi / 3))) / 2) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      ((W = a * (h * Real.sin (Real.pi / 3)) ∧ H = b * (h * Real.cos (Real.pi / 3))) ∨
       (W = a * (h * Real.cos (Real.pi / 3)) ∧ H = b * (h * Real.sin (Real.pi / 3)))) := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [Real.sin_pi_div_three, Real.cos_pi_div_three] at hWs hHs harea ⊢
  have heq : ((n0 : ℝ) * Real.sqrt 3 + (n2 + 2 * n1 : ℕ)) * ((m0 : ℝ) * Real.sqrt 3 + (m2 + 2 * m1 : ℕ))
      = (N / 2) * Real.sqrt 3 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hh.ne')
    rw [hWs, hHs] at harea
    push_cast
    linear_combination 4 * harea
  rcases lem38_case23 n0 (n2 + 2 * n1) m0 (m2 + 2 * m1) N hN heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- n0 = 0, m2 + 2 m1 = 0
    subst h1
    have hm2 : m2 = 0 := by omega
    have hm1 : m1 = 0 := by omega
    subst hm2; subst hm1
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at hWs hHs
    have ha : 0 < n2 + 2 * n1 := by
      rcases Nat.eq_zero_or_pos (n2 + 2 * n1) with h0 | h0
      · have hn2 : n2 = 0 := by omega
        have hn1 : n1 = 0 := by omega
        rw [hn2, hn1] at hWs; simp at hWs; linarith
      · exact h0
    have hb : 0 < m0 := by
      rcases Nat.eq_zero_or_pos m0 with h0 | h0
      · subst h0; simp at hHs; linarith
      · exact h0
    refine ⟨n2 + 2 * n1, m0, ha, hb, Or.inr ⟨?_, ?_⟩⟩
    · push_cast; linarith [hWs]
    · linarith [hHs]
  · -- n2 + 2 n1 = 0, m0 = 0
    subst h2
    have hn2 : n2 = 0 := by omega
    have hn1 : n1 = 0 := by omega
    subst hn2; subst hn1
    simp only [Nat.cast_zero, zero_mul, add_zero, zero_add] at hWs hHs
    have ha : 0 < n0 := by
      rcases Nat.eq_zero_or_pos n0 with h0 | h0
      · subst h0; simp at hWs; linarith
      · exact h0
    have hb : 0 < m2 + 2 * m1 := by
      rcases Nat.eq_zero_or_pos (m2 + 2 * m1) with h0 | h0
      · have hm2' : m2 = 0 := by omega
        have hm1' : m1 = 0 := by omega
        rw [hm2', hm1'] at hHs; simp at hHs; linarith
      · exact h0
    refine ⟨n0, m2 + 2 * m1, ha, hb, Or.inl ⟨?_, ?_⟩⟩
    · linarith [hWs]
    · push_cast; linarith [hHs]

end Erdos634.Laczkovich.L2B6G

#print axioms Erdos634.Laczkovich.L2B6G.assemble
#print axioms Erdos634.Laczkovich.L2B6G.assemble_pi3
