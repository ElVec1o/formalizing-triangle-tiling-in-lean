-- Draft/LaczFormalDM140T51j3.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1, corner count (p,q) = (3,0): `case3_printed` and a witness.
--   `case3_printed` : tile (a,b,c)/n with 3a = n, gcd(a,b,c) = 1, the conjugate-tiling data `ConjTile n a b c 3 0 V`, target (u_i a), and a vertex equation
--   (x,y,z ; v) in V with x < z, min(x,y) = 0, NOT the dependent one (0,3,3 ; 2)  ==>  `NPrintP` (printed Thm 5.1 list) for the target (a,a,a).
--   Computed (python, same data as `check3B`): with the dependent equation excluded the only survivors for n = 18,24,30 are (pi/3,pi/6,pi/2) and (pi/3,pi/3,pi/3);
--   the three printed triples (pi/3,pi/12,7pi/12), (pi/3,pi/30,19pi/30), (pi/3,7pi/30,13pi/30) survive ONLY through (0,3,3 ; 2), i.e. through the information-free equation.
--   So the printed list of four triples for (3,0) is not what the print's argument yields; it is the part of the problem left open when no independent vertex equation exists.
--   `case3_witness`: all hypotheses are satisfiable (equilateral tile, n = 3, V = {(0,0,3)}).
--   STATUS (header refreshed 2026-10-24, comment-only): SUPERSEDED, not imported by the final theorems.  The claim that the three triples (pi/3,pi/12,7pi/12),
--   (pi/3,pi/30,19pi/30), (pi/3,7pi/30,13pi/30) survive ONLY through (0,3,3;2) is WITHDRAWN (Q27): they are genuine survivors of the admissibility condition (`T51k.adm_survivors`,
--   `T51m.thm51_case_iii_exact`).  The witness `case3_witness` and the computation shape remain valid as stated.  the final unconditional printed-form statement is `T51p.thm51_similar_printed` (Draft/LaczFormalDM140T51p0.lean; also `T51n.thm51_similar_exact`).
--   HYGIENE NOTE (2026-10-24, comment-only; audits internal working notes and batch4): this file (with j1, j3) is UNUSED by the final chain;
--   the withdrawn claim about the information-free equation (0,3,3;2) must not be cited.  Internal audit SOUND WITH GAPS (not VERIFIED; no outside check).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51j2

namespace Erdos634.Draft.LaczFormal4
namespace T51j
open T51d T51dP T51c

theorem case3_known {n a b c x y z v : ℕ} {V : ℕ × ℕ × ℕ → Prop} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b + c = n) (hg : Nat.gcd a (Nat.gcd b c) = 1) (hn3 : n = 3 * a) (hconj : ConjTile n a b c 3 0 V)
    (hxz : x < z) (hmin : x = 0 ∨ y = 0) (hv : v = 1 ∨ v = 2) (heq : x * a + y * b + z * c = v * n)
    (hV : V (x, y, z)) (hnd : ¬ (x = 0 ∧ y = 3 ∧ z = 3 ∧ v = 2)) : known3 n a b c = true := by
  obtain ⟨hP, hVC⟩ := conj_cdat3 ha hn3 hconj
  have hCK := hVC _ hV
  have hden := den_case3 ha hb hc hn3 hsum hg hxz hmin hv heq hnd hP hCK
  have hmain : ∀ N f : ℕ, (N = 18 ∨ N = 24 ∨ N = 30) → f * n = N → known3 n a b c = true := by
    intro N f hN hfN
    have hf : 0 < f := by
      rcases Nat.eq_zero_or_pos f with h | h
      · subst h; omega
      · exact h
    have hS := surv_of_CK (f := f) hxz hmin hv heq hCK
    rw [hfN] at hS
    have hsb := T51c.surv_imp (Nat.mul_pos hf ha) (Nat.mul_pos hf hb) (Nat.mul_pos hf hc) hS
    have hck : check3B N = true := by rcases hN with rfl | rfl | rfl; exacts [check3_18, check3_24, check3_30]
    have h3 : 3 * (f * a) = N := by rw [← hfN, hn3]; ring
    have hcN : N - f * a - f * b = f * c := by
      have : f * a + f * b + f * c = N := by rw [← hfN, ← hsum]; ring
      omega
    have hfc : 0 < f * c := Nat.mul_pos hf hc
    rw [← hcN] at hsb
    have hK := check3B_sound (n := N) (a := f * a) (b := f * b) hck (by omega) (by omega) h3
      (Nat.mul_pos hf ha) (Nat.mul_pos hf hb) (by omega) hsb
    rw [hcN] at hK
    rw [← hfN] at hK
    exact known3_unscale hf hK
  rcases hden with ⟨f, hf⟩ | ⟨f, hf⟩ | ⟨f, hf⟩
  · exact hmain 18 f (by simp) (by rw [mul_comm]; exact hf.symm)
  · exact hmain 24 f (by simp) (by rw [mul_comm]; exact hf.symm)
  · exact hmain 30 f (by simp) (by rw [mul_comm]; exact hf.symm)

theorem case3_printed {n a b c : ℕ} {V : ℕ × ℕ × ℕ → Prop} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsum : a + b + c = n) (hg : Nat.gcd a (Nat.gcd b c) = 1) (hn3 : n = 3 * a) (hconj : ConjTile n a b c 3 0 V)
    (u0 u1 u2 : ℕ) (hu : u0 + u1 + u2 = 3) (h0 : 0 < u0) (h1 : 0 < u1) (h2 : 0 < u2)
    (hvec : ∃ x y z v : ℕ, x < z ∧ (x = 0 ∨ y = 0) ∧ (v = 1 ∨ v = 2) ∧ x * a + y * b + z * c = v * n ∧
      V (x, y, z) ∧ ¬ (x = 0 ∧ y = 3 ∧ z = 3 ∧ v = 2)) :
    NPrintP (n : ℤ) a b c (tg a b u0 u1 u2 0 0 0) := by
  obtain ⟨x, y, z, v, hxz, hmin, hv, heq, hV, hnd⟩ := hvec
  have hk := case3_known ha hb hc hsum hg hn3 hconj hxz hmin hv heq hV hnd
  have e0 : u0 = 1 := by omega
  have e1 : u1 = 1 := by omega
  have e2 : u2 = 1 := by omega
  subst e0 e1 e2
  have : tg a b 1 1 1 0 0 0 = ![(a : ℤ), a, a] := by
    ext i; fin_cases i <;> simp [tg]
  rw [this]
  exact nprintP_of_known3 hn3 hk

/-- Non-vacuity: equilateral tile, `n = 3`, `V = {(0,0,3)}`. -/
theorem case3_witness : NPrintP ((3 : ℕ) : ℤ) 1 1 1 (tg 1 1 1 1 1 0 0 0) := by
  refine case3_printed (V := fun v => v = (0, 0, 3)) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num) rfl
    ?_ 1 1 1 rfl (by norm_num) (by norm_num) (by norm_num) ⟨0, 0, 3, 1, by norm_num, Or.inl rfl, Or.inl rfl, by norm_num, rfl, by norm_num⟩
  intro k hk
  have h2 : ¬ 2 ∣ k := fun hd => by
    have := Nat.eq_one_of_dvd_coprimes (Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 2 * 3) hk) hd (dvd_refl 2)
    omega
  have h3 : ¬ 3 ∣ k := fun hd => by
    have := Nat.eq_one_of_dvd_coprimes (Nat.Coprime.coprime_dvd_right (by norm_num : 3 ∣ 2 * 3) hk) hd (dvd_refl 3)
    omega
  have h6 : k % 6 = 1 ∨ k % 6 = 5 := by omega
  rcases h6 with h6 | h6
  · refine ⟨true, ?_⟩
    simp only [cj, if_true]
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
    intro v hv; subst hv; left; simp only [if_true]; omega
  · refine ⟨false, ?_⟩
    simp only [cj, Bool.false_eq_true, if_false]
    refine ⟨by omega, by omega, by omega, by omega, by omega, ?_⟩
    intro v hv; subst hv; left; simp only [if_false]; omega

end T51j
end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.T51j.case3_printed
#print axioms Erdos634.Draft.LaczFormal4.T51j.case3_witness
