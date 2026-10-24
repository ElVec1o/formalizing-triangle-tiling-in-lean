-- Draft/LaczFormalDM140T51j2.lean -- Laczkovich (Discrete Math. 140 (1995)) Thm 5.1, corner count (p,q) = (3,0), a/n = 1/3: the finite check and `case3_printed`.
--   `check3B n` (n = 18, 24, 30): every (a,b,c) = (n/3, b, n - n/3 - b) with a surviving vertex equation (x < z, min(x,y) = 0, (5),(6) at k = 5,7,11,13) is, as an unordered triple,
--   one of (pi/3,pi/6,pi/2), (pi/3,pi/3,pi/3), (pi/3,pi/12,7pi/12), (pi/3,pi/30,19pi/30), (pi/3,7pi/30,13pi/30)  (in units pi/120: 40 20 60, 40 40 40, 40 10 70, 40 4 76, 40 28 52).
--   `case3_printed`: the printed Thm 5.1 (iii)/(ii)/(i) conclusion `NPrintP` for the target `(a,a,a)` (the target is equilateral).  HYPOTHESIS `hvec` (see header of j1):
--   a vertex equation x < z, min(x,y) = 0 different from (0,3,3 ; 2).  Not proved to exist in every dissection.
--   HYGIENE NOTE (2026-10-24, comment-only; audits internal working notes and batch4): this file (with j1, j3) is UNUSED by the final chain;
--   the withdrawn claim about the information-free equation (0,3,3;2) must not be cited.  Internal audit SOUND WITH GAPS (not VERIFIED; no outside check).
--   STATUS (comment-only, 2026-10-24): SUPERSEDED, not imported by the final theorems; `hvec` excluding (0,3,3;2) rests on the WITHDRAWN claim (Q27); see `T51m.thm51_case_iii_exact`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 5.1), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDM140T51j1

namespace Erdos634.Draft.LaczFormal4
namespace T51j
open T51d T51dP T51c

def known3 (n a b c : ℕ) : Bool :=
  tri n a b c 40 20 60 || tri n a b c 40 40 40 || tri n a b c 40 10 70 || tri n a b c 40 4 76 || tri n a b c 40 28 52

def check3B (n : ℕ) : Bool :=
  (List.range (n + 1)).all fun a => (List.range (n + 1)).all fun b =>
    !(3 * a == n && decide (0 < a) && decide (0 < b) && decide (a + b < n)) ||
    !survB n a b (n - a - b) || known3 n a b (n - a - b)

theorem check3_18 : check3B 18 = true := by decide +kernel
theorem check3_24 : check3B 24 = true := by decide +kernel
theorem check3_30 : check3B 30 = true := by decide +kernel

theorem check3B_sound {n a b : ℕ} (h : check3B n = true) (ha : a < n + 1) (hb : b < n + 1) (h3 : 3 * a = n)
    (ha0 : 0 < a) (hb0 : 0 < b) (hab : a + b < n) (hs : survB n a b (n - a - b) = true) :
    known3 n a b (n - a - b) = true := by
  simp only [check3B, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  have := h a ha b hb
  rcases this with (h1 | h1) | h1
  · exfalso
    have hcond : (3 * a == n && decide (0 < a) && decide (0 < b) && decide (a + b < n)) = true := by
      simp [h3, ha0, hb0, hab]
    rw [hcond] at h1; exact absurd h1 (by decide)
  · simp [hs] at h1
  · exact h1

theorem eq_cancel {f x y n : ℕ} (hf : 0 < f) : 120 * (f * x) = y * (f * n) → 120 * x = y * n := by
  intro h
  apply Nat.eq_of_mul_eq_mul_left hf
  calc f * (120 * x) = 120 * (f * x) := by ring
    _ = y * (f * n) := h
    _ = f * (y * n) := by ring

theorem tri_unscale {f n a b c p q r : ℕ} (hf : 0 < f) (h : tri (f * n) (f * a) (f * b) (f * c) p q r = true) :
    tri n a b c p q r = true := by
  simp only [tri, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h ⊢
  rcases h with ((((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨⟨eq_cancel hf h1, eq_cancel hf h2⟩, eq_cancel hf h3⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨eq_cancel hf h1, eq_cancel hf h2⟩, eq_cancel hf h3⟩))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨eq_cancel hf h1, eq_cancel hf h2⟩, eq_cancel hf h3⟩)))
  · exact Or.inl (Or.inl (Or.inr ⟨⟨eq_cancel hf h1, eq_cancel hf h2⟩, eq_cancel hf h3⟩))
  · exact Or.inl (Or.inr ⟨⟨eq_cancel hf h1, eq_cancel hf h2⟩, eq_cancel hf h3⟩)
  · exact Or.inr ⟨⟨eq_cancel hf h1, eq_cancel hf h2⟩, eq_cancel hf h3⟩

theorem known3_unscale {f n a b c : ℕ} (hf : 0 < f) (h : known3 (f * n) (f * a) (f * b) (f * c) = true) :
    known3 n a b c = true := by
  simp only [known3, Bool.or_eq_true] at h ⊢
  rcases h with ((((h | h) | h) | h) | h)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (tri_unscale hf h))))
  · exact Or.inl (Or.inl (Or.inl (Or.inr (tri_unscale hf h))))
  · exact Or.inl (Or.inl (Or.inr (tri_unscale hf h)))
  · exact Or.inl (Or.inr (tri_unscale hf h))
  · exact Or.inr (tri_unscale hf h)

theorem nprintP_of_known3 {n a b c : ℕ} (hn3 : n = 3 * a) (h : known3 n a b c = true) :
    NPrintP (n : ℤ) a b c ![(a : ℤ), a, a] := by
  simp only [known3, tri, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  unfold NPrintP NPrint
  rcases h with ((((h | h) | h) | h) | h)
  · rcases h with (((((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
    · left; right; left; refine ⟨?_, ?_⟩
      · omega
      · simp only [T3z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; left; right; left; refine ⟨?_, ?_⟩
      · omega
      · simp only [T3z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; left; right; left; refine ⟨?_, ?_⟩
      · omega
      · simp only [T3z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; right; left; right; left; refine ⟨?_, ?_⟩
      · omega
      · simp only [T3z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; right; right; left; right; left; refine ⟨?_, ?_⟩
      · omega
      · simp only [T3z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; right; right; right; right; left; refine ⟨?_, ?_⟩
      · omega
      · simp only [T3z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
  · rcases h with (((((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
    · left; left; simp only [T3z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; left; left; simp only [T3z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; left; left; simp only [T3z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; right; left; left; simp only [T3z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; right; right; left; left; simp only [T3z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; right; right; right; left; simp only [T3z, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
  · rcases h with (((((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
    · left; right; right; left; refine ⟨?_, ?_⟩
      · right; left; omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; left; right; right; left; refine ⟨?_, ?_⟩
      · right; left; omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; left; right; right; left; refine ⟨?_, ?_⟩
      · right; left; omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; right; left; right; right; left; refine ⟨?_, ?_⟩
      · right; left; omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; right; right; left; right; right; left; refine ⟨?_, ?_⟩
      · right; left; omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; right; right; right; right; right; left; refine ⟨?_, ?_⟩
      · right; left; omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
  · rcases h with (((((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
    · left; right; right; left; refine ⟨?_, ?_⟩
      · right; right; left; omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; left; right; right; left; refine ⟨?_, ?_⟩
      · right; right; left; omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; left; right; right; left; refine ⟨?_, ?_⟩
      · right; right; left; omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; right; left; right; right; left; refine ⟨?_, ?_⟩
      · right; right; left; omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; right; right; left; right; right; left; refine ⟨?_, ?_⟩
      · right; right; left; omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; right; right; right; right; right; left; refine ⟨?_, ?_⟩
      · right; right; left; omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
  · rcases h with (((((⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩)
    · left; right; right; left; refine ⟨?_, ?_⟩
      · right; right; right; omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; left; right; right; left; refine ⟨?_, ?_⟩
      · right; right; right; omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; left; right; right; left; refine ⟨?_, ?_⟩
      · right; right; right; omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; right; left; right; right; left; refine ⟨?_, ?_⟩
      · right; right; right; omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; right; right; left; right; right; left; refine ⟨?_, ?_⟩
      · right; right; right; omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega
    · right; right; right; right; right; right; right; left; refine ⟨?_, ?_⟩
      · right; right; right; omega
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, true_and, and_true]; omega

end T51j
end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.T51j.nprintP_of_known3
