import Mathlib
import Erdos634.Draft.BeesonOther633A
import Erdos634.Draft.BeesonOther633B

/-!
# Beeson-Laczkovich-Zhang, "Solution of Erdos Problem 633" (arXiv 2604.03609 v3): Props 15, 16, 17

NOTE, UNAUDITED.  Credit: Beeson, Laczkovich, Zhang (statements and printed proofs); Laczkovich (1995, Thm 4.1, quoted only as a HYPOTHESIS
through `BeesonOther633B.Thm11Shapes`); Beeson-Zhang Thm 1.2 (Thm 8, a HYPOTHESIS: commensurable sides of the tile); Beeson-Rosu, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

Scope.  For each of Props 15, 16, 17 the angle bookkeeping is proved in full: if the angles of T are the printed triple, T is tiled by a
non-reptile tile with `(alpha, beta)` incommensurable (`Inc`), and the angle shape list of Thm 11 holds, then the printed identification of T with
the tile holds (all 36 = (2+4) shapes x 6 orderings checked case by case, generated; only the printed survivor remains).  The rationality conclusions
(`sin(A/2) in Q`, `sqrt 3 tan(A/2) in Q`, `sin(A/4) in Q`) are derived from Props 9 and 10 (already in BeesonOther633A/B) given Thm 8 as a hypothesis.
NOT formalized: Thm 11, Thm 8 (their hypotheses), and the reptile exclusion (Thm 5).
Witnesses: the hypotheses are satisfiable for the real tiles (2,3,4) (3a+2b=pi, cos a = 7/8: tilings of 28, 63, 77 type) and (3,5,7) (a+b=pi/3,
cos a = 13/14: the 143-tiling), with incommensurability from Niven's theorem.
Printed slip (PRINTED_ISSUES): in the proof of Prop 15, Case 1, the list `alpha/beta in {1, 2, 1/2, 1/3, 1/4}` omits `alpha/beta = 4`
(from `A = 2 beta, 2A = alpha`); harmless, the case is also rationally excluded.
-/

open Real
open Erdos634.Draft.BeesonOther633B

namespace Erdos634.Draft.BeesonOther633C

/-- `alpha, beta` incommensurable: linearly independent over `Q`. -/
def Inc (α β : ℝ) : Prop := ∀ p q : ℚ, (p : ℝ) * α + (q : ℝ) * β = 0 → p = 0 ∧ q = 0

lemma perm2 {a b x y : ℝ} (h : [a, b].Perm [x, y]) : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have ha : a ∈ [x, y] := h.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with ha | ha
  · left
    rw [ha] at h
    exact ⟨ha, List.singleton_inj.mp (List.singleton_perm.mp ((List.perm_cons _).mp h))⟩
  · right
    rw [ha] at h
    have h2 := h.trans (List.Perm.swap y x [])
    exact ⟨ha, List.singleton_inj.mp (List.singleton_perm.mp ((List.perm_cons _).mp h2))⟩

lemma perm3 {a b c x y z : ℝ} (h : [a, b, c].Perm [x, y, z]) :
    (a = x ∧ b = y ∧ c = z) ∨ (a = x ∧ b = z ∧ c = y) ∨ (a = y ∧ b = x ∧ c = z) ∨
    (a = y ∧ b = z ∧ c = x) ∨ (a = z ∧ b = x ∧ c = y) ∨ (a = z ∧ b = y ∧ c = x) := by
  have ha : a ∈ [x, y, z] := h.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with ha | ha | ha
  · rw [ha] at h
    rcases perm2 ((List.perm_cons _).mp h) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨ha, h1, h2⟩
    · exact Or.inr (Or.inl ⟨ha, h1, h2⟩)
  · rw [ha] at h
    have h2 := h.trans (List.Perm.swap y x [z])
    rcases perm2 ((List.perm_cons _).mp h2) with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact Or.inr (Or.inr (Or.inl ⟨ha, h1, h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, h1, h3⟩)))
  · rw [ha] at h
    have h2 := h.trans ((List.Perm.cons x (List.Perm.swap z y [])).trans (List.Perm.swap z x [y]))
    rcases perm2 ((List.perm_cons _).mp h2) with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, h1, h3⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, h1, h3⟩))))

/-- `alpha` an irrational multiple of `pi`, `3 alpha + 2 beta = pi` implies incommensurable. -/
lemma inc_of_irr1 {α β : ℝ} (hrel : 3 * α + 2 * β = π) (hirr : ¬ ∃ q : ℚ, α = q * π) : Inc α β := by
  intro p q h
  have hb : β = (π - 3 * α) / 2 := by linarith
  have key : (2 * (p : ℝ) - 3 * q) * α + q * π = 0 := by rw [hb] at h; linarith
  by_cases hk : (2 * p - 3 * q : ℚ) = 0
  · have hk' : (2 * (p : ℝ) - 3 * q) = 0 := by exact_mod_cast hk
    rw [hk'] at key
    have hq0 : (q : ℝ) = 0 := by
      have : (q : ℝ) * π = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd h' pi_ne_zero
    have hq : q = 0 := by exact_mod_cast hq0
    subst hq
    refine ⟨by linarith, rfl⟩
  · exfalso; apply hirr
    have hk' : (2 * (p : ℝ) - 3 * q) ≠ 0 := by exact_mod_cast hk
    have e : α = -((q : ℝ) * π) / (2 * p - 3 * q) := (eq_div_iff hk').mpr (by linarith)
    refine ⟨-q / (2 * p - 3 * q), ?_⟩
    push_cast
    rw [e]; ring

/-- same for `3 alpha + 3 beta = pi`. -/
lemma inc_of_irr2 {α β : ℝ} (hrel : 3 * α + 3 * β = π) (hirr : ¬ ∃ q : ℚ, α = q * π) : Inc α β := by
  intro p q h
  have hb : β = π / 3 - α := by linarith
  have key : ((p : ℝ) - q) * α + q * (π / 3) = 0 := by rw [hb] at h; linarith
  by_cases hk : (p - q : ℚ) = 0
  · have hk' : ((p : ℝ) - q) = 0 := by exact_mod_cast hk
    rw [hk'] at key
    have hq0 : (q : ℝ) = 0 := by
      have : (q : ℝ) * π = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact h'
      · exact absurd h' pi_ne_zero
    have hq : q = 0 := by exact_mod_cast hq0
    subst hq
    refine ⟨by linarith, rfl⟩
  · exfalso; apply hirr
    have hk' : ((p : ℝ) - q) ≠ 0 := by exact_mod_cast hk
    have e : α = -((q : ℝ) * (π / 3)) / ((p : ℝ) - q) := (eq_div_iff hk').mpr (by linarith)
    refine ⟨-(q / 3) / (p - q), ?_⟩
    push_cast
    rw [e]; ring

/-- **Prop 15, angle bookkeeping.**  T has angles `(A, 2A, pi - 3A)` and is tiled by a non-reptile tile with incommensurable `(alpha, beta)`: then
(i) `T = (alpha, 2alpha, 2beta)` in Group 1, or (ii) `T = (alpha, 2alpha, 3beta)` in Group 2. -/
theorem prop15_angles {α β A : ℝ} (hinc : Inc α β) (h : Thm11Shapes α β [A, 2 * A, π - 3 * A]) :
    (3 * α + 2 * β = π ∧ A = α ∧ π - 3 * A = 2 * β) ∨ (3 * α + 3 * β = π ∧ A = α ∧ π - 3 * A = 3 * β) := by
  rcases h with ⟨hg, h⟩ | ⟨hg, h⟩
  · rcases h with h | h
    · rcases perm3 h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · left; exact ⟨hg, by linarith, by linarith⟩
      · exfalso; have h0 := hinc (-2) 2 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-3) 0 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-4) 2 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 1 (-4) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 2 (-4) (by push_cast; linarith); norm_num at h0
    · rcases perm3 h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h0 := hinc (-4) 1 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-3) 1 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 2 (-2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 1 (-1) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 0 (-2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-2) (-1) (by push_cast; linarith); norm_num at h0
  · rcases h with h | h | h | h
    · rcases perm3 h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · right; exact ⟨hg, by linarith, by linarith⟩
      · exfalso; have h0 := hinc (-2) 3 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-3) 0 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-4) 3 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 1 (-6) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 2 (-6) (by push_cast; linarith); norm_num at h0
    · rcases perm3 h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h0 := hinc (-2) 2 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 0 1 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 1 (-4) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 2 (-3) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-3) (-2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-4) 0 (by push_cast; linarith); norm_num at h0
    · rcases perm3 h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h0 := hinc (-1) 1 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-1) 2 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-1) (-2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-1) 0 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-1) (-4) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-1) (-3) (by push_cast; linarith); norm_num at h0
    · rcases perm3 h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h0 := hinc (-4) 2 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-3) 1 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 2 (-4) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 1 (-3) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 0 (-2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-2) 0 (by push_cast; linarith); norm_num at h0

/-- **Prop 16, angle bookkeeping.**  T has angles `(A, B, A/2 + B)`: then Group 1 and `T = (2alpha, beta, alpha + beta)`. -/
theorem prop16_angles {α β A B : ℝ} (hinc : Inc α β) (h : Thm11Shapes α β [A, B, A / 2 + B]) :
    3 * α + 2 * β = π ∧ A = 2 * α ∧ B = β := by
  rcases h with ⟨hg, h⟩ | ⟨hg, h⟩
  · rcases h with h | h
    · rcases perm3 h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h0 := hinc (-5/2) 2 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (3/2) (-2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-2) 2 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 0 (-2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 1 (-1) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-1) (-1) (by push_cast; linarith); norm_num at h0
    · rcases perm3 h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exact ⟨hg, by linarith, by linarith⟩
      · exfalso; have h0 := hinc (-2) 0 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-1) (1/2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 1 (-3/2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-5/2) (1/2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (3/2) (-3/2) (by push_cast; linarith); norm_num at h0
  · rcases h with h | h | h | h
    · rcases perm3 h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h0 := hinc (-5/2) 3 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (3/2) (-3) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-2) 3 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 0 (-3) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 1 (-3/2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-1) (-3/2) (by push_cast; linarith); norm_num at h0
    · rcases perm3 h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h0 := hinc (3/2) (-1) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-5/2) 1 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 1 0 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-1) (-2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-2) (3/2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 0 (-5/2) (by push_cast; linarith); norm_num at h0
    · rcases perm3 h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h0 := hinc (-1/2) 1 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-1/2) (-1) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-1/2) (3/2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-1/2) (-5/2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-1/2) 0 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-1/2) (-2) (by push_cast; linarith); norm_num at h0
    · rcases perm3 h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h0 := hinc 0 (-1) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-2) 1 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-1) 0 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 1 (-2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-5/2) (3/2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (3/2) (-5/2) (by push_cast; linarith); norm_num at h0

/-- **Prop 17, angle bookkeeping.**  T has angles `(A, B, 2A + B/2)`: then Group 2 and `T = (alpha, 2beta, 2alpha + beta)`. -/
theorem prop17_angles {α β A B : ℝ} (hinc : Inc α β) (h : Thm11Shapes α β [A, B, 2 * A + B / 2]) :
    3 * α + 3 * β = π ∧ A = α ∧ B = 2 * β := by
  rcases h with ⟨hg, h⟩ | ⟨hg, h⟩
  · rcases h with h | h
    · rcases perm3 h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h0 := hinc (-3) 2 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 0 (-1) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-9/2) 2 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-3) (-1) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (3/2) (-4) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 0 (-4) (by push_cast; linarith); norm_num at h0
    · rcases perm3 h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h0 := hinc (-3) (1/2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-9/2) (1/2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 0 (-1) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (3/2) (-5/2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-3) (-1) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 0 (-5/2) (by push_cast; linarith); norm_num at h0
  · rcases h with h | h | h | h
    · rcases perm3 h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h0 := hinc (-3) 3 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 0 (-3/2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-9/2) 3 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-3) (-3/2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (3/2) (-6) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 0 (-6) (by push_cast; linarith); norm_num at h0
    · rcases perm3 h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exact ⟨hg, by linarith, by linarith⟩
      · exfalso; have h0 := hinc (-3) (3/2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (3/2) (-3) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 0 (-9/2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-9/2) 0 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-3) (-3) (by push_cast; linarith); norm_num at h0
    · rcases perm3 h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h0 := hinc (-3/2) (3/2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-3/2) 0 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-3/2) 0 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-3/2) (-3) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-3/2) (-3) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-3/2) (-9/2) (by push_cast; linarith); norm_num at h0
    · rcases perm3 h with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · exfalso; have h0 := hinc (-3) 0 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-9/2) (3/2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 0 (-3) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (3/2) (-9/2) (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc (-3) 0 (by push_cast; linarith); norm_num at h0
      · exfalso; have h0 := hinc 0 (-3) (by push_cast; linarith); norm_num at h0

/-! ### rationality conclusions (via Props 9, 10; Thm 8 as hypothesis `hcomm`) -/

/-- Prop 15 (i): `sin (A/2)` rational. -/
theorem prop15_i_rational {α β A a b c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c) (hrel : 3 * α + 2 * β = π)
    (hsa : a * sin (π - α - β) = c * sin α) (hsb : b * sin (π - α - β) = c * sin β)
    (hcomm : (∃ q : ℚ, a / c = q) ∧ (∃ q : ℚ, b / c = q)) (hA : A = α) : ∃ q : ℚ, sin (A / 2) = q := by
  subst hA
  exact (prop9 hα hβ hc hrel hsa hsb).mp hcomm

/-- Prop 16: `sin (A/4) = sin (alpha/2)` rational. -/
theorem prop16_rational {α β A a b c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hc : 0 < c) (hrel : 3 * α + 2 * β = π)
    (hsa : a * sin (π - α - β) = c * sin α) (hsb : b * sin (π - α - β) = c * sin β)
    (hcomm : (∃ q : ℚ, a / c = q) ∧ (∃ q : ℚ, b / c = q)) (hA : A = 2 * α) :
    ∃ q : ℚ, sin (A / 4) = q := by
  have : A / 4 = α / 2 := by rw [hA]; ring
  rw [this]
  exact (prop9 hα hβ hc hrel hsa hsb).mp hcomm

/-- Prop 15 (ii) and Prop 17: `sqrt 3 tan (A/2)` rational, `A = alpha`, `alpha + beta = pi/3`. -/
theorem prop15_ii_17_rational {α β A : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 3 * α + 3 * β = π)
    (hcomm : BeesonOther633A.Comm α β) (hA : A = α) : ∃ r : ℚ, (r : ℝ) = √3 * tan (A / 2) := by
  subst hA
  have hs' : A + β = π / 3 ∨ A + β = 2 * π / 3 := Or.inl (by linarith)
  have h1 := (BeesonOther633A.prop10_comm_iff hs').mp hcomm
  exact (BeesonOther633A.prop10_cond_iff hα (by linarith [pi_pos])).mp h1

/-! ### witnesses: the hypotheses are satisfiable -/

lemma irr_of_cos {α : ℝ} (q : ℚ) (hc : cos α = q) (hq : (q : ℝ) ∉ ({-1, -1 / 2, 0, 1 / 2, 1} : Set ℝ)) :
    ¬ ∃ r : ℚ, α = r * π := fun ⟨r, hr⟩ => hq (hc ▸ niven ⟨r, hr⟩ ⟨q, hc⟩)

lemma arccos_lt_third {x : ℝ} (h1 : 1 / 2 < x) (h2 : x ≤ 1) : arccos x < π / 3 := by
  have : arccos (1 / 2 : ℝ) = π / 3 := by
    rw [← Real.cos_pi_div_three, Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [← this]
  exact Real.arccos_lt_arccos (by norm_num) h1 (by linarith)

lemma shape_g1a {α β : ℝ} (h : 3 * α + 2 * β = π) : Thm11Shapes α β [α, 2 * α, π - 3 * α] := by
  have e : π - 3 * α = 2 * β := by linarith
  exact Or.inl ⟨h, Or.inl (by rw [e])⟩

lemma shape_g1b {α β : ℝ} (h : 3 * α + 2 * β = π) : Thm11Shapes α β [2 * α, β, 2 * α / 2 + β] := by
  have e : 2 * α / 2 + β = α + β := by ring
  exact Or.inl ⟨h, Or.inr (by rw [e])⟩

lemma shape_g2a {α β : ℝ} (h : 3 * α + 3 * β = π) : Thm11Shapes α β [α, 2 * α, π - 3 * α] := by
  have e : π - 3 * α = 3 * β := by linarith
  exact Or.inr ⟨h, Or.inl (by rw [e])⟩

lemma shape_g2b {α β : ℝ} (h : 3 * α + 3 * β = π) : Thm11Shapes α β [α, 2 * β, 2 * α + 2 * β / 2] := by
  have e : 2 * α + 2 * β / 2 = 2 * α + β := by ring
  exact Or.inr ⟨h, Or.inr (Or.inl (by rw [e]))⟩

/-- Witness, Group 1: the tile `(2,3,4)` (`cos a = 7/8`, `3a + 2b = pi`; tilings of 28, 63, 77 type).  Hypotheses of Props 15 (i) and 16 hold. -/
theorem witness_group1 : ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ 3 * α + 2 * β = π ∧ Inc α β ∧
    Thm11Shapes α β [α, 2 * α, π - 3 * α] ∧ Thm11Shapes α β [2 * α, β, 2 * α / 2 + β] := by
  have hlt : arccos (7 / 8 : ℝ) < π / 3 := arccos_lt_third (by norm_num) (by norm_num)
  have hpos : 0 < arccos (7 / 8 : ℝ) := Real.arccos_pos.mpr (by norm_num)
  have hc : cos (arccos (7 / 8 : ℝ)) = ((7 / 8 : ℚ) : ℝ) := by
    rw [Real.cos_arccos (by norm_num) (by norm_num)]; norm_num
  have hirr := irr_of_cos (7 / 8 : ℚ) hc (by norm_num [Set.mem_insert_iff])
  have hrel : 3 * arccos (7 / 8 : ℝ) + 2 * ((π - 3 * arccos (7 / 8 : ℝ)) / 2) = π := by ring
  exact ⟨arccos (7 / 8), (π - 3 * arccos (7 / 8)) / 2, hpos, by linarith, hrel, inc_of_irr1 hrel hirr,
    shape_g1a hrel, shape_g1b hrel⟩

/-- Witness, Group 2: the tile `(3,5,7)` (`cos a = 13/14`, `a + b = pi/3`; the 143-tiling).  Hypotheses of Props 15 (ii) and 17 hold. -/
theorem witness_group2 : ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ 3 * α + 3 * β = π ∧ Inc α β ∧
    Thm11Shapes α β [α, 2 * α, π - 3 * α] ∧ Thm11Shapes α β [α, 2 * β, 2 * α + 2 * β / 2] := by
  have hlt : arccos (13 / 14 : ℝ) < π / 3 := arccos_lt_third (by norm_num) (by norm_num)
  have hpos : 0 < arccos (13 / 14 : ℝ) := Real.arccos_pos.mpr (by norm_num)
  have hc : cos (arccos (13 / 14 : ℝ)) = ((13 / 14 : ℚ) : ℝ) := by
    rw [Real.cos_arccos (by norm_num) (by norm_num)]; norm_num
  have hirr := irr_of_cos (13 / 14 : ℚ) hc (by norm_num [Set.mem_insert_iff])
  have hrel : 3 * arccos (13 / 14 : ℝ) + 3 * (π / 3 - arccos (13 / 14 : ℝ)) = π := by ring
  exact ⟨arccos (13 / 14), π / 3 - arccos (13 / 14), hpos, by linarith, hrel, inc_of_irr2 hrel hirr,
    shape_g2a hrel, shape_g2b hrel⟩

/-- Control: the conclusions of Props 15/16/17 on the witnesses (they are the printed identifications). -/
theorem control_prop15_group1 : ∃ α β : ℝ, 3 * α + 2 * β = π ∧ α = α ∧ π - 3 * α = 2 * β := by
  obtain ⟨α, β, -, -, hr, hinc, h1, -⟩ := witness_group1
  have := prop15_angles hinc h1
  rcases this with ⟨h, h', h''⟩ | ⟨h, h', h''⟩
  · exact ⟨α, β, h, rfl, h''⟩
  · exfalso; have := hinc 0 1 (by push_cast; linarith); norm_num at this

theorem control_prop16 : ∃ α β : ℝ, 3 * α + 2 * β = π ∧ 2 * α = 2 * α ∧ β = β := by
  obtain ⟨α, β, -, -, hr, hinc, -, h2⟩ := witness_group1
  have := prop16_angles hinc h2
  exact ⟨α, β, this.1, rfl, rfl⟩

theorem control_prop17 : ∃ α β : ℝ, 3 * α + 3 * β = π := by
  obtain ⟨α, β, -, -, hr, hinc, -, h2⟩ := witness_group2
  have := prop17_angles hinc h2
  exact ⟨α, β, this.1⟩

#print axioms prop15_angles
#print axioms prop16_angles
#print axioms prop17_angles
#print axioms prop15_i_rational
#print axioms prop16_rational
#print axioms prop15_ii_17_rational
#print axioms witness_group1
#print axioms witness_group2
#print axioms control_prop15_group1
#print axioms control_prop16
#print axioms control_prop17

end Erdos634.Draft.BeesonOther633C
