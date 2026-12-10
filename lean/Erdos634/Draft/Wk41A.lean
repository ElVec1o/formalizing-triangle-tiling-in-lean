import Mathlib
import Erdos634.Draft.Wk29L12Inj

/-!
# Wk41A: classification of `SimpleLoop 3`: injective, or all three vertices equal (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 12), Beeson-Zhang.

Residual n = 3 of Lemma 12 (decision D4 of internal notes).  The corpus `SimpleLoop 3` has `nonadj` vacuous, so injectivity is not an axiom.  EXACT obstruction: it fails in exactly one case, the constant loop
(all three vertices equal): two equal vertices and a third different, and three distinct collinear points, violate `adj`.
* `loop3_step`, `loop3_inj_or_const`: a `SimpleLoop 3` is injective or constant.
* `loop_inj_or_const`: the same for every `SimpleLoop (m+3)` (for `m >= 1` it is injective).
* `constLoop3`: a constant `SimpleLoop 3` (WITNESS that the obstruction is real: the axioms do not force distinct vertices).
* `shoe_const`, `inj_of_shoe_pos`: `0 < shoe` excludes the constant loop, so P is injective (derived).
-/

namespace Erdos634.Draft.Wk41A

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25Shoe (shoe cc)

theorem loop3_step (P : SimpleLoop 3) (i : Fin 3) (h : P.v i = P.v (i + 1)) : P.v i = P.v (i + 1 + 1) := by
  have hi3 : i + 1 + 2 = i := by fin_cases i <;> decide
  have ha := P.adj (i + 1)
  rw [hi3, ← h, segment_symm ℝ (P.v (i + 1 + 1)) (P.v i), Set.inter_self] at ha
  have : P.v i ∈ ({P.v (i + 1 + 1)} : Set Plane) := by rw [← ha]; exact left_mem_segment ℝ _ _
  exact this

theorem loop3_inj_or_const (P : SimpleLoop 3) : Function.Injective P.v ∨ (∀ i, P.v i = P.v 0) := by
  by_cases hall : ∀ i, P.v i ≠ P.v (i + 1)
  · left
    intro i j hij
    by_contra hne
    have key : ∀ i j : Fin 3, i ≠ j → j = i + 1 ∨ i = j + 1 := by decide
    rcases key i j hne with h | h
    · exact hall i (by rw [← h]; exact hij)
    · exact hall j (by rw [← h]; exact hij.symm)
  · right
    push_neg at hall
    obtain ⟨i, hi⟩ := hall
    have h2 := loop3_step P i hi
    have cover : ∀ i k : Fin 3, k = i ∨ k = i + 1 ∨ k = i + 1 + 1 := by decide
    have hk : ∀ k, P.v k = P.v i := by
      intro k
      rcases cover i k with rfl | rfl | rfl
      · rfl
      · exact hi.symm
      · exact h2.symm
    intro k
    rw [hk k, hk 0]

theorem loop_inj_or_const {m : ℕ} (P : SimpleLoop (m + 3)) : Function.Injective P.v ∨ (∀ i, P.v i = P.v 0) := by
  cases m with
  | zero => exact loop3_inj_or_const P
  | succ k => exact Or.inl (Erdos634.Draft.Wk29L12Inj.simpleLoop_injective (k := k) P)

/-- WITNESS: a constant `SimpleLoop 3`.  The corpus axioms do not force three distinct vertices. -/
def constLoop3 (p : Plane) : SimpleLoop 3 where
  v := fun _ => p
  three_le := le_refl _
  nonadj := by
    intro i j h1 h2 h3
    exfalso
    have : ∀ i j : Fin 3, j ≠ i → j ≠ i + 1 → j + 1 ≠ i → False := by decide
    exact this i j h1 h2 h3
  adj := by
    intro i
    simp

theorem constLoop3_not_injective (p : Plane) : ¬ Function.Injective (constLoop3 p).v := by
  intro h
  have : (0 : Fin 3) = 1 := h (by rfl)
  exact absurd this (by decide)

/-- NEGATIVE CONTROL: two equal vertices and a third different is not a `SimpleLoop 3`. -/
theorem not_two_equal (P : SimpleLoop 3) (h : P.v 0 = P.v 1) : P.v 2 = P.v 0 := by
  have := loop3_step P 0 h
  exact this.symm

theorem cc_self (a : Plane) : cc a a = 0 := by unfold cc; ring

theorem shoe_const {n : ℕ} [NeZero n] (f : Fin n → Plane) (h : ∀ i, f i = f 0) : shoe f = 0 := by
  unfold shoe
  apply Finset.sum_eq_zero
  intro i _
  rw [h i, h (i + 1)]
  exact cc_self _

theorem inj_of_shoe_pos {m : ℕ} (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v) : Function.Injective P.v := by
  rcases loop_inj_or_const P with h | h
  · exact h
  · exfalso
    rw [shoe_const P.v h] at hs
    exact lt_irrefl _ hs

end Erdos634.Draft.Wk41A

#print axioms Erdos634.Draft.Wk41A.loop3_inj_or_const
#print axioms Erdos634.Draft.Wk41A.loop_inj_or_const
#print axioms Erdos634.Draft.Wk41A.constLoop3
#print axioms Erdos634.Draft.Wk41A.not_two_equal
#print axioms Erdos634.Draft.Wk41A.inj_of_shoe_pos
