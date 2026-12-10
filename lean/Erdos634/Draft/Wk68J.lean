import Mathlib
import Erdos634.Draft.Wk68G
import Erdos634.Draft.Wk68I

/-!
# Wk68J: DCG 19 Lemma 8 with RATIONAL trapezoids (item 15b, atoms R7, R8)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich, DCG 19 (1998) 411-425, Lemma 8 (induction on `N = mu`, deletion of a small trapezoid at an undesirable vertex); DCG 48 (2012) p. 334-335 (rationality);
the induction is the labelled induction of `Wk53A.lemma8_of_step`, run with `TrapDecR`.

* `ratSides_shift`, `TrapDecR_swap`: invariance of `RatSides` under listing from another vertex; swapping `gamma, delta`.
* `delStepR`: the print's step on a polygon with `RatSides u0` and `cos delta = rc` rational (through `Wk68G.delStep_coreR`).
* **`lemma8R`**: `0 < g, 0 < d, g + d = pi, g != pi/2`, `cos d` rational, `u0 > 0`; every labelled counterclockwise polygon `A : PolyG g d` with `RatSides u0 A.P.v` is a finite union of RATIONAL symmetric trapezoids with disjoint interiors.
-/

namespace Erdos634.Draft.Wk68

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk53

theorem ratSides_shift {u0 : ℝ} {n : ℕ} [NeZero n] {v : Fin n → Plane} (s : Fin n) (h : RatSides u0 v) :
    RatSides u0 (fun i => v (i + s)) := by
  intro j
  obtain ⟨q, hq⟩ := h (j + s)
  refine ⟨q, ?_⟩
  show ‖v (j + 1 + s) - v (j + s)‖ = _
  rw [add_right_comm]; exact hq

theorem IsRatTrap.swap {u0 g d : ℝ} {S : Set Plane} (h : IsRatTrap u0 g d S) : IsRatTrap u0 d g S := by
  obtain ⟨θ, O, u, v, qb, ql, hθ, hu, hv, huv, hh, hb, ht, hS⟩ := h
  exact ⟨θ, O, u, v, qb, ql, hθ.symm, hu, hv, huv, hh, hb, ht, hS⟩

theorem TrapDecR_swap {u0 g d : ℝ} {S : Set Plane} {n : ℕ} (h : TrapDecR u0 g d S n) : TrapDecR u0 d g S n := by
  obtain ⟨F, c, t, u, dj⟩ := h
  exact ⟨F, c, fun T hT => (t T hT).swap, u, dj⟩

theorem delStepR {γ δ u0 : ℝ} (hu0 : 0 < u0) {rc : ℚ} (hcos : Real.cos δ = rc) (hγ : 0 < γ) (hδ : 0 < δ) (hs : γ + δ = Real.pi)
    (A : PolyG γ δ) (hA : RatSides u0 A.P.v) (hd : ∃ j, ¬ Des (A.p j) (A.r j) ∧ A.r j < A.p j) :
    ∃ A' : PolyG γ δ, A'.mu < A.mu ∧ RatSides u0 A'.P.v ∧
      ((∃ k, TrapDecR u0 γ δ (loopRegion A'.P) k) → ∃ k, TrapDecR u0 γ δ (loopRegion A.P) k) := by
  obtain ⟨j, hdj, hltj⟩ := hd
  have hd0 : ¬ Des ((rotG A j).p 0) ((rotG A j).r 0) := by
    rw [rotG_p0, rotG_r0]; exact hdj
  have hlt0 : (rotG A j).r 0 < (rotG A j).p 0 := by
    rw [rotG_p0, rotG_r0]; exact hltj
  have hrot : RatSides u0 (rotG A j).P.v := ratSides_shift j hA
  obtain ⟨A', hmu, hrA', htr⟩ := delStep_coreR hu0 hcos hγ hδ hs (rotG A j).P (rotG A j).ccw hrot (rotG A j).p (rotG A j).r
    (rotG A j).ang (rotG A j).pne (rotG A j).bal hd0 hlt0
  refine ⟨A', ?_, hrA', fun h => ?_⟩
  · have e : (rotG A j).mu = A.mu := rotG_mu A j
    unfold PolyG.mu at e hmu ⊢
    rw [← e]; exact hmu
  · obtain ⟨k, hk⟩ := htr h
    exact ⟨k, by rw [← rotG_region A j]; exact hk⟩

/-- **DCG 19 Lemma 8, rational form (labelled, counterclockwise).** -/
theorem lemma8R {γ δ u0 : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hs : γ + δ = Real.pi) (hne : γ ≠ Real.pi / 2) (hu0 : 0 < u0)
    {rc : ℚ} (hcosδ : Real.cos δ = rc) (A : PolyG γ δ) (hr : RatSides u0 A.P.v) :
    ∃ k, TrapDecR u0 γ δ (loopRegion A.P) k := by
  have hcosγ : Real.cos γ = ((-rc : ℚ) : ℝ) := by
    have : γ = Real.pi - δ := by linarith
    rw [this, Real.cos_pi_sub, hcosδ]; push_cast; ring
  have key : ∀ n : ℕ, ∀ A : PolyG γ δ, RatSides u0 A.P.v → A.mu = n → ∃ k, TrapDecR u0 γ δ (loopRegion A.P) k := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A hr hA
      by_cases h0 : A.mu = 0
      · exact lemma7R hγ hδ hs hne hu0 hcosγ (A.toPolyA hγ hδ hs hne h0) hr
      · have hD : ¬ ∀ j, Des (A.p j) (A.r j) := fun h => h0 ((mu_eq_zero A).mpr h)
        push Not at hD
        obtain ⟨j, hj⟩ := hD
        rcases lt_or_gt_of_ne (A.pne j) with hlt | hgt
        · -- r > p : swap the roles of gamma and delta
          have hsw := delStepR hu0 hcosγ hδ hγ (by linarith) (swapG A) hr ⟨j, fun h => hj (by
            have : Des (A.r j) (A.p j) := h
            unfold Des at this ⊢; omega), hlt⟩
          obtain ⟨A'', hmu, hrA'', htr⟩ := hsw
          obtain ⟨k, hk⟩ := ih (swapG A'').mu (by rw [swapG_mu]; rw [swapG_mu] at hmu; omega) (swapG A'') hrA'' rfl
          have := htr ⟨k, TrapDecR_swap hk⟩
          obtain ⟨k', hk'⟩ := this
          exact ⟨k', TrapDecR_swap hk'⟩
        · obtain ⟨A', hmu, hrA', htr⟩ := delStepR hu0 hcosδ hγ hδ hs A hr ⟨j, hj, hgt⟩
          obtain ⟨k, hk⟩ := ih A'.mu (by omega) A' hrA' rfl
          exact htr ⟨k, hk⟩
  exact key A.mu A hr rfl

end Erdos634.Draft.Wk68
