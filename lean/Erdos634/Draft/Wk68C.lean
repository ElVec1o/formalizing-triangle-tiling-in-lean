import Mathlib
import Erdos634.Draft.Wk68B2
import Erdos634.Draft.Wk49D

/-!
# Wk68C: the two directions of an alternating admissible polygon are its first two sides (item 15b, atom R3, part 1)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich, DCG 19 (1998) 411-425, Lemma 7 (base case); `Wk49A2.two_dirs` (the same proof, conclusion made explicit).

`two_dirs'`: `Wk49A2.two_dirs` with `e = V_1 - V_0`, `f = V_2 - V_1` EXPOSED (the original only asserts that some `e, f` exist, which loses the rational data).
`RatSides u0 v`: every side of the loop has length in `Q u0`.
-/

namespace Erdos634.Draft.Wk68

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49

/-- every side of the loop has length in `Q * u0` (the print's "rational polygon", Sect. 2) -/
def RatSides (u0 : ℝ) {n : ℕ} [NeZero n] (v : Fin n → Plane) : Prop :=
  ∀ j : Fin n, ∃ q : ℚ, ‖v (j + 1) - v j‖ = (q : ℝ) * u0

theorem two_dirs' {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hsum : γ + δ = Real.pi) (A : PolyA γ δ) (h0 : cycE A.cl = 0) :
    A.P.v 1 - A.P.v 0 ≠ 0 ∧ A.P.v (1 + 1) - A.P.v 1 ≠ 0 ∧ crs (A.P.v 1 - A.P.v 0) (A.P.v (1 + 1) - A.P.v 1) ≠ 0 ∧
      (InnerProductGeometry.angle (A.P.v 1 - A.P.v 0) (A.P.v (1 + 1) - A.P.v 1) = γ ∨ InnerProductGeometry.angle (A.P.v 1 - A.P.v 0) (A.P.v (1 + 1) - A.P.v 1) = δ) ∧
      ∀ i : Fin A.N, crs (A.P.v (i + 1) - A.P.v i) (A.P.v 1 - A.P.v 0) = 0 ∨ crs (A.P.v (i + 1) - A.P.v i) (A.P.v (1 + 1) - A.P.v 1) = 0 := by
  have h3 : 3 ≤ A.N := A.P.three_le
  have hinj := inj_gen A.P (A.adm.ccw)
  set v := A.P.v with hv
  have hne : ∀ i : Fin A.N, v (i + 1) - v i ≠ 0 := fun i h =>
    succ_ne h3 i (hinj (sub_eq_zero.mp h))
  have halt := alt_of_cycE (cls δ v) (by simpa [PolyA.cl] using h0)
  -- classes
  have hcls : ∀ j, ((intAngle v j = γ ∨ intAngle v j = γ + Real.pi) ∧ cls δ v j = false) ∨
      ((intAngle v j = δ ∨ intAngle v j = δ + Real.pi) ∧ cls δ v j = true) := by
    intro j
    cases hc : cls δ v j
    · left
      refine ⟨?_, rfl⟩
      have := A.adm.ang j
      simp only [cls, decide_eq_false_iff_not, not_or] at hc
      rcases this with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hc.1
      · exact absurd h hc.2
    · right
      refine ⟨?_, rfl⟩
      simpa [cls] using hc
  have hpar : ∀ i : Fin A.N, crs (v (i + 1) - v i) (v (i + 1 + 1 + 1) - v (i + 1 + 1)) = 0 := by
    intro i
    have a1 := intAngle_eq v (i + 1)
    have a2 := intAngle_eq v (i + 1 + 1)
    simp only [add_sub_cancel_right] at a1 a2
    have := parallel_any γ δ hsum (v i) (v (i + 1)) (v (i + 1 + 1)) (v (i + 1 + 1 + 1))
      (sub_ne_zero.mp (hne i)) (sub_ne_zero.mp (hne (i + 1))) (sub_ne_zero.mp (hne (i + 1 + 1))) ?_
    · exact this
    rw [← a1, ← a2]
    rcases hcls (i + 1) with ⟨ha, hc1⟩ | ⟨ha, hc1⟩ <;> rcases hcls (i + 1 + 1) with ⟨hb, hc2⟩ | ⟨hb, hc2⟩
    · exact absurd (hc1.trans hc2.symm) (halt (i + 1))
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact absurd (hc1.trans hc2.symm) (halt (i + 1))
  set s : Fin A.N → Plane := fun i => v (i + 1) - v i with hs
  have hcrs_self : ∀ a : Plane, crs a a = 0 := fun a => by unfold crs; ring
  have hev : ∀ k : ℕ, crs (s ((2 * k : ℕ) : Fin A.N)) (s 0) = 0 := by
    intro k
    induction k with
    | zero => simpa using hcrs_self (s 0)
    | succ k ih =>
      have e1 : (((2 * (k + 1) : ℕ)) : Fin A.N) = ((2 * k : ℕ) : Fin A.N) + 1 + 1 := by
        rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      rw [e1]
      have hp := hpar ((2 * k : ℕ) : Fin A.N)
      exact crs_trans (hne _) (by unfold crs at hp ⊢; linarith) ih
  have hod : ∀ k : ℕ, crs (s ((2 * k + 1 : ℕ) : Fin A.N)) (s 1) = 0 := by
    intro k
    induction k with
    | zero => simpa using hcrs_self (s 1)
    | succ k ih =>
      have e1 : (((2 * (k + 1) + 1 : ℕ)) : Fin A.N) = ((2 * k + 1 : ℕ) : Fin A.N) + 1 + 1 := by
        rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      rw [e1]
      have hp := hpar ((2 * k + 1 : ℕ) : Fin A.N)
      exact crs_trans (hne _) (by unfold crs at hp ⊢; linarith) ih
  have h1 := intAngle_eq v 1
  rw [sub_self] at h1
  have hang := A.adm.ang 1
  rw [h1] at hang
  have hv01 : v 1 ≠ v 0 := by
    have := hne 0
    rw [zero_add] at this
    exact sub_ne_zero.mp this
  have hv12 : v (1 + 1) ≠ v 1 := sub_ne_zero.mp (hne 1)
  obtain ⟨hc, hsn⟩ := turn_cos_sin (v 0) (v 1) (v (1 + 1)) hv01.symm hv12
  have hsin := sin_ne_of_class hγ hδ hsum hang
  refine ⟨sub_ne_zero.mpr hv01, sub_ne_zero.mpr hv12, ?_, ?_, ?_⟩
  · intro h0
    apply hsin
    rw [hsn, h0, zero_div]
  · unfold InnerProductGeometry.angle
    rw [← hc]
    exact arccos_turn hγ hδ hsum hang
  · intro i
    rcases Nat.even_or_odd' i.val with ⟨k, hk | hk⟩
    · have hi : i = ((2 * k : ℕ) : Fin A.N) := by rw [← hk]; simp
      left
      have := hev k
      rw [← hi] at this
      simpa [hs] using this
    · have hi : i = ((2 * k + 1 : ℕ) : Fin A.N) := by rw [← hk]; simp
      right
      have := hod k
      rw [← hi] at this
      simpa [hs] using this

end Erdos634.Draft.Wk68
