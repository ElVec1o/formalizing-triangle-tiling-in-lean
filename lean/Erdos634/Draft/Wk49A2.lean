import Erdos634.Draft.Wk49A
import Erdos634.Draft.Wk48E
import Erdos634.Draft.Wk48H
import Erdos634.Draft.Wk41A

/-!
# Wk49A2: ANG4, an admissible polygon with alternating classes has all sides in two directions (DCG 19 Lemma 7, base case)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
`two_dirs`: for `A : PolyA gamma delta` with `0 < gamma`, `0 < delta`, `gamma + delta = pi` and `cycE A.cl = 0` there are `e f` (the first two sides) with
`crs e f != 0`, `angle e f in {gamma, delta}`, and every side `V_{i+1} - V_i` parallel to `e` or to `f`.
-/

namespace Erdos634.Draft.Wk49

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B

theorem inj_gen {N : ℕ} [NeZero N] (P : SimpleLoop N) (hs : 0 < Erdos634.Draft.Wk25Shoe.shoe P.v) : Function.Injective P.v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' P.three_le
  exact Erdos634.Draft.Wk41A.inj_of_shoe_pos P hs

theorem succ_ne {N : ℕ} [NeZero N] (h3 : 3 ≤ N) (i : Fin N) : i + 1 ≠ i := by
  intro h
  have h1 : (1 : Fin N) = 0 := by simpa using h
  have := congrArg Fin.val h1
  rw [Fin.val_one', Fin.val_zero] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem sin_ne_of_class {γ δ α : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hsum : γ + δ = Real.pi)
    (h : α = γ ∨ α = γ + Real.pi ∨ α = δ ∨ α = δ + Real.pi) : Real.sin (Real.pi - α) ≠ 0 := by
  have sγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have sδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  rcases h with rfl | rfl | rfl | rfl
  · rw [Real.sin_pi_sub]; exact sγ.ne'
  · have : Real.pi - (γ + Real.pi) = -γ := by ring
    rw [this, Real.sin_neg]; exact neg_ne_zero.mpr sγ.ne'
  · rw [Real.sin_pi_sub]; exact sδ.ne'
  · have : Real.pi - (δ + Real.pi) = -δ := by ring
    rw [this, Real.sin_neg]; exact neg_ne_zero.mpr sδ.ne'

theorem arccos_turn {γ δ α : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hsum : γ + δ = Real.pi)
    (h : α = γ ∨ α = γ + Real.pi ∨ α = δ ∨ α = δ + Real.pi) :
    Real.arccos (Real.cos (Real.pi - α)) = γ ∨ Real.arccos (Real.cos (Real.pi - α)) = δ := by
  rcases h with h | h | h | h <;> rw [h]
  · right
    have : Real.pi - γ = δ := by linarith
    rw [this]; exact Real.arccos_cos hδ.le (by linarith)
  · left
    have : Real.pi - (γ + Real.pi) = -γ := by ring
    rw [this, Real.cos_neg]; exact Real.arccos_cos hγ.le (by linarith)
  · left
    have : Real.pi - δ = γ := by linarith
    rw [this]; exact Real.arccos_cos hγ.le (by linarith)
  · right
    have : Real.pi - (δ + Real.pi) = -δ := by ring
    rw [this, Real.cos_neg]; exact Real.arccos_cos hδ.le (by linarith)

theorem two_dirs {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hsum : γ + δ = Real.pi) (A : PolyA γ δ) (h0 : cycE A.cl = 0) :
    ∃ e f : Plane, e ≠ 0 ∧ f ≠ 0 ∧ crs e f ≠ 0 ∧
      (InnerProductGeometry.angle e f = γ ∨ InnerProductGeometry.angle e f = δ) ∧
      ∀ i : Fin A.N, crs (A.P.v (i + 1) - A.P.v i) e = 0 ∨ crs (A.P.v (i + 1) - A.P.v i) f = 0 := by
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
  refine ⟨v 1 - v 0, v (1 + 1) - v 1, sub_ne_zero.mpr hv01, sub_ne_zero.mpr hv12, ?_, ?_, ?_⟩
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

end Erdos634.Draft.Wk49
