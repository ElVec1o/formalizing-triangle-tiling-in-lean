import Erdos634.Draft.Wk73H

/-!
# Wk73I: exact-only variants of the tie tests (no interval work), sound for `fastAlg`

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) (Thm 2); generic helpers.
The interval-first `isZero` of `fastAlg` is a pessimisation for tests that are exact ties by design (corner formulas, Chebyshev table, area identity).
`fast_isZero_of_exact`: if the exact component is zero then `(fastAlg B).isZero` accepts.  `vtxOKx`, `xyOKx`, `areaOK16x` test the exact component only and imply `vtxOK`, `xyOK`, `areaOK16b`.
-/

namespace Erdos634.Draft.Wk73

open Erdos634.Draft.Wk72

theorem fast_isZero_of_exact {B : Alg} {a : FS B} (h : B.isZero a.e = true) : (fastAlg B).isZero a = true := by
  have h0 := B.isZero_sound a.e h
  have hin := a.h
  show (!(decide (0 < a.i.1 ∨ a.i.2 < 0)) && B.isZero a.e) = true
  have hd : decide (0 < a.i.1 ∨ a.i.2 < 0) = false := by
    rw [decide_eq_false_iff_not]
    rintro (hp | hp)
    · have h1 : ((0 : ℚ) : ℝ) < (a.i.1 : ℝ) := Rat.cast_lt.mpr hp
      have h2 := hin.1
      rw [h0] at h2
      simp only [Rat.cast_zero] at h1
      linarith
    · have h1 : (a.i.2 : ℝ) < ((0 : ℚ) : ℝ) := Rat.cast_lt.mpr hp
      have h2 := hin.2
      rw [h0] at h2
      simp only [Rat.cast_zero] at h1
      linarith
  rw [hd]
  simp [h]

variable {B : Alg} {α : ℝ}

def vtxOKx (C : Ctx (fastAlg B) α) (p : PDg (fastAlg B)) (W : Fin 4 → (fastAlg B).S × (fastAlg B).S) : Bool :=
  (List.finRange 4).all fun k =>
    B.isZero ((fastAlg B).sub (W k).1 (vtx C p k).1).e && B.isZero ((fastAlg B).sub (W k).2 (vtx C p k).2).e

theorem vtxOK_of_x {C : Ctx (fastAlg B) α} {p : PDg (fastAlg B)} {W : Fin 4 → (fastAlg B).S × (fastAlg B).S}
    (h : vtxOKx C p W = true) : vtxOK C p W = true := by
  unfold vtxOKx at h
  unfold vtxOK
  simp only [List.all_eq_true, Bool.and_eq_true] at h ⊢
  intro k hk
  obtain ⟨h1, h2⟩ := h k hk
  exact ⟨fast_isZero_of_exact h1, fast_isZero_of_exact h2⟩

def xyOKx (C : Ctx (fastAlg B) α) (n : ℕ) (XY : Fin n → (fastAlg B).S × (fastAlg B).S) : Bool :=
  (List.finRange n).all fun k =>
    B.isZero ((fastAlg B).sub (XY k).1 (Xd C k)).e && B.isZero ((fastAlg B).sub (XY k).2 (Yd C k)).e

theorem xyOK_of_x {C : Ctx (fastAlg B) α} {n : ℕ} {XY : Fin n → (fastAlg B).S × (fastAlg B).S}
    (h : xyOKx C n XY = true) : xyOK C n XY = true := by
  unfold xyOKx at h
  unfold xyOK
  simp only [List.all_eq_true, Bool.and_eq_true] at h ⊢
  intro k hk
  obtain ⟨h1, h2⟩ := h k hk
  exact ⟨fast_isZero_of_exact h1, fast_isZero_of_exact h2⟩

/-- the expression tested by `areaOK16b` -/
def areaExpr (A : Alg) {β : ℝ} (C : Ctx A β) (n : ℕ) (R8 : A.S) {m : ℕ} (pd : Fin m → PDg A) : A.S :=
  A.sub (A.mul (A.ofInt 16) (A.mul (A.mul (A.mul C.sE C.sE) (A.add (A.mul (A.ofInt 2) C.xE) C.tE)) (lamSqSum A pd)))
    (A.mul (A.ofInt n) (A.mul (A.mul R8 R8) (A.sub (A.ofInt 2) C.tE)))

theorem areaOK16b_eq {A : Alg} {β : ℝ} (C : Ctx A β) (n : ℕ) (R8 : A.S) {m : ℕ} (pd : Fin m → PDg A) :
    areaOK16b C n R8 pd = A.isZero (areaExpr A C n R8 pd) := rfl

def areaOK16x (C : Ctx (fastAlg B) α) (n : ℕ) (R8 : (fastAlg B).S) {m : ℕ} (pd : Fin m → PDg (fastAlg B)) : Bool :=
  B.isZero (areaExpr (fastAlg B) C n R8 pd).e

theorem areaOK16b_of_x {C : Ctx (fastAlg B) α} {n : ℕ} {R8 : (fastAlg B).S} {m : ℕ} {pd : Fin m → PDg (fastAlg B)}
    (h : areaOK16x C n R8 pd = true) : areaOK16b C n R8 pd = true := by
  unfold areaOK16x at h
  rw [areaOK16b_eq]
  exact fast_isZero_of_exact h

end Erdos634.Draft.Wk73
