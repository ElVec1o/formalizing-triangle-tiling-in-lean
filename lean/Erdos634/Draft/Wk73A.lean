import Erdos634.Draft.Wk72J

/-!
# Wk73A: a lazy interval-first `Alg` wrapper (`fastAlg`) and a generic root-existence lemma for a monic relation

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425 (Theorem 2: the layer serves the constructions for `n >= 7`); the layer is generic.

* `fastAlg A`: elements are `(e, i, h)` with `e : A.S`, a rational enclosure `i` carried through every operation (`ivAdd/ivNeg/ivMul`), and the proof `h : InIV i (A.ev e)`.
  All the `Alg` laws hold, so every theorem of `Wk72` (in particular `thm2_of_cover_W`) applies to `fastAlg A` unchanged.  The point is only the cost of the kernel computation:
  `isZero` first asks the enclosure (`0 < lo` or `hi < 0` gives `false` at once) and only then the exact test, and the exact component `e` of a product is evaluated only when it is demanded
  (kernel reduction is lazy), so strictly positive sign tests never compute the exact element; exact ties still go through the exact zero test, which is SOUND for any relation.
* `exists_root_rel`: for a relation list `rBE` over `A` and a rational interval `[xl, xu]` at whose ends the interval Horner enclosure of `evB` is on the correct side of `x^d`,
  there is a real root `x ∈ [xl, xu]` of `evB A x rBE = x ^ d` (intermediate value theorem; the enclosures are re-proved, not assumed).
-/

namespace Erdos634.Draft.Wk73

open Erdos634.Draft.Wk72 Erdos634.Draft.Wk72.PE

structure FS (A : Alg) where
  e : A.S
  i : IV
  h : InIV i (A.ev e)

def lift (A : Alg) (e : A.S) : FS A := ⟨e, A.iv e, A.iv_sound e⟩

def fastAlg (A : Alg) : Alg where
  S := FS A
  add := fun a b => ⟨A.add a.e b.e, ivAdd a.i b.i, by rw [A.ev_add]; exact ivAdd_sound a.h b.h⟩
  neg := fun a => ⟨A.neg a.e, ivNeg a.i, by rw [A.ev_neg]; exact ivNeg_sound a.h⟩
  mul := fun a b => ⟨A.mul a.e b.e, ivMul a.i b.i, by rw [A.ev_mul]; exact ivMul_sound a.h b.h⟩
  zero := ⟨A.zero, ((0 : ℚ), (0 : ℚ)), by unfold InIV; simp [A.ev_zero]⟩
  one := ⟨A.one, ((1 : ℚ), (1 : ℚ)), by unfold InIV; simp [A.ev_one]⟩
  ofInt := fun k => ⟨A.ofInt k, ((k : ℚ), (k : ℚ)), by unfold InIV; simp [A.ev_ofInt]⟩
  ev := fun a => A.ev a.e
  isZero := fun a => !(decide (0 < a.i.1 ∨ a.i.2 < 0)) && A.isZero a.e
  iv := fun a => a.i
  ev_add := fun a b => A.ev_add a.e b.e
  ev_neg := fun a => A.ev_neg a.e
  ev_mul := fun a b => A.ev_mul a.e b.e
  ev_zero := A.ev_zero
  ev_one := A.ev_one
  ev_ofInt := fun k => A.ev_ofInt k
  isZero_sound := by
    intro a h
    simp only [Bool.and_eq_true] at h
    exact A.isZero_sound a.e h.2
  iv_sound := fun a => a.h

theorem fast_ev (A : Alg) (e : A.S) : (fastAlg A).ev (lift A e) = A.ev e := rfl

/-! ### a root of a monic relation by the intermediate value theorem, with proved enclosure tests -/

theorem evB_cont (A : Alg) (p : List A.S) : Continuous (fun θ : ℝ => evB A θ p) := by
  induction p with
  | nil => simp only [evB]; exact continuous_const
  | cons a l ih =>
    simp only [evB]
    exact (continuous_const.mul (continuous_pow _)).add ih

theorem evB_ge_of_ivH (A : Alg) (r : List A.S) (y : ℚ) (h : y ^ r.length ≤ (ivH A (y, y) (0, 0) r).1) :
    ((y : ℝ)) ^ r.length ≤ evB A (y : ℝ) r := by
  have hθ : InIV (y, y) (y : ℝ) := ⟨le_refl _, le_refl _⟩
  have h0 : InIV ((0 : ℚ), (0 : ℚ)) (0 : ℝ) := by unfold InIV; simp
  have := ivH_sound (A := A) hθ r h0
  rw [evH_eq, zero_mul, zero_add] at this
  have h2 : (((y ^ r.length : ℚ)) : ℝ) ≤ (((ivH A (y, y) (0, 0) r).1 : ℚ) : ℝ) := Rat.cast_le.mpr h
  push_cast at h2
  exact h2.trans this.1

theorem evB_le_of_ivH (A : Alg) (r : List A.S) (y : ℚ) (h : (ivH A (y, y) (0, 0) r).2 ≤ y ^ r.length) :
    evB A (y : ℝ) r ≤ ((y : ℝ)) ^ r.length := by
  have hθ : InIV (y, y) (y : ℝ) := ⟨le_refl _, le_refl _⟩
  have h0 : InIV ((0 : ℚ), (0 : ℚ)) (0 : ℝ) := by unfold InIV; simp
  have := ivH_sound (A := A) hθ r h0
  rw [evH_eq, zero_mul, zero_add] at this
  have h2 : (((ivH A (y, y) (0, 0) r).2 : ℚ) : ℝ) ≤ (((y ^ r.length : ℚ)) : ℝ) := Rat.cast_le.mpr h
  push_cast at h2
  exact this.2.trans h2

theorem exists_root_rel (A : Alg) (r : List A.S) (xl xu : ℚ) (hle : xl ≤ xu)
    (hl : xl ^ r.length ≤ (ivH A (xl, xl) (0, 0) r).1) (hu : (ivH A (xu, xu) (0, 0) r).2 ≤ xu ^ r.length) :
    ∃ x : ℝ, (xl : ℝ) ≤ x ∧ x ≤ (xu : ℝ) ∧ evB A x r = x ^ r.length := by
  have hle' : (xl : ℝ) ≤ (xu : ℝ) := by exact_mod_cast hle
  have hcont : Continuous (fun y : ℝ => y ^ r.length - evB A y r) :=
    (continuous_pow _).sub (evB_cont A r)
  have h1 : (fun y : ℝ => y ^ r.length - evB A y r) (xl : ℝ) ≤ 0 := by
    have := evB_ge_of_ivH A r xl hl
    simp only; linarith
  have h2 : 0 ≤ (fun y : ℝ => y ^ r.length - evB A y r) (xu : ℝ) := by
    have := evB_le_of_ivH A r xu hu
    simp only; linarith
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := intermediate_value_Icc hle' hcont.continuousOn ⟨h1, h2⟩
  refine ⟨x, hx1, hx2, ?_⟩
  simp only at hx
  linarith

end Erdos634.Draft.Wk73
