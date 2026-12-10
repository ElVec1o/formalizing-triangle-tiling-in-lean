import Mathlib
import Erdos634.Draft.Wk46A

/-!
# Wk46B: the image of a strictly convex polygon under a similarity is a strictly convex polygon (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Definition 18 and Theorem 20, p. 293-294: `P'` similar to `P`), Beeson-Zhang (corpus `ConvPoly`).

For `P : ConvPoly M` (counter-clockwise, strictly convex) and a similarity `E` (`IsSim r E`, reflections allowed) the copy `E(P)` is again a `ConvPoly M`
(`convMap P hE`): its vertices are `E (P.v i)` if `E` preserves orientation and `E (P.v (-i))` (the vertex order reversed, to stay counter-clockwise) if `E` reverses it.
* `carrier_convMap`: `(convMap P hE).carrier = E '' P.carrier` for `E` an affine equivalence.
* `range_convMap`: the set of vertex coordinates of the copy is `{E (P.v i) c}` (the same set in both cases).
Witness/negative control: Wk46F (reflection image of a triangle; the shear is not a similarity).
-/

open Erdos634.Geometry Erdos634.CertCoord
open Erdos634.Laczkovich9z3 (IsSim)
open Erdos634.Draft.LaczFormal.Thm21 (ConvPoly cross2)

namespace Erdos634.Draft.Wk46B

variable {M : ℕ} [NeZero M]

theorem cross_neg_swap (a z c : Plane) : cross2 (a - z) (c - z) = - cross2 (z - a) (c - a) := by
  unfold cross2; simp only [PiLp.sub_apply]; ring

/-- the copy of `P` under a map `E` with sign `rev` (`true`: orientation reversing) and ratio `r`, vertices listed counter-clockwise -/
noncomputable def convMapOf (P : ConvPoly M) (E : Plane → Plane) (r : ℝ) (hr : 0 < r) (rev : Bool)
    (hsgn : ∀ x y z, cross2 (E x - E z) (E y - E z) = (cond rev (-1 : ℝ) 1) * r ^ 2 * cross2 (x - z) (y - z)) :
    ConvPoly M where
  v := fun i => cond rev (E (P.v (-i))) (E (P.v i))
  three_le := P.three_le
  left := by
    intro i j hji hji1
    cases rev
    · have h := hsgn (P.v (i + 1)) (P.v j) (P.v i)
      have hP := P.left i j hji hji1
      show 0 < cross2 (E (P.v (i + 1)) - E (P.v i)) (E (P.v j) - E (P.v i))
      rw [h]
      simp only [cond_false, one_mul]
      exact mul_pos (pow_pos hr 2) hP
    · have e : -(i + 1) + 1 = -i := by abel
      have h1 : -j ≠ -(i + 1) := fun h => hji1 (neg_injective h)
      have h2 : -j ≠ -(i + 1) + 1 := by rw [e]; exact fun h => hji (neg_injective h)
      have hP := P.left (-(i + 1)) (-j) h1 h2
      have h := hsgn (P.v (-(i + 1))) (P.v (-j)) (P.v (-i))
      show 0 < cross2 (E (P.v (-(i + 1))) - E (P.v (-i))) (E (P.v (-j)) - E (P.v (-i)))
      rw [e] at hP
      rw [h, cross_neg_swap]
      simp only [cond_true]
      have := mul_pos (pow_pos hr 2) hP
      linarith

theorem range_convMapOf (P : ConvPoly M) (E : Plane → Plane) (r : ℝ) (hr : 0 < r) (rev : Bool)
    (hsgn : ∀ x y z, cross2 (E x - E z) (E y - E z) = (cond rev (-1 : ℝ) 1) * r ^ 2 * cross2 (x - z) (y - z)) :
    Set.range (fun p : Fin M × Fin 2 => (convMapOf P E r hr rev hsgn).v p.1 p.2) =
      Set.range (fun p : Fin M × Fin 2 => E (P.v p.1) p.2) := by
  cases rev
  · rfl
  · ext z
    constructor
    · rintro ⟨⟨i, c⟩, rfl⟩
      exact ⟨(-i, c), rfl⟩
    · rintro ⟨⟨i, c⟩, rfl⟩
      exact ⟨(-i, c), by simp [convMapOf]⟩

/-- the signed-area condition of the copy at edge `i`, in terms of `P` -/
theorem carrier_convMapOf (P : ConvPoly M) (E : Plane ≃ᵃ[ℝ] Plane) (r : ℝ) (hr : 0 < r) (rev : Bool)
    (hsgn : ∀ x y z, cross2 (E x - E z) (E y - E z) = (cond rev (-1 : ℝ) 1) * r ^ 2 * cross2 (x - z) (y - z)) :
    (convMapOf P E r hr rev hsgn).carrier = E '' P.carrier := by
  ext x
  constructor
  · intro hx
    refine ⟨E.symm x, ?_, E.apply_symm_apply x⟩
    intro a
    cases rev
    · have h := hx a
      have h2 := hsgn (P.v (a + 1)) (E.symm x) (P.v a)
      change 0 ≤ cross2 (E (P.v (a + 1)) - E (P.v a)) (x - E (P.v a)) at h
      rw [← E.apply_symm_apply x, h2] at h
      simp only [cond_false, one_mul] at h
      exact (mul_nonneg_iff_of_pos_left (pow_pos hr 2)).mp h
    · have e1 : -(-a - 1) = a + 1 := by abel
      have e2 : -(-a - 1 + 1) = a := by abel
      have h := hx (-a - 1)
      change 0 ≤ cross2 (E (P.v (-(-a - 1 + 1))) - E (P.v (-(-a - 1)))) (x - E (P.v (-(-a - 1)))) at h
      rw [e1, e2] at h
      have h2 := hsgn (P.v a) (E.symm x) (P.v (a + 1))
      rw [← E.apply_symm_apply x, h2, cross_neg_swap] at h
      simp only [cond_true] at h
      have : 0 ≤ r ^ 2 * cross2 (P.v (a + 1) - P.v a) (E.symm x - P.v a) := by linarith
      exact (mul_nonneg_iff_of_pos_left (pow_pos hr 2)).mp this
  · rintro ⟨y, hy, rfl⟩ i
    cases rev
    · have h2 := hsgn (P.v (i + 1)) y (P.v i)
      change 0 ≤ cross2 (E (P.v (i + 1)) - E (P.v i)) (E y - E (P.v i))
      rw [h2]
      simp only [cond_false, one_mul]
      exact mul_nonneg (pow_pos hr 2).le (hy i)
    · have e1 : -(i + 1) + 1 = -i := by abel
      have h := hy (-(i + 1))
      rw [e1] at h
      have h2 := hsgn (P.v (-(i + 1))) y (P.v (-i))
      change 0 ≤ cross2 (E (P.v (-(i + 1))) - E (P.v (-i))) (E y - E (P.v (-i)))
      rw [h2, cross_neg_swap]
      simp only [cond_true]
      have := mul_nonneg (pow_pos hr 2).le h
      linarith

/-! ### the copy under an arbitrary similarity -/

/-- the sign data of a similarity, as a Bool -/
noncomputable def revOf {r : ℝ} {f : Plane → Plane} (hf : IsSim r f) : Bool :=
  open Classical in decide (Classical.choose (Erdos634.Draft.Wk46A.simSign hf) = -1)

theorem hsgn_of {r : ℝ} {f : Plane → Plane} (hf : IsSim r f) :
    ∀ x y z, cross2 (f x - f z) (f y - f z) = (cond (revOf hf) (-1 : ℝ) 1) * r ^ 2 * cross2 (x - z) (y - z) := by
  intro x y z
  obtain ⟨hs, hc⟩ := Classical.choose_spec (Erdos634.Draft.Wk46A.simSign hf)
  rw [hc x y z]
  unfold revOf
  rcases hs with h | h
  · rw [h]
    have : ¬ ((1 : ℝ) = -1) := by norm_num
    simp [this]
  · rw [h]
    simp

/-- **the similar copy `E(P)` of a strictly convex polygon**, again a `ConvPoly M` -/
noncomputable def convMap (P : ConvPoly M) {r : ℝ} {E : Plane → Plane} (hE : IsSim r E) : ConvPoly M :=
  convMapOf P E r hE.1 (revOf hE) (hsgn_of hE)

theorem carrier_convMap (P : ConvPoly M) {r : ℝ} (E : Plane ≃ᵃ[ℝ] Plane) (hE : IsSim r E) :
    (convMap P hE).carrier = E '' P.carrier :=
  carrier_convMapOf P E r hE.1 (revOf hE) (hsgn_of hE)

theorem range_convMap (P : ConvPoly M) {r : ℝ} {E : Plane → Plane} (hE : IsSim r E) :
    Set.range (fun p : Fin M × Fin 2 => (convMap P hE).v p.1 p.2) =
      Set.range (fun p : Fin M × Fin 2 => E (P.v p.1) p.2) :=
  range_convMapOf P E r hE.1 (revOf hE) (hsgn_of hE)

end Erdos634.Draft.Wk46B

#print axioms Erdos634.Draft.Wk46B.carrier_convMap
#print axioms Erdos634.Draft.Wk46B.range_convMap
