import Mathlib
import Erdos634.Draft.L1990NC3F

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- non-convex part NC3-G: linear functionals on the plane

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 1), Beeson-Zhang.

`lin_apply`: coordinates of a linear functional.  `common_pos_dir`: two nonzero functionals with no common vector at value 1 have the
same kernel direction (`par_kernel`), and a nonzero functional vanishing on two vectors forces their cross product to vanish (`cross_zero_of_ker`).
-/

namespace Erdos634.Laczkovich.L1990NC3

open Erdos634.Geometry Erdos634.CertCoord

theorem vec_decomp (w : Plane) : w = w 0 • mkPt 1 0 + w 1 • mkPt 0 1 := by
  ext j; fin_cases j <;> simp

theorem lin_apply (f : Plane →ₗ[ℝ] ℝ) (w : Plane) : f w = w 0 * f (mkPt 1 0) + w 1 * f (mkPt 0 1) := by
  conv_lhs => rw [vec_decomp w]
  rw [map_add, map_smul, map_smul]; simp

theorem lin_ne_zero_coeff (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) : f (mkPt 1 0) ≠ 0 ∨ f (mkPt 0 1) ≠ 0 := by
  by_contra h
  push Not at h
  apply hf
  ext w
  rw [lin_apply, h.1, h.2]; simp

theorem common_pos_dir (f g : Plane →ₗ[ℝ] ℝ)
    (hD : f (mkPt 1 0) * g (mkPt 0 1) - f (mkPt 0 1) * g (mkPt 1 0) ≠ 0) :
    ∃ v : Plane, f v = 1 ∧ g v = 1 := by
  set f0 := f (mkPt 1 0)
  set f1 := f (mkPt 0 1)
  set g0 := g (mkPt 1 0)
  set g1 := g (mkPt 0 1)
  set D := f0 * g1 - f1 * g0 with hDd
  refine ⟨mkPt ((g1 - f1) / D) ((f0 - g0) / D), ?_, ?_⟩
  · rw [lin_apply]; simp only [mkPt_zero, mkPt_one]
    field_simp; ring
  · rw [lin_apply]; simp only [mkPt_zero, mkPt_one]
    field_simp; ring

/-- NOTE (second-reader, 2026-10-24): the hypothesis `hf : f ≠ 0` is NOT used in the proof (only `hg` and `hno` are); it is kept
so that existing callers stay valid. -/
theorem par_kernel (f g : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) (hg : g ≠ 0) (hno : ¬ ∃ v : Plane, f v = 1 ∧ g v = 1) :
    ∀ w, g w = 0 → f w = 0 := by
  intro w hw
  have hD : f (mkPt 1 0) * g (mkPt 0 1) - f (mkPt 0 1) * g (mkPt 1 0) = 0 := by
    by_contra h
    exact hno (common_pos_dir f g h)
  rw [lin_apply] at hw ⊢
  set f0 := f (mkPt 1 0)
  set f1 := f (mkPt 0 1)
  set g0 := g (mkPt 1 0)
  set g1 := g (mkPt 0 1)
  rcases lin_ne_zero_coeff g hg with h | h
  · have h' : g0 ≠ 0 := h
    have : g0 * (w 0 * f0 + w 1 * f1) = 0 := by linear_combination f0 * hw - w 1 * hD
    rcases mul_eq_zero.mp this with h'' | h''
    · exact absurd h'' h'
    · exact h''
  · have h' : g1 ≠ 0 := h
    have : g1 * (w 0 * f0 + w 1 * f1) = 0 := by linear_combination f1 * hw + w 0 * hD
    rcases mul_eq_zero.mp this with h'' | h''
    · exact absurd h'' h'
    · exact h''

theorem cross_zero_of_ker (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) {d1 d2 : Plane} (h1 : f d1 = 0) (h2 : f d2 = 0) :
    d1 0 * d2 1 - d1 1 * d2 0 = 0 := by
  rw [lin_apply] at h1 h2
  rcases lin_ne_zero_coeff f hf with h | h
  · set f0 := f (mkPt 1 0)
    set f1 := f (mkPt 0 1)
    have h0 : f0 ≠ 0 := h
    have : f0 * (d1 0 * d2 1 - d1 1 * d2 0) = 0 := by linear_combination d2 1 * h1 - d1 1 * h2
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' h0
    · exact h'
  · set f0 := f (mkPt 1 0)
    set f1 := f (mkPt 0 1)
    have h0 : f1 ≠ 0 := h
    have : f1 * (d1 0 * d2 1 - d1 1 * d2 0) = 0 := by linear_combination d1 0 * h2 - d2 0 * h1
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' h0
    · exact h'

end Erdos634.Laczkovich.L1990NC3

#print axioms Erdos634.Laczkovich.L1990NC3.par_kernel
#print axioms Erdos634.Laczkovich.L1990NC3.cross_zero_of_ker
