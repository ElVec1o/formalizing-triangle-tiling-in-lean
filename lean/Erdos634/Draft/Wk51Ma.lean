import Erdos634.Draft.Wk51L

/-!
# Wk51Ma: the real-number estimate for the point to the left of the leg, and `rot` in the frame

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
`tin_point_arith`: the point with frame coordinates `X = (j + 1/2) l c + sigma s`, `Y = (j + 1/2) l s - sigma c` (the midpoint of the leg `P_j P_{j+1}` moved by `sigma` along the left normal `(s, -c)`)
satisfies the four inequalities of `Tin_iff` as soon as `0 < sigma` and `4 sigma < l s^2`.
`rot_comb`: `rot (x u + y vv u) = y u - x vv u`.
-/

namespace Erdos634.Draft.Wk51

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.Wk50 Erdos634.Draft.Wk23ConvexAngleBridge2

theorem tin_point_arith (ℓ s c σ j : ℝ) (hℓ : 0 < ℓ) (hs : 0 < s) (hs1 : s ≤ 1) (hc1 : |c| ≤ 1) (hsc : s ^ 2 + c ^ 2 = 1)
    (hσ : 0 < σ) (hσ4 : 4 * σ < ℓ * s ^ 2) :
    0 < s * (((j + 1 / 2) * ℓ * c + σ * s) - j * ℓ * c) - c * (((j + 1 / 2) * ℓ * s - σ * c) - j * (ℓ * s)) ∧
    ((j + 1 / 2) * ℓ * s - σ * c) < (j + 1) * (ℓ * s) ∧
    0 < -(ℓ * s) * (((j + 1 / 2) * ℓ * c + σ * s) - ((j + 1) * ℓ * c + (ℓ * (s + 2 * |c|) - 2 * ℓ * c))) -
      ℓ * c * (((j + 1 / 2) * ℓ * s - σ * c) - (j + 1) * (ℓ * s)) ∧
    j * (ℓ * s) < ((j + 1 / 2) * ℓ * s - σ * c) := by
  have hab : 0 ≤ |c| := abs_nonneg c
  have hcn : 0 ≤ c + |c| := by linarith [neg_abs_le c]
  have hcp : 0 ≤ |c| - c := by linarith [le_abs_self c]
  have hss : s ^ 2 ≤ s := by nlinarith
  have hσs : σ < ℓ * s / 4 := by nlinarith
  have hcσ : σ * |c| ≤ σ := by nlinarith
  have hσc1 : σ * c ≤ σ := by nlinarith [mul_nonneg hσ.le hcp, mul_nonneg hσ.le hab]
  have hσc2 : -σ ≤ σ * c := by nlinarith [mul_nonneg hσ.le hcn]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : s * (((j + 1 / 2) * ℓ * c + σ * s) - j * ℓ * c) - c * (((j + 1 / 2) * ℓ * s - σ * c) - j * (ℓ * s)) = σ * (s ^ 2 + c ^ 2) := by ring
    rw [this, hsc]; linarith
  · have : (0 : ℝ) < ℓ * s := mul_pos hℓ hs
    nlinarith
  · have key : -(ℓ * s) * (((j + 1 / 2) * ℓ * c + σ * s) - ((j + 1) * ℓ * c + (ℓ * (s + 2 * |c|) - 2 * ℓ * c))) -
        ℓ * c * (((j + 1 / 2) * ℓ * s - σ * c) - (j + 1) * (ℓ * s)) =
        ℓ * s * (ℓ * (s + 2 * |c|) - ℓ * c) - ℓ * σ * (s ^ 2 - c ^ 2) := by ring
    rw [key]
    have h1 : ℓ * s * (ℓ * (s + 2 * |c|) - ℓ * c) ≥ ℓ ^ 2 * s ^ 2 := by
      have : ℓ * (s + 2 * |c|) - ℓ * c ≥ ℓ * s := by nlinarith [mul_nonneg hℓ.le hab, mul_nonneg hℓ.le hcp]
      nlinarith [mul_pos hℓ hs]
    have h2 : ℓ * σ * (s ^ 2 - c ^ 2) ≤ ℓ * σ := by
      have : s ^ 2 - c ^ 2 ≤ 1 := by nlinarith [sq_nonneg c]
      nlinarith [mul_pos hℓ hσ]
    nlinarith [mul_pos hℓ hs]
  · have : (0 : ℝ) < ℓ * s := mul_pos hℓ hs
    nlinarith

theorem rot_comb (u : Plane) (x y : ℝ) : rot (x • u + y • vv u) = y • u - x • vv u := by
  ext i
  fin_cases i
  · simp [rot, mkPt_zero, vv_0, vv_1]; ring
  · simp [rot, mkPt_one, vv_0, vv_1]; ring

end Erdos634.Draft.Wk51
