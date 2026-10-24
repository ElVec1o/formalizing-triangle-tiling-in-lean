-- Draft/LaczFormalBZL7o9.lean -- Case O, geometry -> data for a strictly convex polygon `ConvPoly M`: complex edge vectors, the turn relation from `turn_of_angle`,
-- and `edges_wseq`: if every side is m_k L then the edge vectors are U0 * wseq (a rotation of the model sequence of o5), closure and shoelace invariance.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Thm 2.1), Beeson-Zhang (arXiv 2604.01314).
import Erdos634.Draft.LaczFormalBZL7o8
import Erdos634.Draft.LaczFormalRG4Geo

open scoped BigOperators ComplexConjugate Fin.NatCast
open Finset Real Complex Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal.CaseO

/-- complex number of a plane vector. -/
def zc (u : Erdos634.Geometry.Plane) : ℂ := ⟨u 0, u 1⟩

theorem cr_zc (a b : Erdos634.Geometry.Plane) : cr (zc a) (zc b) = cross2 a b := by simp [cr, zc, cross2]

theorem norm_zc (u : Erdos634.Geometry.Plane) : ‖zc u‖ = ‖u‖ := by
  have h1 : ‖zc u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [zc]; ring
  have h2 := norm_sq_plane u
  have : ‖zc u‖ ^ 2 = ‖u‖ ^ 2 := by rw [h1, h2]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

variable {M : ℕ} [NeZero M]

theorem turn_c (P : ConvPoly M) (i : Fin M) :
    (‖P.e (i - 1)‖ : ℂ) * zc (P.e i) = -(‖P.e i‖ : ℂ) * Complex.exp (((-(P.angle i) : ℝ) : ℂ) * I) * zc (P.e (i - 1)) := by
  obtain ⟨hc, hi⟩ := turn_of_angle P i
  rw [inner_plane] at hi
  unfold cross2 at hc
  have hA : 0 < ‖P.e (i - 1)‖ := norm_pos_iff.mpr (P.e_ne_zero P.three_le (i - 1))
  have hA2 := norm_sq_plane (P.e (i - 1))
  apply mul_left_cancel₀ (show ((‖P.e (i - 1)‖ : ℝ) : ℂ) ≠ 0 by exact_mod_cast hA.ne')
  have hre : (Complex.exp (((-(P.angle i) : ℝ) : ℂ) * I)).re = Real.cos (P.angle i) := by
    rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have him : (Complex.exp (((-(P.angle i) : ℝ) : ℂ) * I)).im = -Real.sin (P.angle i) := by
    rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, hre, him, zc]
    linear_combination (P.e i 0) * hA2 + (P.e (i - 1) 0) * hi - (P.e (i - 1) 1) * hc
  · simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, hre, him, zc]
    linear_combination (P.e i 1) * hA2 + (P.e (i - 1) 1) * hi + (P.e (i - 1) 0) * hc

theorem exp_pi_sub (θ : ℝ) : Complex.exp (((π - θ : ℝ) : ℂ) * I) = -Complex.exp (((-θ : ℝ) : ℂ) * I) := by
  have : (((π - θ : ℝ) : ℂ) * I) = (π : ℂ) * I + ((-θ : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; ring

theorem Phi_succ (θ : ℕ → ℝ) (k : ℕ) : Phi θ (k + 1) = Phi θ k + (π - θ (k + 1)) := by
  simp only [Phi, sum_range_succ]

theorem edges_wseq (P : ConvPoly M) {L : ℝ} (hL : 0 < L) (m : ℕ → ℕ) (hm : ∀ k, 0 < m k)
    (hside : ∀ k : ℕ, ‖P.e (k : Fin M)‖ = m k * L) :
    ∃ U0 : ℂ, ‖U0‖ = 1 ∧
      ∀ k : ℕ, zc (P.e (k : Fin M)) = U0 * wseq m L (fun j => P.angle (j : Fin M)) k := by
  have hpos : ∀ k, (0 : ℝ) < m k * L := fun k => by have := hm k; positivity
  refine ⟨zc (P.e ((0 : ℕ) : Fin M)) / (((m 0 * L : ℝ)) : ℂ), ?_, ?_⟩
  · rw [norm_div, norm_zc, hside 0, Complex.norm_real, Real.norm_of_nonneg (hpos 0).le]
    exact div_self (hpos 0).ne'
  · intro k
    induction k with
    | zero =>
      simp only [wseq, Phi, range_zero, sum_empty, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
      have : (((m 0 : ℝ) * L : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hpos 0).ne'
      field_simp
    | succ k ih =>
      have ht := turn_c P (((k + 1 : ℕ)) : Fin M)
      have hi1 : (((k + 1 : ℕ) : Fin M) - 1) = (k : Fin M) := by push_cast; simp
      rw [hi1, hside k, hside (k + 1)] at ht
      set U0 : ℂ := zc (P.e ((0 : ℕ) : Fin M)) / (((m 0 * L : ℝ)) : ℂ) with hU0
      have hA : (((m k : ℝ) * L : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hpos k).ne'
      have hwk : wseq m L (fun j => P.angle (j : Fin M)) k = (((m k : ℝ) * L : ℝ) : ℂ) * Complex.exp ((Phi (fun j => P.angle (j : Fin M)) k : ℂ) * I) := rfl
      rw [hwk] at ih
      have hwk1 : wseq m L (fun j => P.angle (j : Fin M)) (k + 1) =
          (((m (k + 1) : ℝ) * L : ℝ) : ℂ) * (Complex.exp ((Phi (fun j => P.angle (j : Fin M)) k : ℂ) * I) *
            (-Complex.exp (((-(P.angle ((k + 1 : ℕ) : Fin M)) : ℝ) : ℂ) * I))) := by
        unfold wseq
        rw [Phi_succ, ← exp_pi_sub, ← Complex.exp_add]
        congr 2
        push_cast; ring
      rw [hwk1]
      apply mul_left_cancel₀ hA
      rw [ht, ih]
      ring

theorem edges_sum_zero (P : ConvPoly M) : ∑ k : Fin M, zc (P.e k) = 0 := by
  have : ∑ k : Fin M, P.e k = 0 := by
    unfold ConvPoly.e
    rw [Finset.sum_sub_distrib]
    have := Equiv.sum_comp (Equiv.addRight (1 : Fin M)) P.v
    simp only [Equiv.coe_addRight] at this
    rw [this, sub_self]
  have h0 := congrArg zc this
  have hz : ∀ (s : Finset (Fin M)) (f : Fin M → Erdos634.Geometry.Plane), zc (∑ k ∈ s, f k) = ∑ k ∈ s, zc (f k) := by
    intro s f
    apply Complex.ext <;> simp [zc, Complex.re_sum, Complex.im_sum]
  rw [← hz, this]
  apply Complex.ext <;> simp [zc]

end Erdos634.Draft.LaczFormal.CaseO
