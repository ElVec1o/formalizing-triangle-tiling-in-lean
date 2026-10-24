-- Draft/LaczFormalBZL7o10.lean -- Case O, POLYGON-LEVEL theorem: for a strictly convex polygon `ConvPoly M` whose sides are m_k * (lambda * c0), c0 = sqrt K / p, K = p^2+q^2+pq not a square, whose
-- corner angles are d_i alpha + e_i pi/3 (alpha irrational multiple of pi, cos/sin alpha as for the tile (q, p, sqrt K)), and whose shoelace sum is lambda^2 * A * sqrt 3 (A rational), every d_i is EVEN.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Thm 2.1), Beeson-Zhang (arXiv 2604.01314).
import Erdos634.Draft.LaczFormalBZL7o9
import Erdos634.Draft.LaczFormalRG9Geo

open scoped BigOperators ComplexConjugate Fin.NatCast
open Finset Real Complex Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal.CaseO

theorem cr_scale (s x y : ℂ) : cr (s * x) (s * y) = Complex.normSq s * cr x y := by
  simp only [cr, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]; ring

theorem Sh_scale {n : ℕ} (s : ℂ) (v : Fin n → ℂ) : Sh (fun k => s * v k) = Complex.normSq s * Sh v := by
  unfold Sh
  simp only [cr_scale]
  rw [mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [mul_sum]
  refine sum_congr rfl (fun k _ => ?_)
  split_ifs <;> ring

variable {M : ℕ} [NeZero M]

theorem caseO_poly (P : ConvPoly M) (p q K : ℕ) (hp : 0 < p) (hK : ¬ IsSquare K)
    (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * π)
    (hcos : Real.cos α = (2 + ((q : ℚ) / p : ℚ)) / (2 * (Real.sqrt K / p)))
    (hsin : Real.sin α = (((q : ℚ) / p : ℚ) : ℝ) * Real.sqrt 3 / (2 * (Real.sqrt K / p)))
    (dF eF : Fin M → ℤ) (hang : ∀ i : Fin M, P.angle i = dF i * α + eF i * (π / 3))
    (mF : Fin M → ℕ) (hm : ∀ i, 0 < mF i) {lam : ℝ} (hlam : 0 < lam)
    (hside : ∀ i : Fin M, ‖P.e i‖ = mF i * (lam * (Real.sqrt K / p)))
    (A : ℚ) (harea : ∑ j : Fin M, ∑ k : Fin M, (if j < k then cross2 (P.e j) (P.e k) else 0) = lam ^ 2 * (A * Real.sqrt 3)) :
    ∀ i : Fin M, Even (dF i) := by
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · exact absurd (h ▸ ⟨0, rfl⟩) hK
    · exact h
  have hc : 0 < Real.sqrt K / p := by
    have : (0 : ℝ) < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hKpos)
    have : (0 : ℝ) < p := by exact_mod_cast hp
    positivity
  set c0 : ℝ := Real.sqrt K / p with hc0
  set θ : ℕ → ℝ := fun j => P.angle (j : Fin M) with hθdef
  set d : ℕ → ℤ := fun j => dF (j : Fin M) with hddef
  set e : ℕ → ℤ := fun j => eF (j : Fin M) with heddef
  set l : ℕ → ℕ := fun j => mF (j : Fin M) with hldef
  have hL : 0 < lam * c0 := by positivity
  obtain ⟨U0, hU0, hedge⟩ := edges_wseq P hL l (fun k => hm _) (fun k => hside _)
  -- relation between wseq at scale c0 and the edge vectors
  have hscale : ∀ k : ℕ, wseq l (lam * c0) θ k = (lam : ℂ) * wseq l c0 θ k := by
    intro k; unfold wseq; push_cast; ring
  have hU0c : conj U0 * U0 = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hU0]; simp
  have hrel : ∀ k : Fin M, wseq l c0 θ k = ((lam : ℂ)⁻¹ * conj U0) * zc (P.e k) := by
    intro k
    have h1 := hedge (k : ℕ)
    rw [Fin.cast_val_eq_self, hscale] at h1
    have hl0 : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam.ne'
    rw [h1]
    calc wseq l c0 θ k = ((lam : ℂ)⁻¹ * (lam : ℂ)) * (conj U0 * U0) * wseq l c0 θ k := by
          rw [inv_mul_cancel₀ hl0, hU0c]; ring
      _ = _ := by ring
  have hclose : ∑ k : Fin M, wseq l c0 θ k = 0 := by
    simp_rw [hrel]
    rw [← mul_sum, edges_sum_zero, mul_zero]
  have hArea : ∃ A' : ℚ, Sh (fun k : Fin M => wseq l c0 θ k) = (A' : ℝ) * Real.sqrt 3 := by
    refine ⟨A, ?_⟩
    have e1 : (fun k : Fin M => wseq l c0 θ k) = fun k => ((lam : ℂ)⁻¹ * conj U0) * zc (P.e k) := funext hrel
    rw [e1, Sh_scale]
    have e2 : Sh (fun k : Fin M => zc (P.e k)) = ∑ j : Fin M, ∑ k : Fin M, (if j < k then cross2 (P.e j) (P.e k) else 0) := by
      unfold Sh; simp only [cr_zc]
    have e3 : Complex.normSq ((lam : ℂ)⁻¹ * conj U0) = (lam ^ 2)⁻¹ := by
      rw [map_mul, map_inv₀, Complex.normSq_conj, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, hU0]
      simp [sq]
    rw [e2, harea, e3]
    field_simp
  have hang' : ∀ j, θ j = d j * α + e j * (π / 3) := fun j => hang (j : Fin M)
  have hθ0 : ∀ k, k < M → 0 < θ k ∧ θ k < π := by
    intro k hk
    have := polyAngle_bounds P (k : Fin M)
    exact this
  have hsum : ∑ k ∈ range M, θ k = ((M : ℝ) - 2) * π := by
    have h1 := poly_angle_sum P
    have h2 : ∑ i : Fin M, θ i = ∑ k ∈ range M, θ k := Fin.sum_univ_eq_sum_range θ M
    have h3 : ∑ i : Fin M, θ i = ∑ i : Fin M, P.angle i := by
      refine sum_congr rfl (fun i _ => ?_)
      simp only [hθdef, Fin.cast_val_eq_self]
    have h4 : (((M - 2 : ℕ)) : ℝ) = (M : ℝ) - 2 := by
      rw [Nat.cast_sub (by have := P.three_le; omega)]; norm_num
    rw [← h2, h3, h1, h4]
  have key := caseO_data (n := M) P.three_le p q K hp hK α hα hcos hsin θ d e hang' hθ0 hsum l
    (fun k => hm _) hclose hArea
  intro i
  have := key i i.2
  simpa [hddef] using this

#print axioms Erdos634.Draft.LaczFormal.CaseO.caseO_poly

end Erdos634.Draft.LaczFormal.CaseO
