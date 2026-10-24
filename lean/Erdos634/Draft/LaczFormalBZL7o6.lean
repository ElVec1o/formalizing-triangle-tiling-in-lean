-- Draft/LaczFormalBZL7o6.lean -- Case O, sigma data for the tile (rho, 1, c0), c0^2 = 1 + rho + rho^2: eigen-property of u = e^{i alpha}, omega = e^{i pi/3} under trH.
-- Inputs: sqrt 3, c0 in K, sigma c0 = -c0, sigma sqrt3 = delta sqrt3, cos alpha = (2 + rho)/(2 c0), sin alpha = rho sqrt3/(2 c0).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Thm 2.1), Beeson-Zhang (arXiv 2604.01314).
import Erdos634.Draft.LaczFormalBZL7o5

open scoped BigOperators ComplexConjugate
open Finset Real Complex

namespace Erdos634.Draft.LaczFormal.CaseO
namespace SigmaR
variable (S : SigmaR)

theorem σ_div' (x y : ℝ) (hx : x ∈ S.K) (hy : y ∈ S.K) (hxy : x / y ∈ S.K) :
    S.σ ⟨x / y, hxy⟩ = S.σ ⟨x, hx⟩ / S.σ ⟨y, hy⟩ := by
  have : (⟨x / y, hxy⟩ : S.K) = ⟨x, hx⟩ / ⟨y, hy⟩ := rfl
  rw [this, map_div₀]

theorem σ_congr {x y : ℝ} (h : x = y) (hx : x ∈ S.K) (hy : y ∈ S.K) : S.σ ⟨x, hx⟩ = S.σ ⟨y, hy⟩ := by
  subst h; rfl

theorem σ_rat (q : ℚ) (h : ((q : ℚ) : ℝ) ∈ S.K) : S.σ ⟨(q : ℝ), h⟩ = q := by
  have : (⟨(q : ℝ), h⟩ : S.K) = (q : S.K) := Subtype.ext (by simp)
  rw [this, map_ratCast]

/-- `u = e^{i alpha}`: trH u = -u. -/
theorem u_eig {ρ : ℚ} {c0 s3 α : ℝ} (hcK : c0 ∈ S.K) (hσc : S.σ ⟨c0, hcK⟩ = -c0) (hc0 : c0 ≠ 0)
    (hsK : s3 ∈ S.K) (hσs : S.σ ⟨s3, hsK⟩ = S.δ * s3)
    (hcos : Real.cos α = (2 + (ρ : ℝ)) / (2 * c0)) (hsin : Real.sin α = (ρ : ℝ) * s3 / (2 * c0)) :
    ∃ (hu : uu α ∈ S.GS) (hu' : conj (uu α) ∈ S.GS), S.trH ⟨uu α, hu⟩ = ((-1 : ℝ) : ℂ) * uu α := by
  have h2 : (2 : ℝ) ∈ S.K := by simpa using natCast_mem S.K 2
  have hρ : (ρ : ℝ) ∈ S.K := SubfieldClass.ratCast_mem S.K ρ
  have hcosK : Real.cos α ∈ S.K := by
    rw [hcos]; exact S.K.div_mem (S.K.add_mem h2 hρ) (S.K.mul_mem h2 hcK)
  have hsinK : Real.sin α ∈ S.K := by
    rw [hsin]; exact S.K.div_mem (S.K.mul_mem hρ hsK) (S.K.mul_mem h2 hcK)
  have hre : (uu α).re = Real.cos α := by simp [uu, Complex.exp_ofReal_mul_I_re]
  have him : (uu α).im = Real.sin α := by simp [uu, Complex.exp_ofReal_mul_I_im]
  have hu : uu α ∈ S.GS := ⟨by rw [hre]; exact hcosK, by rw [him]; exact hsinK⟩
  have hu' : conj (uu α) ∈ S.GS := ⟨by simpa [hre] using hcosK, by simpa [him] using S.K.neg_mem hsinK⟩
  refine ⟨hu, hu', ?_⟩
  have h2σ : S.σ ⟨(2 : ℝ), h2⟩ = 2 := by
    have h' : ((2 : ℚ) : ℝ) ∈ S.K := by simpa using h2
    rw [S.σ_congr (show (2 : ℝ) = ((2 : ℚ) : ℝ) by norm_num) h2 h', S.σ_rat]; norm_num
  have hρσ : S.σ ⟨(ρ : ℝ), hρ⟩ = ρ := S.σ_rat ρ hρ
  have hd := S.δsq
  have hc2 : (2 : ℝ) * c0 ∈ S.K := S.K.mul_mem h2 hcK
  have hσ2c : S.σ ⟨2 * c0, hc2⟩ = -(2 * c0) := by
    rw [S.σ_mul' _ _ h2 hcK, h2σ, hσc]; ring
  have hσcos : S.σ ⟨Real.cos α, hcosK⟩ = -Real.cos α := by
    have e1 : S.σ ⟨Real.cos α, hcosK⟩ = S.σ ⟨(2 + (ρ : ℝ)) / (2 * c0), by rw [← hcos]; exact hcosK⟩ := S.σ_congr hcos _ _
    rw [e1, S.σ_div' _ _ (S.K.add_mem h2 hρ) hc2, S.σ_add' _ _ h2 hρ, h2σ, hρσ, hσ2c, hcos]
    field_simp
  have hσsin : S.σ ⟨Real.sin α, hsinK⟩ = -(S.δ * Real.sin α) := by
    have e1 : S.σ ⟨Real.sin α, hsinK⟩ = S.σ ⟨(ρ : ℝ) * s3 / (2 * c0), by rw [← hsin]; exact hsinK⟩ := S.σ_congr hsin _ _
    rw [e1, S.σ_div' _ _ (S.K.mul_mem hρ hsK) hc2, S.σ_mul' _ _ hρ hsK, hρσ, hσs, hσ2c, hsin]
    field_simp
  apply Complex.ext
  · simp only [trH, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [S.σ_congr hre _ hcosK, hσcos, hre]; ring
  · simp only [trH, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [S.σ_congr him _ hsinK, hσsin, him]
    linear_combination (-(Real.sin α)) * hd

/-- `omega = e^{i pi/3}` is fixed by trH. -/
theorem ω_eig {s3 : ℝ} (hs3 : s3 = Real.sqrt 3) (hsK : s3 ∈ S.K) (hσs : S.σ ⟨s3, hsK⟩ = S.δ * s3) :
    ∃ (hω : uu (π / 3) ∈ S.GS) (hω' : conj (uu (π / 3)) ∈ S.GS), S.trH ⟨uu (π / 3), hω⟩ = ((1 : ℝ) : ℂ) * uu (π / 3) := by
  have h2 : (2 : ℝ) ∈ S.K := by simpa using natCast_mem S.K 2
  have hcosK : Real.cos (π / 3) ∈ S.K := by
    rw [Real.cos_pi_div_three]; exact S.K.div_mem S.K.one_mem h2
  have hsinK : Real.sin (π / 3) ∈ S.K := by
    rw [Real.sin_pi_div_three, ← hs3]; exact S.K.div_mem hsK h2
  have hre : (uu (π / 3)).re = Real.cos (π / 3) := by unfold uu; exact Complex.exp_ofReal_mul_I_re _
  have him : (uu (π / 3)).im = Real.sin (π / 3) := by unfold uu; exact Complex.exp_ofReal_mul_I_im _
  have hu : uu (π / 3) ∈ S.GS := ⟨by rw [hre]; exact hcosK, by rw [him]; exact hsinK⟩
  have hu' : conj (uu (π / 3)) ∈ S.GS := ⟨by simpa [hre] using hcosK, by simpa [him] using S.K.neg_mem hsinK⟩
  refine ⟨hu, hu', ?_⟩
  have h2σ : S.σ ⟨(2 : ℝ), h2⟩ = 2 := by
    have h' : ((2 : ℚ) : ℝ) ∈ S.K := by simpa using h2
    rw [S.σ_congr (show (2 : ℝ) = ((2 : ℚ) : ℝ) by norm_num) h2 h', S.σ_rat]; norm_num
  have hσcos : S.σ ⟨Real.cos (π / 3), hcosK⟩ = Real.cos (π / 3) := by
    have e1 : S.σ ⟨Real.cos (π / 3), hcosK⟩ = S.σ ⟨1 / 2, by rw [← Real.cos_pi_div_three]; exact hcosK⟩ := S.σ_congr Real.cos_pi_div_three _ _
    rw [e1, S.σ_div' _ _ S.K.one_mem h2, S.σ_one, h2σ, Real.cos_pi_div_three]
  have hσsin : S.σ ⟨Real.sin (π / 3), hsinK⟩ = S.δ * Real.sin (π / 3) := by
    have e1 : S.σ ⟨Real.sin (π / 3), hsinK⟩ = S.σ ⟨s3 / 2, by rw [hs3, ← Real.sin_pi_div_three]; exact hsinK⟩ := by
      apply S.σ_congr; rw [Real.sin_pi_div_three, hs3]
    rw [e1, S.σ_div' _ _ hsK h2, hσs, h2σ, Real.sin_pi_div_three, hs3]; ring
  have hd := S.δsq
  apply Complex.ext
  · simp only [trH, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [S.σ_congr hre _ hcosK, hσcos, hre]; ring
  · simp only [trH, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [S.σ_congr him _ hsinK, hσsin, him]
    linear_combination (Real.sin (π / 3)) * hd

end SigmaR
end Erdos634.Draft.LaczFormal.CaseO
