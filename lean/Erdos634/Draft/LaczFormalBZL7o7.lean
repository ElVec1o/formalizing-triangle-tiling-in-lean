-- Draft/LaczFormalBZL7o7.lean -- Case O, construction of sigma: for the tile (p, q, sqrt K), K = p^2 + q^2 + p q (law of cosines, gamma = 2 pi/3), K not a square:
-- a `SigmaR` with sqrt K / q in K, sigma(sqrt K/q) = -(sqrt K/q), sigma(sqrt 3) = delta sqrt 3 (delta = 1 if 3K is not a square: `exists_field_conj`;
-- delta = -1 if 3K is a square, i.e. c = s sqrt 3: sigma' = kappa o tau, `exists_field_conj3`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Thm 2.1), Beeson-Zhang (arXiv 2604.01314).
import Erdos634.Draft.LaczFormalBZL7o6
import Erdos634.Draft.QuadConj

open scoped BigOperators ComplexConjugate
open Finset Real

namespace Erdos634.Draft.LaczFormal.CaseO
namespace SigmaR

theorem σ_nat (S : SigmaR) (m : ℕ) (h : ((m : ℕ) : ℝ) ∈ S.K) : S.σ ⟨(m : ℝ), h⟩ = m := by
  have : (⟨(m : ℝ), h⟩ : S.K) = (m : S.K) := Subtype.ext (by simp)
  rw [this, map_natCast]

end SigmaR

theorem sigma_exists (q K : ℕ) (hq : 0 < q) (h1 : ¬ IsSquare K) :
    ∃ (S : SigmaR) (hcK : Real.sqrt K / q ∈ S.K) (hsK : Real.sqrt 3 ∈ S.K),
      S.σ ⟨Real.sqrt K / q, hcK⟩ = -(Real.sqrt K / q) ∧ S.σ ⟨Real.sqrt 3, hsK⟩ = S.δ * Real.sqrt 3 := by
  by_cases h3 : IsSquare (3 * K)
  · obtain ⟨F, ψ, h3F, e3⟩ := Erdos634.Draft.QuadConj.exists_field_conj3
    obtain ⟨m, hm⟩ := h3
    let S : SigmaR := ⟨F, ψ, -1, Or.inr rfl⟩
    have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hKm : Real.sqrt 3 * Real.sqrt K = m := by
      rw [← Real.sqrt_mul (by norm_num)]
      have : ((3 * K : ℕ) : ℝ) = (m : ℝ) * m := by exact_mod_cast hm
      push_cast at this
      rw [this, Real.sqrt_mul_self (by positivity)]
    have hcq : Real.sqrt K / q = (((m : ℚ) / (3 * q) : ℚ) : ℝ) * Real.sqrt 3 := by
      push_cast
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      field_simp
      linear_combination (-(Real.sqrt K)) * hs3 + Real.sqrt 3 * hKm * 0 + (-Real.sqrt 3) * hKm * (-1) + 0
    have hrK : (((m : ℚ) / (3 * q) : ℚ) : ℝ) ∈ F := SubfieldClass.ratCast_mem F _
    have hcK : Real.sqrt K / q ∈ F := by rw [hcq]; exact F.mul_mem hrK h3F
    refine ⟨S, hcK, h3F, ?_, by show ψ _ = -1 * Real.sqrt 3; rw [e3]; ring⟩
    have e1 : ψ ⟨Real.sqrt K / q, hcK⟩ = ψ ⟨(((m : ℚ) / (3 * q) : ℚ) : ℝ) * Real.sqrt 3, F.mul_mem hrK h3F⟩ :=
      SigmaR.σ_congr S hcq _ _
    rw [e1]
    have : ψ ⟨(((m : ℚ) / (3 * q) : ℚ) : ℝ) * Real.sqrt 3, F.mul_mem hrK h3F⟩ = (((m : ℚ) / (3 * q) : ℚ) : ℝ) * (-Real.sqrt 3) := by
      rw [SigmaR.σ_mul' S _ _ hrK h3F, SigmaR.σ_rat S _ hrK, e3]
    rw [this, hcq]; ring
  · obtain ⟨F, ψ, h3F, hKF, e3, eK⟩ := Erdos634.Draft.QuadConj.exists_field_conj K h1 h3
    let S : SigmaR := ⟨F, ψ, 1, Or.inl rfl⟩
    have hqF : (q : ℝ) ∈ F := natCast_mem F q
    have hcK : Real.sqrt K / q ∈ F := F.div_mem hKF hqF
    refine ⟨S, hcK, h3F, ?_, by rw [e3]; ring⟩
    rw [SigmaR.σ_div' S _ _ hKF hqF, eK, SigmaR.σ_nat S q hqF]
    ring

#print axioms Erdos634.Draft.LaczFormal.CaseO.sigma_exists

end Erdos634.Draft.LaczFormal.CaseO
