-- Draft/LaczFormalBZL7o8.lean -- Case O, DATA FORM of Theorem 10.1: all corner defects d_k are even.
-- Data: tile sides (a, b, c) = lambda (q, p, sqrt K), K = p^2 + q^2 + p q not a square (c not commensurable with a); alpha with cos alpha = (2 + rho)/(2 c0), sin alpha = rho sqrt3/(2 c0),
-- rho = q/p, c0 = sqrt K / p (side c normalised by b); polygon sides l_k c0 e^{i Phi_k} (corner angles theta_k = d_k alpha + e_k pi/3 in (0, pi), sum (n-2) pi), closed, shoelace sum
-- Sh = A sqrt 3 with A rational (= 2 * area / b^2 = N rho sqrt3 / 2).  Conclusion: every d_k (k < n) is even.  The geometric extraction from a `PolyTiling` is NOT in this file.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Thm 2.1), Beeson-Zhang (arXiv 2604.01314).
import Erdos634.Draft.LaczFormalBZL7o7

open scoped BigOperators ComplexConjugate
open Finset Real

namespace Erdos634.Draft.LaczFormal.CaseO

theorem caseO_data {n : ℕ} (hn : 3 ≤ n) (p q K : ℕ) (hp : 0 < p) (hK : ¬ IsSquare K)
    (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * π)
    (hcos : Real.cos α = (2 + ((q : ℚ) / p : ℚ)) / (2 * (Real.sqrt K / p)))
    (hsin : Real.sin α = (((q : ℚ) / p : ℚ) : ℝ) * Real.sqrt 3 / (2 * (Real.sqrt K / p)))
    (θ : ℕ → ℝ) (d e : ℕ → ℤ) (hθ : ∀ j, θ j = d j * α + e j * (π / 3))
    (hθ0 : ∀ k, k < n → 0 < θ k ∧ θ k < π) (hsum : ∑ k ∈ range n, θ k = (n - 2) * π)
    (l : ℕ → ℕ) (hl : ∀ k, 0 < l k)
    (hclose : ∑ k : Fin n, wseq l (Real.sqrt K / p) θ k = 0)
    (hArea : ∃ A : ℚ, Sh (fun k : Fin n => wseq l (Real.sqrt K / p) θ k) = (A : ℝ) * Real.sqrt 3) :
    ∀ k, k < n → Even (d k) := by
  obtain ⟨S, hcK, hsK, hσc, hσs⟩ := sigma_exists p K hp hK
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · exact absurd (h ▸ ⟨0, rfl⟩) hK
    · exact h
  have hc : 0 < Real.sqrt K / p := by
    have : (0 : ℝ) < Real.sqrt K := Real.sqrt_pos.2 (by exact_mod_cast hKpos)
    have : (0 : ℝ) < p := by exact_mod_cast hp
    positivity
  obtain ⟨hu, hu', htu⟩ := S.u_eig (ρ := (q : ℚ) / p) hcK hσc hc.ne' hsK hσs hcos hsin
  obtain ⟨hω, hω', htω⟩ := S.ω_eig rfl hsK hσs
  apply caseO_even hn S α hα θ d e hθ hθ0 hsum l hl hc hcK hσc hu hu' htu hω hω' htω hclose
  intro hSh
  obtain ⟨A, hA⟩ := hArea
  have hAK : (A : ℝ) ∈ S.K := SubfieldClass.ratCast_mem S.K A
  have e1 : S.σ ⟨Sh (fun k : Fin n => wseq l (Real.sqrt K / p) θ k), hSh⟩ = S.σ ⟨(A : ℝ) * Real.sqrt 3, S.K.mul_mem hAK hsK⟩ :=
    S.σ_congr hA _ _
  rw [e1, S.σ_mul' _ _ hAK hsK, S.σ_rat A hAK, hσs, hA]
  ring

#print axioms Erdos634.Draft.LaczFormal.CaseO.caseO_data

end Erdos634.Draft.LaczFormal.CaseO
