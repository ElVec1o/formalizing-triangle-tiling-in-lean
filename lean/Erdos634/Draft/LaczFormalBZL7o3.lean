-- Draft/LaczFormalBZL7o3.lean -- Case O, field wiring: a subfield K of C closed under conjugation containing i, a ring hom sigma : K -> C that commutes with
-- complex conjugation and sends i to delta*i (delta = +-1; delta = 1 is the generic Galois conjugation sqrt D -> -sqrt D, delta = -1 is sigma' = kappa o tau of the
-- subcase D = 3 s^2), transports the shoelace sum:  sigma(Sh w) = delta * Sh (sigma w).  With sides w_k in K, sigma(w_k) = eps_k w_k and sigma(Sh w) = delta*Sh w
-- (sigma fixes the rational tile area, up to the sign delta) one gets Sh (signed eps w) = Sh w, hence (o2) all signs equal.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Thm 2.1 conjugation mechanism), Beeson-Zhang (arXiv 2604.01314).
import Erdos634.Draft.LaczFormalBZL7o2

open scoped BigOperators ComplexConjugate
open Finset Real

namespace Erdos634.Draft.LaczFormal.CaseO

variable {n : ℕ}

theorem cr_mul_eq (a b : ℂ) : 2 * Complex.I * ((cr a b : ℝ) : ℂ) = conj a * b - a * conj b := by
  apply Complex.ext <;> simp [cr] <;> ring

structure SigmaData where
  K : Subfield ℂ
  σ : K →+* ℂ
  hI : Complex.I ∈ K
  hconj : ∀ z ∈ K, conj z ∈ K
  hσconj : ∀ z : K, σ ⟨conj (z : ℂ), hconj z z.2⟩ = conj (σ z)
  δ : ℝ
  hδ : σ ⟨Complex.I, hI⟩ = (δ : ℂ) * Complex.I
  hδ1 : δ = 1 ∨ δ = -1

namespace SigmaData
variable (S : SigmaData)

theorem cr_mem {a b : ℂ} (ha : a ∈ S.K) (hb : b ∈ S.K) : ((cr a b : ℝ) : ℂ) ∈ S.K := by
  have h2I : (2 * Complex.I : ℂ) ∈ S.K := S.K.mul_mem (by simpa using S.K.add_mem S.K.one_mem S.K.one_mem) S.hI
  have hne : (2 * Complex.I : ℂ) ≠ 0 := by simp
  have : ((cr a b : ℝ) : ℂ) = (conj a * b - a * conj b) / (2 * Complex.I) := by
    rw [eq_div_iff hne, mul_comm, cr_mul_eq]
  rw [this]
  exact S.K.div_mem (S.K.sub_mem (S.K.mul_mem (S.hconj a ha) hb) (S.K.mul_mem ha (S.hconj b hb))) h2I

theorem δsq : S.δ * S.δ = 1 := by rcases S.hδ1 with h | h <;> rw [h] <;> norm_num

theorem σ_cr (a b : S.K) :
    S.σ ⟨((cr a b : ℝ) : ℂ), S.cr_mem a.2 b.2⟩ = (S.δ : ℂ) * ((cr (S.σ a) (S.σ b) : ℝ) : ℂ) := by
  have h2 : (2 : S.K) * ⟨Complex.I, S.hI⟩ * ⟨((cr a b : ℝ) : ℂ), S.cr_mem a.2 b.2⟩
      = ⟨conj (a : ℂ), S.hconj _ a.2⟩ * b - a * ⟨conj (b : ℂ), S.hconj _ b.2⟩ := by
    apply Subtype.ext
    simpa using cr_mul_eq a b
  have h3 := congrArg S.σ h2
  simp only [map_mul, map_sub, map_ofNat, S.hδ, S.hσconj] at h3
  have h4 := cr_mul_eq (S.σ a) (S.σ b)
  have h5 : (2 * Complex.I) * ((S.δ : ℂ) * S.σ ⟨((cr a b : ℝ) : ℂ), S.cr_mem a.2 b.2⟩)
      = (2 * Complex.I) * ((S.δ : ℂ) * ((S.δ : ℂ) * ((cr (S.σ a) (S.σ b) : ℝ) : ℂ))) := by
    have hd : (S.δ : ℂ) * (S.δ : ℂ) = 1 := by exact_mod_cast S.δsq
    calc _ = (2 : ℂ) * ((S.δ : ℂ) * Complex.I) * S.σ ⟨((cr a b : ℝ) : ℂ), S.cr_mem a.2 b.2⟩ := by ring
      _ = conj (S.σ a) * S.σ b - S.σ a * conj (S.σ b) := h3
      _ = _ := by rw [← h4]; linear_combination (-(2 * Complex.I * ((cr (S.σ a) (S.σ b) : ℝ) : ℂ))) * hd
  have h6 := mul_left_cancel₀ (by simp : (2 * Complex.I : ℂ) ≠ 0) h5
  have hd : (S.δ : ℂ) ≠ 0 := by rcases S.hδ1 with h | h <;> rw [h] <;> norm_num
  exact mul_left_cancel₀ hd h6

end SigmaData

/-- Transport of the shoelace sum. -/
theorem sigma_Sh (S : SigmaData) (w : Fin n → ℂ) (hw : ∀ k, w k ∈ S.K)
    (hShK : ((Sh w : ℝ) : ℂ) ∈ S.K) :
    S.σ ⟨((Sh w : ℝ) : ℂ), hShK⟩ = (S.δ : ℂ) * ((Sh (fun k => S.σ ⟨w k, hw k⟩) : ℝ) : ℂ) := by
  classical
  have hcoe : ((∑ j, ∑ k, if j < k then (⟨((cr (w j) (w k) : ℝ) : ℂ), S.cr_mem (hw j) (hw k)⟩ : S.K) else 0 : S.K) : ℂ)
      = ((Sh w : ℝ) : ℂ) := by
    simp [Sh, AddSubmonoidClass.coe_finset_sum, apply_ite]
  have e1 : (⟨((Sh w : ℝ) : ℂ), hShK⟩ : S.K) = ∑ j, ∑ k, if j < k then (⟨((cr (w j) (w k) : ℝ) : ℂ), S.cr_mem (hw j) (hw k)⟩ : S.K) else 0 :=
    Subtype.ext hcoe.symm
  rw [e1]
  simp only [map_sum, apply_ite S.σ, map_zero]
  have e2 : ∀ j k : Fin n, S.σ ⟨((cr (w j) (w k) : ℝ) : ℂ), S.cr_mem (hw j) (hw k)⟩
      = (S.δ : ℂ) * ((cr (S.σ ⟨w j, hw j⟩) (S.σ ⟨w k, hw k⟩) : ℝ) : ℂ) := fun j k => S.σ_cr ⟨w j, hw j⟩ ⟨w k, hw k⟩
  simp only [e2]
  simp [Sh, mul_sum, apply_ite]

/-- **Case O is empty (wiring form).**  If the sides `w_k = r_k e^{i phi_k}` (sorted, strict) lie in `K`, `sigma(w_k) = eps_k w_k`, both sign classes are closed,
`sigma` fixes the shoelace sum up to the sign `delta`, then one sign class is empty. -/
theorem caseO_sigma {r phi : Fin n → ℝ} {w : Fin n → ℂ} (S : SigmaData) (hS : Sorted r phi w) (ε : Fin n → Bool)
    (hP : ∑ k, (if ε k = true then w k else 0) = 0)
    (hN : ∑ k, (if ε k = false then w k else 0) = 0)
    (hexp : ∃ k, ε k = true) (hexn : ∃ k, ε k = false) (hnp : ∃ a b, tt w a b ≠ 0)
    (hw : ∀ k, w k ∈ S.K) (hShK : ((Sh w : ℝ) : ℂ) ∈ S.K)
    (hεσ : ∀ k, S.σ ⟨w k, hw k⟩ = signed ε w k)
    (harea : S.σ ⟨((Sh w : ℝ) : ℂ), hShK⟩ = (S.δ : ℂ) * ((Sh w : ℝ) : ℂ)) : False := by
  have h1 := sigma_Sh S w hw hShK
  have hf : (fun k => S.σ ⟨w k, hw k⟩) = signed ε w := funext hεσ
  rw [hf, harea] at h1
  have hd : (S.δ : ℂ) ≠ 0 := by rcases S.hδ1 with h | h <;> rw [h] <;> norm_num
  have h2 := mul_left_cancel₀ hd h1
  exact caseO_signs_equal hS ε hP hN hexp hexn hnp (by exact_mod_cast h2.symm)

/-! ### Non-vacuity of the sigma data and of the eigen-sign hypothesis (the unit square with eps = +,-,+,-).
`sigma` = complex conjugation on `K = ⊤`, `delta = -1`: it sends `1, i, -1, -i` to `eps_k w_k`.  (The area hypothesis `harea` is the one that FAILS here,
as it must: `conj_area_lt` / `wit_lt` show the conjugate shoelace sum is strictly smaller; this is exactly what `caseO_sigma` exploits.) -/

noncomputable def witS : SigmaData where
  K := ⊤
  σ := (starRingEnd ℂ).comp (Subfield.subtype ⊤)
  hI := Subfield.mem_top _
  hconj := fun z _ => Subfield.mem_top _
  hσconj := by intro z; simp
  δ := -1
  hδ := by simp
  hδ1 := Or.inr rfl

theorem wit_eps : ∀ k : Fin 4, witS.σ ⟨wsq k, Subfield.mem_top _⟩ = signed wε wsq k := by
  intro k
  show (starRingEnd ℂ) (wsq k) = signed wε wsq k
  fin_cases k <;> simp [signed, wε, wsq]

#print axioms Erdos634.Draft.LaczFormal.CaseO.caseO_sigma

end Erdos634.Draft.LaczFormal.CaseO
