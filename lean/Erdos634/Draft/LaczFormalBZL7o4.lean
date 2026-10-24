-- Draft/LaczFormalBZL7o4.lean -- Case O, REAL sigma wiring: Subfield KR of R, sigma : KR ->+* R, delta = +-1; the ring hom `trH` on the subring GS of C of numbers
-- with re, im in KR, trH(x + iy) = sigma x + i delta sigma y  (delta = 1: Galois conjugation sqrt D -> -sqrt D fixing i, sqrt 3; delta = -1: sigma' = kappa o tau).
-- Gives `caseO_sigmaR`: sides in GS, trH(w_k) = eps_k w_k, closed classes, sigma(Sh w) = delta Sh w  ==> False.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Thm 2.1), Beeson-Zhang (arXiv 2604.01314).
import Erdos634.Draft.LaczFormalBZL7o3

open scoped BigOperators ComplexConjugate
open Finset Real

namespace Erdos634.Draft.LaczFormal.CaseO

structure SigmaR where
  K : Subfield ℝ
  σ : K →+* ℝ
  δ : ℝ
  hδ1 : δ = 1 ∨ δ = -1

namespace SigmaR
variable (S : SigmaR)

theorem δsq : S.δ * S.δ = 1 := by rcases S.hδ1 with h | h <;> rw [h] <;> norm_num

def GS : Subring ℂ where
  carrier := {z | z.re ∈ S.K ∧ z.im ∈ S.K}
  mul_mem' := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · simp only [Complex.mul_re]; exact S.K.sub_mem (S.K.mul_mem ha.1 hb.1) (S.K.mul_mem ha.2 hb.2)
    · simp only [Complex.mul_im]; exact S.K.add_mem (S.K.mul_mem ha.1 hb.2) (S.K.mul_mem ha.2 hb.1)
  one_mem' := ⟨by simpa using S.K.one_mem, by simpa using S.K.zero_mem⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨by simpa using S.K.add_mem ha.1 hb.1, by simpa using S.K.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨by simpa using S.K.zero_mem, by simpa using S.K.zero_mem⟩
  neg_mem' := by
    intro a ha
    exact ⟨by simpa using S.K.neg_mem ha.1, by simpa using S.K.neg_mem ha.2⟩

theorem σ_add' (x y : ℝ) (hx : x ∈ S.K) (hy : y ∈ S.K) (hxy : x + y ∈ S.K) :
    S.σ ⟨x + y, hxy⟩ = S.σ ⟨x, hx⟩ + S.σ ⟨y, hy⟩ := by
  have : (⟨x + y, hxy⟩ : S.K) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
  rw [this, map_add]

theorem σ_mul' (x y : ℝ) (hx : x ∈ S.K) (hy : y ∈ S.K) (hxy : x * y ∈ S.K) :
    S.σ ⟨x * y, hxy⟩ = S.σ ⟨x, hx⟩ * S.σ ⟨y, hy⟩ := by
  have : (⟨x * y, hxy⟩ : S.K) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
  rw [this, map_mul]

theorem σ_sub' (x y : ℝ) (hx : x ∈ S.K) (hy : y ∈ S.K) (hxy : x - y ∈ S.K) :
    S.σ ⟨x - y, hxy⟩ = S.σ ⟨x, hx⟩ - S.σ ⟨y, hy⟩ := by
  have : (⟨x - y, hxy⟩ : S.K) = ⟨x, hx⟩ - ⟨y, hy⟩ := rfl
  rw [this, map_sub]

theorem σ_one (h : (1 : ℝ) ∈ S.K) : S.σ ⟨1, h⟩ = 1 := by
  have : (⟨1, h⟩ : S.K) = 1 := rfl
  rw [this, map_one]

theorem σ_zero (h : (0 : ℝ) ∈ S.K) : S.σ ⟨0, h⟩ = 0 := by
  have : (⟨0, h⟩ : S.K) = 0 := rfl
  rw [this, map_zero]

noncomputable def trH : S.GS →+* ℂ where
  toFun z := ⟨S.σ ⟨z.1.re, z.2.1⟩, S.δ * S.σ ⟨z.1.im, z.2.2⟩⟩
  map_one' := by
    apply Complex.ext
    · simp only [Complex.one_re]; exact S.σ_one _
    · simp only [Complex.one_im]; simp [S.σ_zero]
  map_mul' := by
    intro a b
    apply Complex.ext
    · simp only [Subring.coe_mul, Complex.mul_re]
      rw [S.σ_sub' _ _ (S.K.mul_mem a.2.1 b.2.1) (S.K.mul_mem a.2.2 b.2.2), S.σ_mul' _ _ a.2.1 b.2.1, S.σ_mul' _ _ a.2.2 b.2.2]
      linear_combination (S.σ ⟨b.1.im, b.2.2⟩ * S.σ ⟨a.1.im, a.2.2⟩) * S.δsq
    · simp only [Subring.coe_mul, Complex.mul_im]
      rw [S.σ_add' _ _ (S.K.mul_mem a.2.1 b.2.2) (S.K.mul_mem a.2.2 b.2.1), S.σ_mul' _ _ a.2.1 b.2.2, S.σ_mul' _ _ a.2.2 b.2.1]
      ring
  map_zero' := by
    apply Complex.ext
    · simp only [Subring.coe_zero, Complex.zero_re]; exact S.σ_zero _
    · simp [S.σ_zero]
  map_add' := by
    intro a b
    apply Complex.ext
    · simp only [Subring.coe_add, Complex.add_re]
      exact S.σ_add' _ _ a.2.1 b.2.1 _
    · simp only [Subring.coe_add, Complex.add_im]
      rw [S.σ_add' _ _ a.2.2 b.2.2]; ring

theorem cr_mem_K {a b : ℂ} (ha : a ∈ S.GS) (hb : b ∈ S.GS) : cr a b ∈ S.K :=
  S.K.sub_mem (S.K.mul_mem ha.1 hb.2) (S.K.mul_mem ha.2 hb.1)

theorem σ_cr {a b : ℂ} (ha : a ∈ S.GS) (hb : b ∈ S.GS) :
    S.σ ⟨cr a b, S.cr_mem_K ha hb⟩ = S.δ * cr (S.trH ⟨a, ha⟩) (S.trH ⟨b, hb⟩) := by
  unfold cr
  rw [S.σ_sub' _ _ (S.K.mul_mem ha.1 hb.2) (S.K.mul_mem ha.2 hb.1), S.σ_mul' _ _ ha.1 hb.2, S.σ_mul' _ _ ha.2 hb.1]
  simp only [trH, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  linear_combination (S.σ ⟨a.re, ha.1⟩ * S.σ ⟨b.im, hb.2⟩ - S.σ ⟨a.im, ha.2⟩ * S.σ ⟨b.re, hb.1⟩) * (-S.δsq)

end SigmaR

variable {n : ℕ}

theorem sigmaR_Sh (S : SigmaR) (w : Fin n → ℂ) (hw : ∀ k, w k ∈ S.GS) :
    ∃ h : Sh w ∈ S.K, S.σ ⟨Sh w, h⟩ = S.δ * Sh (fun k => S.trH ⟨w k, hw k⟩) := by
  classical
  have hmem : ∀ j k, cr (w j) (w k) ∈ S.K := fun j k => S.cr_mem_K (hw j) (hw k)
  let q : Fin n → Fin n → S.K := fun j k => if j < k then ⟨cr (w j) (w k), hmem j k⟩ else 0
  have hcoe : ((∑ j, ∑ k, q j k : S.K) : ℝ) = Sh w := by
    simp [q, Sh, apply_ite]
  have hmemS : Sh w ∈ S.K := by rw [← hcoe]; exact (∑ j, ∑ k, q j k).2
  refine ⟨hmemS, ?_⟩
  have e1 : (⟨Sh w, hmemS⟩ : S.K) = ∑ j, ∑ k, q j k := Subtype.ext hcoe.symm
  rw [e1]
  simp only [map_sum]
  have e2 : ∀ j k, S.σ (q j k) = if j < k then S.δ * cr (S.trH ⟨w j, hw j⟩) (S.trH ⟨w k, hw k⟩) else 0 := by
    intro j k
    by_cases h : j < k
    · simp only [q, if_pos h]; exact S.σ_cr (hw j) (hw k)
    · simp only [q, if_neg h, map_zero]
  simp only [e2]
  simp [Sh, mul_sum, apply_ite]

/-- **Case O is empty (real-sigma wiring form).** -/
theorem caseO_sigmaR {r phi : Fin n → ℝ} {w : Fin n → ℂ} (S : SigmaR) (hS : Sorted r phi w) (ε : Fin n → Bool)
    (hP : ∑ k, (if ε k = true then w k else 0) = 0)
    (hN : ∑ k, (if ε k = false then w k else 0) = 0)
    (hexp : ∃ k, ε k = true) (hexn : ∃ k, ε k = false) (hnp : ∃ a b, tt w a b ≠ 0)
    (hw : ∀ k, w k ∈ S.GS)
    (hεσ : ∀ k, S.trH ⟨w k, hw k⟩ = signed ε w k)
    (harea : ∀ h : Sh w ∈ S.K, S.σ ⟨Sh w, h⟩ = S.δ * Sh w) : False := by
  obtain ⟨h, e⟩ := sigmaR_Sh S w hw
  have hf : (fun k => S.trH ⟨w k, hw k⟩) = signed ε w := funext hεσ
  rw [hf, harea h] at e
  have hd : S.δ ≠ 0 := by rcases S.hδ1 with h | h <;> rw [h] <;> norm_num
  exact caseO_signs_equal hS ε hP hN hexp hexn hnp (mul_left_cancel₀ hd e).symm

#print axioms Erdos634.Draft.LaczFormal.CaseO.caseO_sigmaR

end Erdos634.Draft.LaczFormal.CaseO
