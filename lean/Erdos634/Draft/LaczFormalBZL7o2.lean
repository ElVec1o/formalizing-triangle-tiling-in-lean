-- Draft/LaczFormalBZL7o2.lean -- Case O, algebraic core, part 2: shoelace sign-change identity, the area contradiction, and a non-vacuity witness.
-- `Sh (signed eps w) = Sh w - 2 * Mmix eps w`; hence if the conjugate (sign-changed) side sequence has the same shoelace sum as the original,
-- and both closed sign classes are nonempty with the sides not all parallel, we get False (so all eps_k coincide).
-- Witness: the unit square (w = 1, i, -1, -i; eps = +,-,+,-) satisfies EVERY hypothesis; conclusion Mmix > 0 (conjugate area strictly smaller).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Thm 2.1), Beeson-Zhang (arXiv 2604.01314), Minkowski mixed area.
import Erdos634.Draft.LaczFormalBZL7o1

open scoped BigOperators
open Finset Real

namespace Erdos634.Draft.LaczFormal.CaseO

variable {n : ℕ}

/-- shoelace sum of a side sequence: sum over j<k of cross(v_j, v_k) (twice the area of a closed polygon). -/
def Sh (v : Fin n → ℂ) : ℝ := ∑ j, ∑ k, if j < k then cr (v j) (v k) else 0

/-- the sign-changed sides eps_k w_k (eps = +1 on S_+, -1 on S_-). -/
def signed (ε : Fin n → Bool) (w : Fin n → ℂ) (k : Fin n) : ℂ := if ε k = true then w k else - w k

theorem Sh_signed (ε : Fin n → Bool) (w : Fin n → ℂ) :
    Sh (signed ε w) = Sh w - 2 * Mmix ε w := by
  unfold Sh Mmix
  have pt : ∀ j k : Fin n, (if j < k then cr (signed ε w j) (signed ε w k) else 0)
      = (if j < k then cr (w j) (w k) else 0) - 2 * (if j < k ∧ ε j ≠ ε k then tt w j k else 0) := by
    intro j k
    unfold signed tt cr
    rcases hj : ε j <;> rcases hk : ε k <;> by_cases h : j < k <;> simp [hj, hk, h] <;> ring
  simp_rw [pt, sum_sub_distrib, ← mul_sum]

variable {r phi : Fin n → ℝ} {w : Fin n → ℂ}

/-- Case O: equal shoelace sums for the conjugate path force all signs equal. -/
theorem caseO_signs_equal (hS : Sorted r phi w) (ε : Fin n → Bool)
    (hP : ∑ k, (if ε k = true then w k else 0) = 0)
    (hN : ∑ k, (if ε k = false then w k else 0) = 0)
    (hexp : ∃ k, ε k = true) (hexn : ∃ k, ε k = false) (hnp : ∃ a b, tt w a b ≠ 0)
    (harea : Sh (signed ε w) = Sh w) : False := by
  have h1 := mixed_pos hS ε hP hN hexp hexn hnp
  have h2 := Sh_signed ε w
  linarith

/-- quantitative form: the conjugate shoelace sum is strictly smaller. -/
theorem conj_area_lt (hS : Sorted r phi w) (ε : Fin n → Bool)
    (hP : ∑ k, (if ε k = true then w k else 0) = 0)
    (hN : ∑ k, (if ε k = false then w k else 0) = 0)
    (hexp : ∃ k, ε k = true) (hexn : ∃ k, ε k = false) (hnp : ∃ a b, tt w a b ≠ 0) :
    Sh (signed ε w) < Sh w := by
  have h1 := mixed_pos hS ε hP hN hexp hexn hnp
  have h2 := Sh_signed ε w
  linarith

/-! ### Witness: the unit square. -/

noncomputable def wphi : Fin 4 → ℝ := ![0, π / 2, π, π / 2 + π]
noncomputable def wsq : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]
def wε : Fin 4 → Bool := ![true, false, true, false]
noncomputable def wr : Fin 4 → ℝ := fun _ => 1

theorem wit_sorted : Sorted wr wphi wsq := by
  refine ⟨fun _ => one_pos, ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k <;> simp [wr, wsq, wphi]
  · intro k; fin_cases k <;> simp [wr, wsq, wphi]
  · intro a b hab
    fin_cases a <;> fin_cases b <;> simp [wphi] at hab ⊢ <;> linarith [Real.pi_pos]
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [wphi] <;> linarith [Real.pi_pos]

theorem wit_P : ∑ k, (if wε k = true then wsq k else 0) = 0 := by
  simp [Fin.sum_univ_four, wε, wsq]

theorem wit_N : ∑ k, (if wε k = false then wsq k else 0) = 0 := by
  simp [Fin.sum_univ_four, wε, wsq]

theorem wit_pos : 0 < Mmix wε wsq := by
  apply mixed_pos wit_sorted wε wit_P wit_N ⟨0, by simp [wε]⟩ ⟨1, by simp [wε]⟩
  refine ⟨0, 1, ?_⟩
  simp [tt, cr, wsq]

theorem wit_lt : Sh (signed wε wsq) < Sh wsq := by
  have := Sh_signed wε wsq
  have := wit_pos
  linarith

#print axioms Erdos634.Draft.LaczFormal.CaseO.mixed_pos
#print axioms Erdos634.Draft.LaczFormal.CaseO.caseO_signs_equal
#print axioms Erdos634.Draft.LaczFormal.CaseO.wit_lt

end Erdos634.Draft.LaczFormal.CaseO
