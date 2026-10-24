-- Draft/LaczFormalVX1.lean -- WITNESS (no vacuity) for Laczkovich DCG 19 (1998) Lemma 10: `LaczFormal32.lemma10_min` applied to a real `Good` system.
--   x = y = z = 1/3; corners k : Fin 3, C = univ, a_k = 1/3 (0 < a < 2, a /= 1, sum a = 1 < 3 = |C|); rows (P,Q,R) = (1,0,0),(0,1,0),(0,0,1): every row has a zero entry (hmin),
--   P x + Q y + R z = 1/3 = a_k (hcC, left branch), column sums all 1, irregular (all three iv). Conclusion D_ij /= 0 is also computed directly for rows 0,1.
--   Stays vacuous / not exercised: the off-corner branch (hcO, C /= univ: the set of off-C rows is empty), the `c = a - 1` branch, and a_k > 1 (all a_k < 1 here).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998) Lemma 10), Beeson-Zhang.
import Erdos634.Draft.LaczFormal32b

open scoped BigOperators
namespace Erdos634.Draft.LaczFormal32.VX1

def PP : Fin 3 → ℕ := ![1, 0, 0]
def QQ : Fin 3 → ℕ := ![0, 1, 0]
def RR : Fin 3 → ℕ := ![0, 0, 1]
noncomputable def aa : Fin 3 → ℝ := fun _ => 1 / 3

theorem good : Good (Finset.univ : Finset (Fin 3)) aa (1/3) (1/3) (1/3) PP QQ RR aa where
  hE := by intro k; fin_cases k <;> simp [PP, QQ, RR, aa]
  hcC := by intro k _; exact Or.inl rfl
  hcO := by intro k hk; exact absurd (Finset.mem_univ k) hk
  s1 := by simp [Fin.sum_univ_three, PP, QQ]
  s2 := by simp [Fin.sum_univ_three, QQ, RR]
  iv1 := ⟨0, by simp [PP, QQ]⟩
  iv2 := ⟨0, by simp [PP, RR]⟩
  iv3 := ⟨1, by simp [QQ, RR]⟩

theorem hyp_aC : ∀ k ∈ (Finset.univ : Finset (Fin 3)), 0 < aa k ∧ aa k < 2 ∧ aa k ≠ 1 := by
  intro k _; simp only [aa]; refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem hyp_sum : ∑ k ∈ (Finset.univ : Finset (Fin 3)), aa k < (Finset.univ : Finset (Fin 3)).card := by
  simp [aa]

theorem hyp_min : ∀ k, PP k = 0 ∨ QQ k = 0 ∨ RR k = 0 := by
  intro k; fin_cases k <;> simp [PP, QQ, RR]

theorem lemma10_witness : ∃ i j, LaczFormal.detD (PP i) (QQ i) (RR i) (PP j) (QQ j) (RR j) ≠ 0 :=
  lemma10_min (by norm_num) (by norm_num) (by norm_num) (by norm_num) hyp_aC hyp_sum good hyp_min

/-- direct computation: the conclusion is exhibited, not just inferred. -/
theorem lemma10_witness_direct : LaczFormal.detD (PP 0) (QQ 0) (RR 0) (PP 1) (QQ 1) (RR 1) ≠ 0 := by
  simp [LaczFormal.detD, PP, QQ, RR]

end Erdos634.Draft.LaczFormal32.VX1
#print axioms Erdos634.Draft.LaczFormal32.VX1.good
#print axioms Erdos634.Draft.LaczFormal32.VX1.lemma10_witness
#print axioms Erdos634.Draft.LaczFormal32.VX1.lemma10_witness_direct
