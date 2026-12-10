import Mathlib
import Erdos634.Draft.LaczFormal4x
import Erdos634.Draft.LaczDCG19L1013A

/-!
# LaczWrap 6: DCG 19 (1998), Lemma 9 with the condition (i) exactly as printed (2026-11-21)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Laczkovich (DCG 19 (1998), Lemma 9), Beeson, Beeson-Zhang.  One-line corollary of `LaczFormal4.lemma9` (which is proved for
the weaker (i') of the printed proof) via `PrintedMSys.toMSys` (statement-match read READ_LACZ_DCG19-Lem9_2026-11-21.md).

`S9exact n a` : the triples `(x,y,z)` of the printed Lemma 9, with (i) `p_i x + q_i y + r_i z = a_i` exactly (`PrintedMSys`).
`lemma9_exact_i` : finite, and `ncard <= (144 * 121^4 + 2101^4) * n^6` (the absolute constant `c` of the print, made explicit).
Non-vacuity: `S1printed` is a `PrintedMSys 2 a2 vthird` (n = 2, a = (1/3, 2/3): hypotheses hold by `lemma9_witness`), so
`vthird ∈ S9exact 2 a2`.
-/

namespace Erdos634.Draft.LaczWrapL9

open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4.DCG19L1013

/-- The set of triples of Lemma 9 with (i) exactly as printed. -/
def S9exact (n : ℕ) (a : Fin n → ℝ) : Set (Fin 3 → ℝ) :=
  {v | (∀ l, 0 < v l) ∧ v 0 + v 1 + v 2 = 1 ∧ Nonempty (PrintedMSys n a v)}

theorem S9exact_subset (n : ℕ) (a : Fin n → ℝ) : S9exact n a ⊆ S9 n a := by
  rintro v ⟨h1, h2, ⟨S⟩⟩
  exact ⟨h1, h2, ⟨S.toMSys⟩⟩

/-- **DCG 19 (1998), Lemma 9, as printed** (condition (i) exact). -/
theorem lemma9_exact_i {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (haC : ∀ i, 0 < a i ∧ a i < 2 ∧ a i ≠ 1)
    (hsumA : ∑ i, a i < n) :
    (S9exact n a).Finite ∧ (S9exact n a).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * n ^ 6 := by
  obtain ⟨hf, hc⟩ := lemma9 hn a haC hsumA
  exact ⟨hf.subset (S9exact_subset n a), (Set.ncard_le_ncard (S9exact_subset n a) hf).trans hc⟩

/-- a system of the exact printed form for `n = 2`, `a = (1/3, 2/3)`, `x = y = z = 1/3`. -/
noncomputable def S1printed : PrintedMSys 2 a2 vthird where
  cc := S1.cc
  rows := S1.rows
  hc := by
    intro i
    fin_cases i
    · simp [S1, a2, vthird, Fin.sum_univ_three]
    · simp [S1, a2, vthird, Fin.sum_univ_three]; norm_num
  hrows := S1.hrows
  hcol := S1.hcol
  hiv := S1.hiv

/-- non-vacuity: hypotheses of `lemma9_exact_i` hold at `n = 2`, `a2`, and the exact set is non-empty. -/
theorem lemma9_exact_witness : (0 < 2) ∧ (∀ i, 0 < a2 i ∧ a2 i < 2 ∧ a2 i ≠ 1) ∧ ∑ i, a2 i < (2 : ℕ) ∧ vthird ∈ S9exact 2 a2 := by
  obtain ⟨h1, h2, h3⟩ := lemma9_witness
  refine ⟨by norm_num, h1, h2, ?_, ?_, ⟨S1printed⟩⟩
  · intro l; simp [vthird]
  · simp [vthird]; norm_num

end Erdos634.Draft.LaczWrapL9

#print axioms Erdos634.Draft.LaczWrapL9.lemma9_exact_i
#print axioms Erdos634.Draft.LaczWrapL9.lemma9_exact_witness
