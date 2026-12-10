import Mathlib
import Erdos634.Draft.Wk84BR
import Erdos634.Draft.Wk84Z

/-!
# Wk86A: closing tasks C3, C4, C7 of the audit internal notes (2026-11-28)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Michael Beeson and G. Roșu (arXiv 2607.23453, Lemmas 35, 40); Michael Beeson and Yan X Zhang (arXiv 2604.01314v1,
Lemmas 3.4, 3.5, Theorem 3.7); Laczkovich (DCG 48 (2012)); the 143-tiling certificate is the project's.

* C3 `r_l35_full`: the printed four lines of Lemma 35 TOGETHER with eq. (6) `N = j^2 (3k^2 - m^2)`, same `j`.
* C4 `r_l40_other_witness`: the hypotheses of the mirrored Lemma 40 clause are satisfiable (A and C of `BRPFD.hyps_witness`
  exchanged), and the conclusion is obtained there.
* C7 `z_witness_143`: one statement carrying the 143-tiling object, the hypotheses of `z_l34`, `z_l35`, `z_t37`, and their
  conclusions (replaces the role of `Wk84Z.witness_143`, whose TYPE records no tiling).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.BeesonMap24 Erdos634.Draft.LaczFormal Erdos634.Draft.LaczFormal.RG
  Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.BeesonMap25b Erdos634.Draft.Wk84Z EuclideanGeometry

namespace Erdos634.Draft.Wk86A

/-- **C3.** Beeson-Rosu Lemma 35, printed four lines and equation (6) with the SAME `j`. -/
theorem r_l35_full {N : ℕ} (hN : 0 < N) (D : CongruentDissection N) {k m : ℕ} (hm : 0 < m) (hmk : m < k)
    (hcop : Nat.Coprime m k) {a b c : ℝ} (ha : a = (k : ℝ) * m) (hb : b = (k : ℝ) ^ 2 - (m : ℝ) ^ 2) (hc : c = (k : ℝ) ^ 2)
    (hA : dist (D.model.pts 1) (D.model.pts 2) = a)
    (hB : dist (D.model.pts 0) (D.model.pts 2) = b)
    (hC : dist (D.model.pts 0) (D.model.pts 1) = c)
    (hiso : dist (D.target.pts 2) (D.target.pts 0) = dist (D.target.pts 1) (D.target.pts 2))
    (hbase : cornerAngle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) = mA D 1) :
    ∃ j : ℕ, 0 < j ∧ (N : ℤ) = (j : ℤ) ^ 2 * (3 * (k : ℤ) ^ 2 - (m : ℤ) ^ 2) ∧
      dist (D.target.pts 1) (D.target.pts 2) = (j : ℝ) * k * c ∧
      dist (D.target.pts 0) (D.target.pts 1) = (j : ℝ) * m * (b + 2 * c) ∧
      dist (D.target.pts 0) (D.target.pts 1) / dist (D.target.pts 1) (D.target.pts 2) = a * (b + 2 * c) / c ^ 2 ∧
      dist (D.target.pts 0) (D.target.pts 1) < 2 * dist (D.target.pts 1) (D.target.pts 2) := by
  subst ha hb hc
  obtain ⟨j, hj, h6, hX, hY, hlt⟩ := Erdos634.Draft.BRPFC.lemma35_unc hN D hm hmk hcop hA hB hC hiso hbase
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  refine ⟨j, hj, h6, by rw [hX]; ring, by rw [hY]; ring, ?_, hlt⟩
  rw [hX, hY, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- The hypotheses of `r_l35_full` hold on the kernel-checked 44-tiling (`BRPFC.lemma35_unc_applies_44`), and the conclusion is
obtained there. -/
theorem r_l35_full_applies_44 : ∃ (D : CongruentDissection Tiling44.tiles.length) (j : ℕ),
    (dist (D.model.pts 1) (D.model.pts 2) = ((2 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ∧
      dist (D.model.pts 0) (D.model.pts 2) = ((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2 ∧
      dist (D.model.pts 0) (D.model.pts 1) = ((2 : ℕ) : ℝ) ^ 2 ∧
      dist (D.target.pts 2) (D.target.pts 0) = dist (D.target.pts 1) (D.target.pts 2) ∧
      cornerAngle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) = mA D 1) ∧
    0 < j ∧ (Tiling44.tiles.length : ℤ) = (j : ℤ) ^ 2 * (3 * ((2 : ℕ) : ℤ) ^ 2 - ((1 : ℕ) : ℤ) ^ 2) ∧
    dist (D.target.pts 1) (D.target.pts 2) = (j : ℝ) * ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨D, hA, hB, hC, hiso, hbase⟩ := Erdos634.Draft.BRPFC.lemma35_unc_applies_44
  obtain ⟨j, hj, h6, hX, -⟩ := r_l35_full (by decide) D (k := 2) (m := 1) (by norm_num) (by norm_num)
    (by norm_num) rfl rfl rfl hA hB hC hiso hbase
  exact ⟨D, j, ⟨hA, hB, hC, hiso, hbase⟩, hj, h6, hX⟩

/-- **C4.** Witness for the mirrored clause `Wk84BR.r_l40_other`: every hypothesis holds (`k = 2`, `m = 1`, tile `(2,3,4)`,
`j = 2`; the points `A`, `C` of `BRPFD.hyps_witness` exchanged), and the conclusion is obtained. -/
theorem r_l40_other_witness : ∃ (A B C E : Plane) (α β γ : ℝ), 0 < α ∧ 0 < β ∧ 0 < γ ∧ α + β + γ = Real.pi ∧
    3 * α + 2 * β = Real.pi ∧
    (2 : ℝ) * Real.sin γ = 4 * Real.sin α ∧ (3 : ℝ) * Real.sin γ = 4 * Real.sin β ∧
    dist A B = (2 : ℝ) * ((2 : ℕ) : ℝ) * 4 ∧ dist C B = (2 : ℝ) * ((2 : ℕ) : ℝ) * 4 ∧
    ∠ A C B = β ∧ Sbtw ℝ C E A ∧ ∠ C B E = α ∧
    (dist C E = (2 : ℝ) * ((2 : ℕ) : ℝ) * 2 ∧ dist B E = (2 : ℝ) * ((2 : ℕ) : ℝ) * 3 ∧
      ∠ E B A = 2 * α ∧ ∠ E A B = β ∧ ∠ B E A = α + β ∧
      dist E A = (2 : ℝ) * ((1 : ℕ) : ℝ) * (3 + 4) ∧ dist C E + dist E A = dist C A ∧
      dist C A = (2 : ℝ) * ((1 : ℕ) : ℝ) * (3 + 2 * 4)) := by
  obtain ⟨A', B, C', E, α, β, γ, hα, hβ, hγ, hs, h3, la, lb, hAB, hCB, hang, hE, hABE⟩ :=
    Erdos634.Draft.BRPFD.hyps_witness
  have hAB' : dist C' B = (2 : ℝ) * ((2 : ℕ) : ℝ) * 4 := hCB
  have hCB' : dist A' B = (2 : ℝ) * ((2 : ℕ) : ℝ) * 4 := hAB
  refine ⟨C', B, A', E, α, β, γ, hα, hβ, hγ, hs, h3, la, lb, hAB', hCB', hang, hE, hABE, ?_⟩
  exact Erdos634.Draft.Wk84BR.r_l40_other (a := 2) (b := 3) (c := 4) (j := 2) (k := 2) (m := 1) hα hβ hγ hs h3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) la lb (by norm_num) hAB' hCB' hang hE hABE

/-- **C7.** The 143-tiling as a witness for Beeson-Zhang Lemma 3.4, Lemma 3.5 and Theorem 3.7: the statement records the tiling
object, all hypotheses, and the three conclusions. -/
theorem z_witness_143 : ∃ (D : CongruentDissection 143) (α : ℝ),
    D.model.TwoPiThreeData α (14 * 3) (14 * 5) (14 * 7) ∧ (¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) ∧
    ¬ CommAngles D.model ∧ NotSim D ∧
    (SideRel (14 * 7 : ℝ) (14 * 3) (14 * 5) ∨ (CondI D (14 * 7) ∧ CondII D α)) ∧
    (SideRel (14 * 3 : ℝ) (14 * 5) (14 * 7) ∧ SideRel (14 * 5 : ℝ) (14 * 3) (14 * 7)) ∧
    ((Comm (14 * 3 : ℝ) (14 * 5) ∧ Comm (14 * 3 : ℝ) (14 * 7)) ∨ (CondI D (14 * 7) ∧ CondII D α)) := by
  obtain ⟨D, α, τ, data, hnc, -, hNS, -⟩ := hyp_143
  have hα := notRat_of_notCommAngles data hnc
  exact ⟨D, α, data, hα, hnc, hNS, z_l34 D data hnc hNS, z_l35 D hα data hNS, z_t37 D data hnc hNS⟩

end Erdos634.Draft.Wk86A

#print axioms Erdos634.Draft.Wk86A.r_l35_full
#print axioms Erdos634.Draft.Wk86A.r_l35_full_applies_44
#print axioms Erdos634.Draft.Wk86A.r_l40_other_witness
#print axioms Erdos634.Draft.Wk86A.z_witness_143
