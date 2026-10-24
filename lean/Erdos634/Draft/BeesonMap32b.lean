import Erdos634.Draft.BeesonFan4L21Wit
import Erdos634.Draft.BeesonRowL37
import Erdos634.Draft.LaczFormal51Lemma1
import Erdos634.BADFinal

/-!
# Beeson map, batch 32b (an earlier work stream): printed Theorem 3 from the printed hypotheses; printed Lemma 37 in one statement

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 17, Theorem 3; Lemma 37 with the idea attributed to
N. Elkies and W. Jagy), Beeson-Zhang, Beeson-Rosu, Laczkovich (Lemma 1 input), Paliy.  Formalization debt, not progress on the /goal.

* `theorem3_printed`: the printed hypotheses of Section 5 only: `T` has angles `alpha, beta, 2 alpha + beta` opposite `a, b, c`
  (`ThreeAlphaData`, any vertex order of the model), `3 alpha + 2 beta = pi`, `ABC` tiled by `N` copies, `ABC` NOT similar to `T`
  (`not Triple3`).  The irrationality of `delta / pi` (printed Lemma 17) is DERIVED (`lemma1_unconditional` + `inj_of_irr`), not
  assumed.  Conclusion: a direction code and integers `M1, M2`, `|Mi| <= N`, `Mi = N (2)`,
  `Phi1(dABC) = M1 (a+b+c)`, `Phi2(dABC) = M2 (a-b-c)`.
* `lemma37_printed_repaired`: printed Lemma 37 (`N = s^2 q`, every prime of `q` is 2 or +-1 mod 8, then `N + M^2 = 2 K^2` with
  `0 < M < K`) with the exceptions the printed statement omits (`N` a square or twice a square; see `BeesonRowL37` PRINT NOTES).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonMap29a Erdos634.BeesonH1

namespace Erdos634.Draft.BeesonMap32b

theorem theorem3_printed {N : ℕ} (D : CongruentDissection N) {α β a b c : ℝ}
    (hrel : 3 * α + 2 * β = Real.pi) (h : D.model.ThreeAlphaData α β a b c)
    (hns : ¬ Erdos634.BeesonColoring.Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β)) :
    ∃ c' : DirCode, ∃ M1 M2 : ℤ, |M1| ≤ N ∧ |M2| ≤ N ∧ (2 : ℤ) ∣ M1 - N ∧ (2 : ℤ) ∣ M2 - N ∧
      D.target.flux c'.Phi1 = M1 * (a + b + c) ∧ D.target.flux c'.Phi2 = M2 * (a - b - c) := by
  have hα := lemma1_unconditional D hrel h hns
  obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
  have m0 : mA (D.relabelModel σ) 0 = α := by
    show (Erdos634.NormalPosition.relabelTri D.model σ).angleAt 0 = α
    rw [Erdos634.BADL2.relabel_ang]; exact h0
  have m1 : mA (D.relabelModel σ) 1 = β := by
    show (Erdos634.NormalPosition.relabelTri D.model σ).angleAt 1 = β
    rw [Erdos634.BADL2.relabel_ang]; exact h1
  have p0 : (D.relabelModel σ).model.oppLen 0 = a := by
    show (Erdos634.NormalPosition.relabelTri D.model σ).oppLen 0 = a
    rw [Erdos634.BADL2.relabel_opp]; exact o0
  have p1 : (D.relabelModel σ).model.oppLen 1 = b := by
    show (Erdos634.NormalPosition.relabelTri D.model σ).oppLen 1 = b
    rw [Erdos634.BADL2.relabel_opp]; exact o1
  have p2 : (D.relabelModel σ).model.oppLen 2 = c := by
    show (Erdos634.NormalPosition.relabelTri D.model σ).oppLen 2 = c
    rw [Erdos634.BADL2.relabel_opp]; exact o2
  have hirr : ¬ ∃ r : ℚ, mA (D.relabelModel σ) 0 = (r : ℝ) * Real.pi := by rw [m0]; exact hα
  have hr' : 3 * mA (D.relabelModel σ) 0 + 2 * mA (D.relabelModel σ) 1 = Real.pi := by rw [m0, m1]; exact hrel
  obtain ⟨c', M1, M2, a1, a2, a3, a4, e1, e2⟩ :=
    Erdos634.BeesonFan4.theorem3_free (D.relabelModel σ) hr' rfl rfl rfl (Erdos634.BeesonFan4.inj_of_irr hr' rfl hirr)
  refine ⟨c', M1, M2, a1, a2, a3, a4, ?_, ?_⟩
  · have : (D.relabelModel σ).target = D.target := rfl
    rw [← this, e1, p0, p1, p2]
  · have : (D.relabelModel σ).target = D.target := rfl
    rw [← this, e2, p0, p1, p2]

theorem lemma37_printed_repaired (N s q : ℕ) (hq : 0 < q) (hN : N = s ^ 2 * q)
    (hall : ∀ p : ℕ, p.Prime → p ∣ q → p = 2 ∨ p % 8 = 1 ∨ p % 8 = 7)
    (hsq : ¬ ∃ t : ℕ, N = t ^ 2) (h2sq : ¬ ∃ t : ℕ, N = 2 * t ^ 2) :
    ∃ M K : ℕ, 0 < M ∧ M < K ∧ N + M ^ 2 = 2 * K ^ 2 := by
  have hNpos : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · exact absurd ⟨0, by simp [h0]⟩ hsq
    · exact h0
  exact Erdos634.BeesonRow.lemma37_pos N hNpos (Erdos634.BeesonRow.lemma37_exists N s q hq hN hall) hsq h2sq

end Erdos634.Draft.BeesonMap32b

#print axioms Erdos634.Draft.BeesonMap32b.theorem3_printed
#print axioms Erdos634.Draft.BeesonMap32b.lemma37_printed_repaired
