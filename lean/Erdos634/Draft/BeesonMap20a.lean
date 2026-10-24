import Erdos634.Draft.BeesonIso2a
import Erdos634.Draft.BeesonIso2c
import Erdos634.Draft.BeesonIsoT1211

/-!
# Beeson map, batch 20a: hypothesis-vacuity audit for I-L12.3, I-L12.4, I-L12.8, I-T12.11

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Sect. 12: Lemmas 12.3, 12.4, 12.8, Thm 12.5, 12.11),
Roșu, Zhang, Herdt (the `N = m^2 a (b+2a)` family), Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

RESULT (earlier row notes said "no such tiling known"; that was WRONG).  The hypotheses of `beeson_l12_3`, `beeson_l12_4`,
`beeson_l12_8_geo` and of `beeson_12_11` (apart from `N = 37`) are SATISFIABLE: the certified 2673-tiling
(`G3CIsoControl.D`, `2673 = 9^2 * 3 * (5 + 6)`) of the isosceles target with base angles `beta` by the `2 pi/3` tile (3,5,7)
satisfies every one, with `beta` irrational (`IrrPi`).  So these theorems are not vacuous.  Only the conclusion of 12.11 is
specific to `N = 37`, where no tiling exists.
-/

namespace Erdos634.BeesonMap20a

open Erdos634.Geometry Erdos634.Draft.G3CIsoControl Erdos634.Draft.TheoremPConditional

/-- Common witness: all hypotheses of Lemmas 12.3, 12.4, 12.8 and Thm 12.11 (minus `N = 37`) hold on the 2673-tiling. -/
theorem iso_hyps_witness :
    ∃ (N : ℕ) (D : CongruentDissection N) (α a b c : ℝ),
      (¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) ∧ D.model.TwoPiThreeData α a b c ∧
      D.target.angleAt 0 = α ∧ D.target.angleAt 1 = α ∧ N ≠ 37 := by
  obtain ⟨h1, h2, h3, h4⟩ := Erdos634.Draft.BeesonIsoT1211.witness_hyps
  exact ⟨_, D, β, _, _, _, h1, h2, h3, h4, by rw [Erdos634.Draft.G3CIso2673.cert_len]; norm_num⟩

/-- Lemma 12.3 applied to the witness (hypotheses discharged, no assumptions). -/
theorem l12_3_on_witness : ∃ j p q : ℕ, 0 < j ∧ (j : ℝ) * (1890 * 7) = p * (1890 * 5) + q * (1890 * 3) := by
  obtain ⟨h1, h2, h3, h4⟩ := Erdos634.Draft.BeesonIsoT1211.witness_hyps
  exact Erdos634.Draft.BeesonIso2a.beeson_l12_3 D h1 h2 h3 h4

/-- Lemma 12.4 applied to the witness. -/
theorem l12_4_on_witness : ∃ j p q : ℕ, 0 < j ∧ 0 < p ∧ (j : ℝ) * (1890 * 5) = p * (1890 * 3) + q * (1890 * 7) := by
  obtain ⟨h1, h2, h3, h4⟩ := Erdos634.Draft.BeesonIsoT1211.witness_hyps
  exact Erdos634.Draft.BeesonIso2a.beeson_l12_4 D h1 h2 h3 h4

/-- Lemma 12.8 (geometric form) applied to the witness, N = 2673. -/
theorem l12_8_on_witness :
    ((1890 * 7 : ℝ)) ^ 2 = (1890 * 5) ^ 2 + (1890 * 3) ^ 2 + (1890 * 5) * (1890 * 3) ∧
    D.target.oppLen 1 = D.target.oppLen 0 ∧
    D.target.oppLen 0 ^ 2 * (2 * (1890 * 3) + (1890 * 5)) = (2673 : ℝ) * (1890 * 3) * (1890 * 7) ^ 2 ∧
    D.target.oppLen 0 * D.target.oppLen 2 = (2673 : ℝ) * (1890 * 3) * (1890 * 7) := by
  obtain ⟨h1, h2, h3, h4⟩ := Erdos634.Draft.BeesonIsoT1211.witness_hyps
  have := Erdos634.Draft.BeesonIso2c.beeson_l12_8_geo D h2 h3 h4
  simpa [Erdos634.Draft.G3CIso2673.cert_len] using this

end Erdos634.BeesonMap20a

#print axioms Erdos634.BeesonMap20a.iso_hyps_witness
#print axioms Erdos634.BeesonMap20a.l12_3_on_witness
#print axioms Erdos634.BeesonMap20a.l12_4_on_witness
#print axioms Erdos634.BeesonMap20a.l12_8_on_witness
