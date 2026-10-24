import Erdos634.Draft.BeesonRF22H

/-!
# Beeson (arXiv 1206.1974 v7), Lemma 11.9: witnesses (internal working notes, an earlier work stream)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7), Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

* `wit_arith`: the equations `E1`, `E2` of `BeesonRF22A.l119_arith_r` have a solution for `(k, m) = (2, 3)` (tile `(4,5,6)`): `x = 4`, `s = 6`, `(l, q, n) = (4, 5, 6)`, the one conclusion `l = a, x = a, s = c` of the lemma;
  and `wit_arith_b`: the second surviving shape `(l,q,n) = (b,a,c)`, `x = b` is consistent with `E1`, `E2` for a real `s = m(m^2-k^2)/k = 15/2`.
* `beeson_l11_9_hyps_sat`: the hypotheses on `D` of `beeson_l11_9` (and of `beeson_l11_10`) are satisfied by the certified 1125-tiling (`wit_1125_hyps`).  The remaining hypotheses (a base walk with a decomposition
  `L1 ++ e :: L2`, `L1 <> []`, and `R` on the leg) describe the configuration that the lemma excludes; `R` on the leg is the contradictory hypothesis (as in Lemma 11.8).
-/

namespace Erdos634.Draft.BeesonRF22I

theorem wit_arith : (2 : ℝ) * 6 ^ 2 + 2 * 4 ^ 2 = 3 * 6 * 4 + 2 * 4 ^ 2 ∧
    (2 : ℝ) * 6 ^ 2 + 2 * (4 + 5) ^ 2 = 3 * 6 * (4 + 5) + 2 * 6 ^ 2 := by norm_num

theorem wit_arith_b : (2 : ℝ) * (15 / 2) ^ 2 + 2 * 5 ^ 2 = 3 * (15 / 2) * 5 + 2 * 5 ^ 2 ∧
    (2 : ℝ) * (15 / 2) ^ 2 + 2 * (5 + 4) ^ 2 = 3 * (15 / 2) * (5 + 4) + 2 * 6 ^ 2 := by norm_num

theorem beeson_l11_9_hyps_sat : ∃ (N : ℕ) (D : Erdos634.Geometry.CongruentDissection N) (α a b c : ℝ), (¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) ∧
    D.model.TwoAlphaData α a b c ∧ D.target.angleAt 0 = α ∧ D.target.angleAt 1 = α :=
  Erdos634.Draft.LaczFormal.RG.wit_1125_hyps

end Erdos634.Draft.BeesonRF22I

#print axioms Erdos634.Draft.BeesonRF22I.wit_arith
#print axioms Erdos634.Draft.BeesonRF22I.beeson_l11_9_hyps_sat
