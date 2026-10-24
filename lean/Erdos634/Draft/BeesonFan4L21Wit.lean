import Erdos634.Draft.BeesonFan4L21
import Erdos634.Draft.BeesonMap28c

/-!
# VertexFan 4, part 3: witness for `theorem3_free` on a real 28-tiling

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Theorem 3), Beeson-Rosu, Zhang, Laczkovich, Paliy.
The hypotheses of `theorem3_free` (`3 alpha + 2 beta = pi`, model angles `0, 1` equal `alpha, beta`, `Inj (alpha + beta)`) hold for the real
28-tiling by the tile `(2,3,4)` of the target `(12,14,16)` (`BeesonMap28c.lemma24_witness`: `alpha/pi` irrational, hence `Inj`), so the
conclusion is not vacuous: it yields a genuine direction code `c` and integers `M1, M2` for that tiling.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonMap29a

namespace Erdos634.BeesonFan4

theorem theorem3_free_witness : ∃ D : CongruentDissection 28, 3 * mA D 0 + 2 * mA D 1 = Real.pi ∧
    (¬ ∃ r : ℚ, mA D 0 = (r : ℝ) * Real.pi) ∧
    ∃ c : DirCode, ∃ M1 M2 : ℤ, |M1| ≤ 28 ∧ |M2| ≤ 28 ∧ (2 : ℤ) ∣ M1 - 28 ∧ (2 : ℤ) ∣ M2 - 28 ∧
      D.target.flux c.Phi1 = M1 * (D.model.oppLen 0 + D.model.oppLen 1 + D.model.oppLen 2) ∧
      D.target.flux c.Phi2 = M2 * (D.model.oppLen 0 - D.model.oppLen 1 - D.model.oppLen 2) := by
  obtain ⟨D, h1, hirr, -⟩ := Erdos634.Draft.BeesonMap28c.lemma24_witness
  exact ⟨D, h1, hirr, theorem3_free D h1 rfl rfl rfl (inj_of_irr h1 rfl hirr)⟩

end Erdos634.BeesonFan4

#print axioms Erdos634.BeesonFan4.theorem3_free_witness
