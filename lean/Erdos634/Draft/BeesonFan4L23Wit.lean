import Erdos634.Draft.BeesonFan4L23
import Erdos634.Draft.BeesonMap28c

/-!
# VertexFan 4, part 5: witness for the Lemma 23 table (row 1) on the real 28-tiling

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 23), Beeson-Rosu, Zhang, Laczkovich, Paliy.
The 28-tiling by the tile `(2,3,4)` of the triangle `(12,14,16)` has target angles `(2 alpha, beta, alpha + beta)` at `(pts 0, pts 1, pts 2)`
(`BeesonMap28a.t10_witness`) with `alpha / pi` irrational (`BeesonH1.lemma1_unconditional`); hence `Inj (alpha + beta)` and `lemma23_row1` gives
its sign pattern `Phi1 = (+,+,-)`, `Phi2 = (+,-,-)` on `AB, BC, CA` for a genuine direction code.  Rows 2-5 have no witness in the corpus (no real
tiling of those target shapes by a `3 alpha + 2 beta = pi` tile is available).
-/

open Erdos634.Geometry Erdos634.Draft.BeesonMap29a

namespace Erdos634.BeesonFan4

theorem lemma23_witness : ∃ (D : CongruentDissection 28) (α β : ℝ), 3 * α + 2 * β = Real.pi ∧
    (¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) ∧ D.target.angleAt 0 = 2 * α ∧ D.target.angleAt 1 = β ∧
    D.target.angleAt 2 = α + β ∧
    ∃ c : DirCode, c.Phi1 (D.target.leftUnit 0) = 1 ∧ c.Phi1 (D.target.leftUnit 1) = 1 ∧
      c.Phi1 (D.target.leftUnit 2) = -1 ∧ c.Phi2 (D.target.leftUnit 0) = 1 ∧
      c.Phi2 (D.target.leftUnit 1) = -1 ∧ c.Phi2 (D.target.leftUnit 2) = -1 := by
  obtain ⟨D, α, β, a, b, c, hrel, hd, hP0, hP1, hP2, hns, -, -, -⟩ := Erdos634.Draft.BeesonMap28a.t10_witness
  have hns' : ¬ Erdos634.BeesonColoring.Triple3 (D.target.angleAt 0) (D.target.angleAt 1) (D.target.angleAt 2) α β (2 * α + β) := by
    rw [hP0, hP1, hP2]; exact hns
  have hα := Erdos634.BeesonH1.lemma1_unconditional D hrel hd hns'
  exact ⟨D, α, β, hrel, hα, hP0, hP1, hP2, lemma23_row1 hrel rfl (inj_of_irr hrel rfl hα) D.target hP1 hP2⟩
end Erdos634.BeesonFan4

#print axioms Erdos634.BeesonFan4.lemma23_witness
