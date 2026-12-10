import Mathlib
import Erdos634.Draft.LaczFormalTrapChart4
import Erdos634.Draft.LaczFormalL22Chart
import Erdos634.Draft.LaczFormal1990Z3

/-!
# LaczWrap 4b: DM 140 (1995), Lemma 2.2 as one theorem (2026-11-21)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Laczkovich (Discrete Math. 140 (1995), Lemma 2.2), Beeson-Zhang.  Statement-match read:
READ_LACZ_DM-Lem2.2_2026-11-21.md (that read recorded (iii) only in the vertex form; the four-angle form `lemma22_iii_four`
exists in `LaczFormalTrapChart4` and is used here).

`lemma22_printed` is ONE theorem, the conjunction of three universally quantified clauses, in the order of the print:
(i) the parallelogram `A + s w + t d` (`0 <= s <= p`, `0 <= t <= q`, `p, q` positive rationals; the sides `pW`, `qD` are rational) whose
    angle `(w, d)` is the angle of `R.Delta` at ANY vertex `v` (`lemma22_i_any_vertex`, by `R.rot`, `R.rot.rot`) is a finite rational
    similar dissection of `R.Delta`; the other angle `pi - alpha` of the parallelogram is automatic;
(ii) `lemma22_ii_four`: the trapezoid `ABCD` (counter-clockwise, `|AB| = W`, `|AD| = D` rational) with the four printed angles
    `beta, alpha + beta, gamma, alpha + gamma`: its hull is a `RatSimDiss` (the proved extra conclusion `C - D = tTau (B - A)` is dropped);
(iii) `lemma22_iii_four`: the same for the four printed angles `beta, beta, alpha + gamma, alpha + gamma`.
`RatSimDiss R.Delta S` = `S` is the union of finitely many rational triangles similar to `Delta` with pairwise disjoint interiors.
Hypotheses weaker than "rational polygon": only `|AB|` and `|AD|` rational are assumed (the other sides are then rational because
sine ratios of a rational triangle are rational); so the theorem implies the printed one.
Non-vacuity: `lemma22_witness_ii`, `lemma22_witness_iii` (existing witnesses, tile (2,3,4), W = 4, D = 1: all hypotheses of (ii), (iii)
hold, conclusion obtained).  Vertex-1 case of (i) is by the rotation argument; no separate numeric witness.
-/

open Erdos634 Erdos634.Geometry Erdos634.CertCoord Erdos634.LaczL22 Erdos634.LaczL24 Erdos634.LaczL35 Erdos634.LaczL37
open EuclideanGeometry

namespace Erdos634.Draft.LaczWrapLem22

theorem vang_rot (R : RTri) (k : Fin 3) : vang R.rot.Δ k = vang R.Δ (finRotate 3 k) :=
  Erdos634.Laczkovich.L1990Z3.angleAt_relabel R.Δ (finRotate 3) k

theorem lemma22_i_any_vertex (R : RTri) (v : Fin 3) (A w d : Plane) (W Dd : ℚ) (hW : 0 < W) (hD : 0 < Dd)
    (hwn : ‖w‖ = W) (hdn : ‖d‖ = Dd) (hang : InnerProductGeometry.angle w d = vang R.Δ v)
    (p q : ℚ) (hp : 0 < p) (hq : 0 < q) : RatSimDiss R.Δ (parSet A w d p q) := by
  fin_cases v
  · exact lemma22_i R A w d W Dd hW hD hwn hdn hang p q hp hq
  · have h1 : InnerProductGeometry.angle w d = cornerAngle (R.rot.Δ.pts 1) (R.rot.Δ.pts 0) (R.rot.Δ.pts 2) := by
      have := vang_rot R 0
      have e : finRotate 3 (0 : Fin 3) = 1 := by decide
      rw [e] at this
      exact hang.trans this.symm
    exact RatSimDiss.relabel (finRotate 3) (lemma22_i R.rot A w d W Dd hW hD hwn hdn h1 p q hp hq)
  · have h1 : InnerProductGeometry.angle w d =
        cornerAngle (R.rot.rot.Δ.pts 1) (R.rot.rot.Δ.pts 0) (R.rot.rot.Δ.pts 2) := by
      have a1 : vang R.rot.rot.Δ 0 = vang R.rot.Δ (finRotate 3 0) := vang_rot R.rot 0
      have a3 : vang R.rot.Δ (finRotate 3 0) = vang R.Δ (finRotate 3 (finRotate 3 0)) := vang_rot R _
      have e : finRotate 3 (finRotate 3 (0 : Fin 3)) = 2 := by decide
      rw [e] at a3
      exact hang.trans (a3.symm.trans a1.symm)
    exact RatSimDiss.relabel (finRotate 3) (RatSimDiss.relabel (finRotate 3)
      (lemma22_i R.rot.rot A w d W Dd hW hD hwn hdn h1 p q hp hq))

/-- **Lemma 2.2 (i)-(iii) in one statement** (see the header). -/
theorem lemma22_printed :
    (∀ (R : RTri) (v : Fin 3) (A w d : Plane) (W Dd : ℚ), 0 < W → 0 < Dd → ‖w‖ = W → ‖d‖ = Dd →
      InnerProductGeometry.angle w d = vang R.Δ v → ∀ p q : ℚ, 0 < p → 0 < q → RatSimDiss R.Δ (parSet A w d p q)) ∧
    (∀ (R : RTri) (A B C D : Plane) (W Dd : ℚ), 0 < W → 0 < Dd → ‖B - A‖ = W → ‖D - A‖ = Dd →
      ∠ B A D = vang R.Δ 1 → ∠ A B C = vang R.Δ 0 + vang R.Δ 1 → ∠ B C D = vang R.Δ 2 →
      ∠ C D A = vang R.Δ 0 + vang R.Δ 2 →
      0 < (B 0 - A 0) * (C 1 - B 1) - (B 1 - A 1) * (C 0 - B 0) →
      0 < (C 0 - B 0) * (D 1 - C 1) - (C 1 - B 1) * (D 0 - C 0) →
      0 < (D 0 - C 0) * (A 1 - D 1) - (D 1 - C 1) * (A 0 - D 0) →
      0 < (A 0 - D 0) * (B 1 - A 1) - (A 1 - D 1) * (B 0 - A 0) →
      RatSimDiss R.Δ (convexHull ℝ {A, B, C, D})) ∧
    (∀ (R : RTri) (A B C D : Plane) (W Dd : ℚ), 0 < W → 0 < Dd → ‖B - A‖ = W → ‖D - A‖ = Dd →
      ∠ B A D = vang R.Δ 1 → ∠ A B C = vang R.Δ 1 → ∠ B C D = vang R.Δ 0 + vang R.Δ 2 →
      ∠ C D A = vang R.Δ 0 + vang R.Δ 2 →
      0 < (B 0 - A 0) * (C 1 - B 1) - (B 1 - A 1) * (C 0 - B 0) →
      0 < (C 0 - B 0) * (D 1 - C 1) - (C 1 - B 1) * (D 0 - C 0) →
      0 < (D 0 - C 0) * (A 1 - D 1) - (D 1 - C 1) * (A 0 - D 0) →
      0 < (A 0 - D 0) * (B 1 - A 1) - (A 1 - D 1) * (B 0 - A 0) →
      RatSimDiss R.Δ (convexHull ℝ {A, B, C, D})) :=
  ⟨fun R v A w d W Dd hW hD hwn hdn hang p q hp hq => lemma22_i_any_vertex R v A w d W Dd hW hD hwn hdn hang p q hp hq,
   fun R A B C D W Dd hW hD hwn hdn h1 h2 h3 h4 o1 o2 o3 o4 =>
     (Erdos634.LaczTrapChart.lemma22_ii_four R A B C D W Dd hW hD hwn hdn h1 h2 h3 h4 o1 o2 o3 o4).2,
   fun R A B C D W Dd hW hD hwn hdn h1 h2 h3 h4 o1 o2 o3 o4 =>
     (Erdos634.LaczTrapChart.lemma22_iii_four R A B C D W Dd hW hD hwn hdn h1 h2 h3 h4 o1 o2 o3 o4).2⟩

/-- non-vacuity of (ii): tile (2,3,4), `W = 4`, `D = 1` (existing witness: all hypotheses hold). -/
theorem lemma22_witness_ii :
    RatSimDiss R234.Δ (convexHull ℝ {mkPt 0 0, mkPt 4 0, mkPt (61 / 16) (Real.sqrt 135 / 16),
      mkPt (11 / 16) (Real.sqrt 135 / 16)}) := Erdos634.LaczTrapChart.wit_ii_four

/-- non-vacuity of (iii): tile (2,3,4), the isosceles trapezoid of the existing witness. -/
theorem lemma22_witness_iii :
    RatSimDiss R234.Δ (convexHull ℝ {mkPt 0 0, mkPt 4 0, mkPt (53 / 16) (Real.sqrt 135 / 16),
      mkPt (11 / 16) (Real.sqrt 135 / 16)}) := Erdos634.LaczTrapChart.wit_iii_four

end Erdos634.Draft.LaczWrapLem22

#print axioms Erdos634.Draft.LaczWrapLem22.lemma22_i_any_vertex
#print axioms Erdos634.Draft.LaczWrapLem22.lemma22_printed
#print axioms Erdos634.Draft.LaczWrapLem22.lemma22_witness_ii
#print axioms Erdos634.Draft.LaczWrapLem22.lemma22_witness_iii
