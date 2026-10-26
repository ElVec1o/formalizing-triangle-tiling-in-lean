import Erdos634.Draft.LaczFormal9x

/-!
# L95C Wit26: one explicit instance of Laczkovich DM 140 (1995), Theorem 2.6 (Stage A, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 2.6), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt.
Formalization debt, not /goal progress.

`thm26` (Lean) is `exists infinite S of base angles in (0, pi/12), each with an isosceles triangle and SixShapes` and its proof runs over
`alphaOf r = 6 arcsin((r^2-3)/(r^2+3))`, `r` rational in `(7/4, 44/25)`.  Here the family is instantiated at `r = 351/200`:
`sin(alpha/6) = 3201/243201`, `alpha = alphaOf (351/200)` lies in `(0, pi/12)`, an isosceles triangle with angles `(alpha, alpha, pi - 2 alpha)`
exists (constructed from the Thm 2.3 tile), and EVERY triangle with these angles satisfies `SixShapes` (six pairwise non-permutation
angle triples, each realised by a dissection into congruent triangles).  What is NOT proved here (nor in `thm26`): the printed range
`r > sqrt 3`, `(r^2-3)/(r^2+3) < sin(pi/18)` (all `alpha < pi/3`); the Lean statement covers only `alpha < pi/12`, enough for the printed
conclusion "infinitely many".  The range `alpha < pi/12` is what `thm26` proves; it is NOT forced by the
printed argument: `thm24_printed` now covers the fifth triple for every rational `sin(alpha'/2)` (both signs of `N`, `L95CWit24`), so extending to `alpha < pi/3` needs only the
distinctness of the six triples (PAPER_MAP, Thm 2.6 row; recorded, not formalized).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.LaczL35 EuclideanGeometry Erdos634.Laczkovich9v Erdos634.Laczkovich9u Erdos634.Laczkovich9w
  Erdos634.Laczkovich9x

namespace Erdos634.L95C

theorem l95c_thm26_instance : ∃ α : ℝ, α = alphaOf (351 / 200) ∧ 0 < α ∧ α < Real.pi / 12 ∧
    Real.sin (α / 6) = ((3201 / 243201 : ℚ) : ℝ) ∧
    (∃ T : Tri, HasAngles T α α (Real.pi - 2 * α)) ∧
    ∀ T : Tri, HasAngles T α α (Real.pi - 2 * α) → SixShapes T := by
  have h1 : (7 : ℚ) / 4 < 351 / 200 := by norm_num
  have h2 : (351 : ℚ) / 200 < 44 / 25 := by norm_num
  obtain ⟨hx0, hx1, hs, hu⟩ := x_facts h1 h2
  have hpi := Real.pi_pos
  have hsQ : sQ (351 / 200) = 3201 / 243201 := by unfold sQ; norm_num
  have h0 : 0 < alphaOf (351 / 200) := by unfold alphaOf; linarith
  have h12 : alphaOf (351 / 200) < Real.pi / 12 := by unfold alphaOf; linarith
  refine ⟨alphaOf (351 / 200), rfl, h0, h12, ?_, ?_, fun T hT => ?_⟩
  · have : alphaOf (351 / 200) / 6 = Real.arcsin ((sQ (351 / 200) : ℚ) : ℝ) := by unfold alphaOf; ring
    rw [this, hs, hsQ]
  · have h13 : alphaOf (351 / 200) < Real.pi / 3 := by linarith
    obtain ⟨q, hq⟩ := rat_cos6 (Real.arcsin ((sQ (351 / 200) : ℚ) : ℝ)) (sQ (351 / 200)) hs
    obtain ⟨R, k, hk1, hk2, hB, hC, r0, r1, r2⟩ := tile23 (alphaOf (351 / 200)) h0 h13 q hq
    obtain ⟨T, q', hq', M, C, -, -, ha0, ha1⟩ :=
      Erdos634.Laczkovich9t.thm23_first R k hk1 hk2 hB hC
    have v0 : vang T 0 = alphaOf (351 / 200) := ha0.trans r0
    have v1 : vang T 1 = alphaOf (351 / 200) := ha1.trans r0
    have v2 : vang T 2 = Real.pi - 2 * alphaOf (351 / 200) := by
      have := vang_sum T; linarith
    exact ⟨T, 1, v0, v1, v2⟩
  · exact core26 _ hx0 hx1 (sQ (351 / 200)) (uQ (351 / 200)) hs hu T hT

end Erdos634.L95C

#print axioms Erdos634.L95C.l95c_thm26_instance
