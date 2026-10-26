import Erdos634.Draft.LaczFormal9x

/-!
# L95C Thm26Printed: the printed Theorem 2.6 as a statement about the set of isosceles triangles (Stage E, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.6), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt.
Printed: "There are infinitely many isosceles triangles with c(T) >= 6" (c(T) = the number of pairwise non-similar shapes into which T can be dissected
by congruent triangles).  `SixShapes T` (LaczFormal9w) says exactly that six pairwise non-permutation angle triples are realised, so `c(T) >= 6`.  The printed statement carries no
angle range; it is the set of base angles `alpha` that is infinite.  `thm26` supplies this set inside `(0, pi/12)`.  The printed PROOF uses the wider range
`r > sqrt 3`, `(r^2-3)/(r^2+3) < sin(pi/18)` (all `alpha < pi/3` with the repaired fifth triple); that range is NOT claimed here.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.LaczL35 Erdos634.Laczkovich9x Erdos634.Laczkovich9w

namespace Erdos634.L95C

/-- The printed theorem: the set of base angles of isosceles triangles with six shapes is infinite. -/
theorem thm26_printed :
    {α : ℝ | 0 < α ∧ α < Real.pi / 2 ∧ ∃ T : Tri, HasAngles T α α (Real.pi - 2 * α) ∧ SixShapes T}.Infinite := by
  obtain ⟨S, hS, h⟩ := thm26
  refine hS.mono ?_
  intro α hα
  obtain ⟨h0, h1, ⟨T, hT⟩, h6⟩ := h α hα
  exact ⟨h0, by linarith [Real.pi_pos], T, hT, h6 T hT⟩

end Erdos634.L95C
#print axioms Erdos634.L95C.thm26_printed
