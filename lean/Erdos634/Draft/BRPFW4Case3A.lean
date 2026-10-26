import Mathlib
import Erdos634.Draft.BRPFW4Case1P
import Erdos634.Draft.BRPFW4Bridge3

/-!
Credit: Michael Beeson and Rosu (Lemma 34, Case 3), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4 S6: the normalising isometry preserves `cross`  (NOTE/UNAUDITED)
`A_cross`: if the linear part `A` of an isometry sends `e` to `(1,0)` and `(-e_1, e_0)` to `(0,1)` (as `frame_data2` gives), then `cross (A z) (A w) = cross z w`; `A` is injective.
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MarchInduction

theorem A_coords {A : Plane →ₗ[ℝ] Plane} {e : Plane} (hev2 : e 0 ^ 2 + e 1 ^ 2 = 1) (hAe : A e = mkPt 1 0)
    (hAJ : A (mkPt (-(e 1)) (e 0)) = mkPt 0 1) (z : Plane) :
    A z = mkPt (e 0 * z 0 + e 1 * z 1) (cross e z) := by
  have hz := decomp_unit hev2 z
  conv_lhs => rw [hz]
  rw [map_add, map_smul, map_smul, hAe, hAJ]
  refine plane_ext ?_ ?_ <;> simp [cross]

theorem A_cross {A : Plane →ₗ[ℝ] Plane} {e : Plane} (hev2 : e 0 ^ 2 + e 1 ^ 2 = 1) (hAe : A e = mkPt 1 0)
    (hAJ : A (mkPt (-(e 1)) (e 0)) = mkPt 0 1) (z w : Plane) : cross (A z) (A w) = cross z w := by
  rw [A_coords hev2 hAe hAJ z, A_coords hev2 hAe hAJ w]
  simp only [cross, mkPt_zero, mkPt_one]
  linear_combination (z 0 * w 1 - z 1 * w 0) * hev2

end Erdos634.Draft.BRPFW4
