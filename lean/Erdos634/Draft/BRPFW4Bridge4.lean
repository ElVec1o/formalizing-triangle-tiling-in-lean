import Mathlib
import Erdos634.Draft.BRPFW4Bridge3
import Erdos634.Draft.BRPFW4Def

/-!
Credit: Michael Beeson and Rosu (Lemma 33 and its Remark), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, blocker 2 (M3d): coordinates of the normalising isometry along the side  (NOTE/UNAUDITED)
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG Erdos634.MarchInduction Erdos634.MarchSlots

theorem base_lp (e f : ℕ) (u ξ : ℝ) :
    lpG (e : ℝ) (f : ℝ) 1 u ξ 0 = mkPt (u + ξ * (f : ℝ) ^ 2) 0 := by
  unfold lpG
  refine mkPt_congr ?_ ?_ <;> ring

theorem g_lineMap (g : Plane ≃ᵢ Plane) (a b : Plane) (t : ℝ) :
    g (AffineMap.lineMap a b t) = AffineMap.lineMap (g a) (g b) t := by
  have := AffineMap.apply_lineMap (Erdos634.Ladder.isoAff g).toAffineMap a b t
  exact this

theorem g_on_line (g : Plane ≃ᵢ Plane) {P0 ev : Plane} {L : ℝ} (hL : 0 < L)
    (hg0 : g P0 = mkPt 0 0) (hg1 : g (P0 + L • ev) = mkPt L 0) (s : ℝ) :
    g (P0 + s • ev) = mkPt s 0 := by
  have hline : P0 + s • ev = AffineMap.lineMap P0 (P0 + L • ev) (s / L) := by
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul]
    rw [div_mul_cancel₀ _ hL.ne']; abel
  rw [hline, g_lineMap, hg0, hg1, Erdos634.RunPartition.CSlot.lineMap_mkPt]
  refine mkPt_congr ?_ ?_
  · field_simp; ring
  · ring

end Erdos634.Draft.BRPFW4
