-- Draft/LaczFormalDCG19Ear61.lean -- STEP E5: the tile `triOf u v w` of a ccw triple, its carrier = closed triangle {oriP ≥ 0 ×3} (`carrier_triOf`), its interior = `openTri` (`interior_closedTri`),
--   and the one-tile RegionDissection (`oneTile`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear60
import Erdos634.CertCoord

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast
open Erdos634.CertCoord (mkPt mkPt_zero mkPt_one det3 not_collinear_of_det)

namespace Erdos634.Draft.LaczFormal4E

theorem mkPt_eta (p : Plane) : mkPt (p 0) (p 1) = p := by
  ext j; fin_cases j <;> simp

/-- Closed triangle of a ccw triple. -/
def closedTri (u v w : Plane) : Set Plane := {x | 0 ≤ oriP u v x ∧ 0 ≤ oriP v w x ∧ 0 ≤ oriP w u x}

noncomputable def triOf (u v w : Plane) (hA : 0 < oriP u v w) : Tri where
  pts := ![u, v, w]
  indep := by
    have hdet : det3 (u 0) (u 1) (v 0) (v 1) (w 0) (w 1) ≠ 0 := by
      have : det3 (u 0) (u 1) (v 0) (v 1) (w 0) (w 1) = oriP u v w := by unfold det3 oriP; ring
      rw [this]; exact hA.ne'
    have := not_collinear_of_det hdet
    rw [mkPt_eta, mkPt_eta, mkPt_eta] at this
    exact (affineIndependent_iff_not_collinear_of_ne (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide)
      (show (1 : Fin 3) ≠ 2 by decide)).mpr this

theorem closedTri_convex (u v w : Plane) : Convex ℝ (closedTri u v w) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨y1, y2, y3⟩ := hy
  refine ⟨?_, ?_, ?_⟩
  · rw [oriP_comb _ _ _ _ _ _ hab]; positivity
  · rw [oriP_comb _ _ _ _ _ _ hab]; positivity
  · rw [oriP_comb _ _ _ _ _ _ hab]; positivity

theorem carrier_triOf (u v w : Plane) (hA : 0 < oriP u v w) : (triOf u v w hA).carrier = closedTri u v w := by
  have c1 : oriP v w u = oriP u v w := oriP_cyc _ _ _
  have c2 : oriP w u v = oriP u v w := by rw [oriP_cyc, oriP_cyc]
  apply Set.Subset.antisymm
  · unfold Tri.carrier
    apply convexHull_min _ (closedTri_convex u v w)
    rintro p ⟨i, rfl⟩
    fin_cases i
    · show u ∈ closedTri u v w
      refine ⟨?_, ?_, ?_⟩ <;> simp [oriP_self_left, oriP_self_right, c1, hA.le]
    · show v ∈ closedTri u v w
      refine ⟨?_, ?_, ?_⟩ <;> simp [oriP_self_left, oriP_self_right, c2, hA.le]
    · show w ∈ closedTri u v w
      refine ⟨?_, ?_, ?_⟩ <;> simp [oriP_self_left, oriP_self_right, hA.le]
  · intro x ⟨h1, h2, h3⟩
    have hs := ori_sum u v w x
    have key : ∀ j : Fin 2, oriP u v w * x j = oriP v w x * u j + oriP w u x * v j + oriP u v x * w j := by
      intro j; fin_cases j
      · simp only [Fin.zero_eta]; unfold oriP; ring
      · simp only [Fin.mk_one]; unfold oriP; ring
    have hx : x = (oriP v w x / oriP u v w) • u + (oriP w u x / oriP u v w) • v + (oriP u v x / oriP u v w) • w := by
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      linarith [key j]
    have hmem := (convex_convexHull ℝ (Set.range ![u, v, w])).sum_mem (t := Finset.univ) (w := ![oriP v w x / oriP u v w, oriP w u x / oriP u v w, oriP u v x / oriP u v w])
      (z := ![u, v, w]) (by intro i _; fin_cases i <;> simp <;> positivity)
      (by simp [Fin.sum_univ_three]; field_simp; linarith)
      (by intro i _; exact subset_convexHull ℝ _ ⟨i, rfl⟩)
    simp only [Fin.sum_univ_three] at hmem
    show x ∈ convexHull ℝ (Set.range ![u, v, w])
    rw [hx]; simpa using hmem

end Erdos634.Draft.LaczFormal4E
