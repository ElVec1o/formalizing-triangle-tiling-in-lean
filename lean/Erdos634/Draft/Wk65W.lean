import Mathlib
import Erdos634.Draft.Wk65G
import Erdos634.Draft.Wk47G

/-!
# Wk65W: witness for the tiling-data bridge (T3-0) and `thm3_ccw`: the L-hexagon tiled by three right isosceles triangles, regular labelling

NOTE / UNAUDITED beyond the build.  Credit: Beeson-Zhang (L-hexagon `hexLoop`, tiling `DL`), M. Laczkovich (DCG 19 (1998), Theorem 3).
Every hypothesis of `Wk65.t30_data` / `Wk65.thm3_ccw` is satisfied by `hexLoop` (counterclockwise, six proper corners, one of them reflex with a tile side `TA` through it) and `DL`
(`DL.region = loopRegion hexLoop`, three similar right isosceles triangles) with the labelling `idxW` (the two `pi/4` corners at each tile vertex carry the two different labels 1, 2:
`not Irregular`; the print's `p_i = q_i`).  The reflex vertex `(1,1)` has `sAsum = pi/2 = 3 pi/2 - pi`, so it exercises the `+1, +1` correction.
NEGATIVE CONTROL: the identity labelling `idxL` of the same tiling is `Irregular` (`irregL`), so the hypothesis `not Irregular` really depends on the labelling and is not vacuous in either direction.
-/

namespace Erdos634.Draft.Wk65

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48
open Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.Wk25Shoe (shoe)

def idxW : Fin 3 → Equiv.Perm (Fin 3) := fun i => if i = 0 then 1 else Equiv.swap 1 2

theorem idxW_ok : ∀ i v, DL.model.angleAt (idxW i v) = (DL.tile i).angleAt v := by
  intro i v
  have h12 : T0.angleAt 1 = T0.angleAt 2 := by rw [T0_ang1, T0_ang2]
  have key : ∀ k, T0.angleAt (Equiv.swap (1 : Fin 3) 2 k) = T0.angleAt k := by
    intro k
    fin_cases k
    · rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    · simp [Equiv.swap_apply_left, h12]
    · simp [Equiv.swap_apply_right, h12]
  show T0.angleAt (idxW i v) = (tiles3 i).angleAt v
  fin_cases i
  · simp only [idxW]
    simp
    exact (TA_ang v).symm
  · simp only [idxW]
    simp
    rw [key]
    exact (TB_ang v).symm
  · simp only [idxW]
    simp
    rw [key]
    exact (TC_ang v).symm

def corIdx : Fin 3 → Fin 3 → Fin 6 := ![![0, 1, 5], ![2, 1, 3], ![4, 3, 5]]

theorem tile_pts_cor (i k : Fin 3) : (tiles3 i).pts k = cor (corIdx i k) := by
  rw [tile_pts]
  fin_cases i <;> fin_cases k <;> simp [cor, cx, cy, xs, ys, corIdx]

def cntW : Fin 6 → Fin 3 → ℕ := ![![1, 0, 0], ![0, 1, 1], ![1, 0, 0], ![0, 1, 1], ![1, 0, 0], ![0, 1, 1]]

theorem scnt_cor_W (k : Fin 6) (l : Fin 3) : scnt DL idxW (cor k) l = cntW k l := by
  unfold scnt
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [DL, cor, idxW, tile_pts, mkPt_inj]
  fin_cases k <;> fin_cases l <;> simp [Fin.sum_univ_three, xs, ys, cx, cy, cntW, -Finset.sum_boole, Equiv.swap_apply_def] <;> norm_num

theorem not_irregular_W : ¬ Irregular DL idxW := by
  unfold Irregular
  push Not
  refine ⟨1, 2, by decide, fun X hX => ?_⟩
  obtain ⟨i, k, hik⟩ := mem_vtxSet.mp hX
  have : X = cor (corIdx i k) := by rw [← hik]; exact tile_pts_cor i k
  rw [this, scnt_cor_W, scnt_cor_W]
  fin_cases i <;> fin_cases k <;> simp [corIdx, cntW]

theorem control_idxL_irregular : Irregular DL idxL := irregL

/-- the bridge and `thm3_ccw` on the L-hexagon: every hypothesis is satisfied -/
theorem hex_data_exists : ∃ γ : ℝ, 0 < γ ∧ γ < Real.pi := by
  obtain ⟨γ, pA, rA, m, pp, rr, vv, h0, h1, -⟩ := t30_data hexLoop Erdos634.Draft.Wk27L12Wit.hex_shoe
    Erdos634.Laczkovich.L1990NC3.hexLoop_corner DL DL_region_eq_loopRegion idxW idxW_ok not_irregular_W
  exact ⟨γ, h0, h1⟩

theorem hex_thm3 :
    (∃ (θ : ℝ) (k : ℕ), (∃ j, intAngle hexLoop.v j = θ) ∧
      Erdos634.Draft.Wk38.TrapDec θ (Real.pi - θ) (loopRegion hexLoop) k) ∨ ElongResidual hexLoop :=
  thm3_ccw hexLoop Erdos634.Draft.Wk27L12Wit.hex_shoe Erdos634.Laczkovich.L1990NC3.hexLoop_corner DL
    DL_region_eq_loopRegion idxW idxW_ok not_irregular_W

end Erdos634.Draft.Wk65

#print axioms Erdos634.Draft.Wk65.idxW_ok
#print axioms Erdos634.Draft.Wk65.scnt_cor_W
#print axioms Erdos634.Draft.Wk65.not_irregular_W
#print axioms Erdos634.Draft.Wk65.hex_data_exists
#print axioms Erdos634.Draft.Wk65.hex_thm3
