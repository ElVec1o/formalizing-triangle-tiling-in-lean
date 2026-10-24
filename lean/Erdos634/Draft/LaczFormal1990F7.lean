import Erdos634.Draft.LaczFormal1990F6c

/-!
# Laczkovich 1990, Lemma 3 geometry (blocker B1), part F7: witnesses (the hypotheses of `lemma3_geometry` are satisfiable)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3).

`W` is the one-tile dissection of the triangle `(0,0), (1,1), (2,0)`; its region is convex, all non-vertical side slopes are
`0, 1, -1 ∈ ⊥ = ℚ`, `1` is a vertex abscissa with `0` below and `2` above, and `lemma3_geometry` gives `Balance ⊥ {0,1,2} 1`
(the kink tile `p0 < p1 = x1 < p2`).  So no hypothesis of the theorem is vacuous.
-/

namespace Erdos634.Laczkovich.L1990F7

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord
open Erdos634.Laczkovich.L1990F2 Erdos634.Laczkovich.L1990F3 Erdos634.Laczkovich.L1990F5
open Erdos634.Laczkovich.L1990F6c
open Erdos634.Laczkovich.L1990A (Balance)

theorem det_W : det3 0 0 1 1 2 0 ≠ 0 := by simp [det3]

/-- the triangle `(0,0), (1,1), (2,0)`. -/
noncomputable def TW : Tri := mkTri 0 0 1 1 2 0 det_W

/-- the one-tile dissection. -/
noncomputable def W : RegionDissection 1 where
  region := TW.carrier
  tile := fun _ => TW
  covers := Set.iUnion_const _
  interiors_disjoint := fun i j h => absurd (Subsingleton.elim i j) h

theorem W_convex : Convex ℝ W.region := TW.convex

theorem TW_px (k : Fin 3) : px TW k ∈ (⊥ : Subfield ℝ) := by
  fin_cases k <;> simp [px, TW, mkTri_pts, mkPt_zero] <;> first | exact Erdos634.Laczkovich.L1990A.two_mem' _

theorem TW_py (k : Fin 3) : py TW k ∈ (⊥ : Subfield ℝ) := by
  fin_cases k <;> simp [py, TW, mkTri_pts, mkPt_one]

theorem W_slopes : ∀ i, SlopeIn (⊥ : Subfield ℝ) (W.tile i) := by
  intro i j k _
  exact (⊥ : Subfield ℝ).div_mem ((⊥ : Subfield ℝ).sub_mem (TW_py j) (TW_py k))
    ((⊥ : Subfield ℝ).sub_mem (TW_px j) (TW_px k))

theorem W_absc_mem (x : ℝ) (k : Fin 3) (h : px TW k = x) : x ∈ absc W :=
  (mem_absc_iff W x).2 ⟨0, k, h⟩

/-- **Nonvacuity**: every hypothesis of `lemma3_geometry` holds for `W`, and the conclusion `Balance ⊥ (absc W) 1` follows. -/
theorem W_balance : Balance (⊥ : Subfield ℝ) (absc W) 1 :=
  lemma3_geometry W W_convex ⊥ W_slopes
    (W_absc_mem 1 1 (by simp [px, TW, mkTri_pts, mkPt_zero]))
    ⟨0, W_absc_mem 0 0 (by simp [px, TW, mkTri_pts, mkPt_zero]), by norm_num⟩
    ⟨2, W_absc_mem 2 2 (by simp [px, TW, mkTri_pts, mkPt_zero]), by norm_num⟩

end Erdos634.Laczkovich.L1990F7

-- axioms (checked 2026-10-23): propext, Classical.choice, Quot.sound for W_balance, lemma3_geometry, abscissas_in_field.
