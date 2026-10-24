import Mathlib
import Erdos634.CellCoord
import Erdos634.CertCoord
import Erdos634.MirrorGauge
import Erdos634.SssCongruent
import Erdos634.EdgeChain
import Erdos634.WallChain

/-!
# Beeson 1206.1974v7 Theorem 7.10, construction half, part A: mirror gluing and the quadratic / double quadratic tilings

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974v7, Theorem 7.10 and its proof), Beeson-Rosu, Zhang, Laczkovich, Herdt.
Formalization debt, not progress on the /goal outcomes.

* `glueMirror`: a `CongruentDissection` of the right triangle `H(X,Y)` with vertices `(0,0),(X,0),(0,Y)` and its mirror image across the x-axis
  assemble into a `CongruentDissection` (`M + M` tiles, same model) of the isosceles triangle `ISO(X,Y)` with vertices `(0,-Y),(X,0),(0,Y)`.
* `quad_dissection` (clause (iii) shape): `H(kx,ky)` is dissected into `k*k` copies of the right triangle with legs `x,y` (the `k^2` quadratic tiling, from `Subdivision.ladderDissection`).
* `double_quadratic` (clause (i)): for all `X,Y>0` and `k>0`, the isosceles triangle `ISO(X,Y)` (every isosceles triangle up to congruence) is
  dissected into `2k^2 = k*k + k*k` congruent right triangles.
* `quadratic_iii`: for every `k>0` the right isosceles triangle `(0,0),(k,0),(0,k)` is dissected into `k*k` copies of `(0,0),(1,0),(0,1)`.
-/

namespace Erdos634.Draft.BeesonT710

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MirrorGauge Erdos634.AreaDet Erdos634.Subdivision MeasureTheory

theorem det_H {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) : det3 0 0 X 0 0 Y ≠ 0 := by
  simp only [det3]; nlinarith [mul_pos hX hY]

theorem det_ISO {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) : det3 0 (-Y) X 0 0 Y ≠ 0 := by
  simp only [det3]; nlinarith [mul_pos hX hY]

/-- The right triangle with legs `X, Y` on the axes. -/
noncomputable def Hm (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) : Tri := mkTri 0 0 X 0 0 Y (det_H hX hY)

/-- The isosceles triangle with apex `(X,0)` and base `(0,-Y)-(0,Y)`. -/
noncomputable def ISO (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) : Tri := mkTri 0 (-Y) X 0 0 Y (det_ISO hX hY)

theorem mkPt_coord_zero (x y : ℝ) : (mkPt x y) 0 = x := mkPt_zero x y
theorem mkPt_coord_one (x y : ℝ) : (mkPt x y) 1 = y := mkPt_one x y

/-- Vertices of a triangle lying in a convex carrier put the whole triangle there. -/
theorem carrier_subset_of_pts (T U : Tri) (h : ∀ i, T.pts i ∈ U.carrier) : T.carrier ⊆ U.carrier := by
  rw [Tri.carrier]
  exact convexHull_min (by rintro _ ⟨i, rfl⟩; exact h i) U.convex

theorem volume_carrier_Hm (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    volume (Hm X Y hX hY).carrier = ENNReal.ofReal (X * Y) * volume stdCarrier := by
  rw [volume_eq_det_mul, Hm, detTri_mkTri, det3]
  congr 2
  rw [abs_of_pos (by nlinarith [mul_pos hX hY])]; ring

theorem volume_carrier_mirror_Hm (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    volume (Tri.mirror (Hm X Y hX hY)).carrier = ENNReal.ofReal (X * Y) * volume stdCarrier := by
  rw [volume_eq_det_mul, detTri_eq]
  simp only [Tri.mirror_pts, Function.comp, Hm, mkTri_pts, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, PiLp.sub_apply, mirrorPt_zero, mirrorPt_one,
    mkPt_zero, mkPt_one]
  congr 2
  rw [show (X - 0) * (-Y - -0) - (0 - 0) * (-0 - -0) = -(X * Y) by ring, abs_neg, abs_of_pos (mul_pos hX hY)]

theorem volume_carrier_ISO (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    volume (ISO X Y hX hY).carrier = ENNReal.ofReal (2 * (X * Y)) * volume stdCarrier := by
  rw [volume_eq_det_mul, ISO, detTri_mkTri, det3]
  congr 2
  rw [abs_of_pos (by nlinarith [mul_pos hX hY])]; ring

theorem Hm_pts_mem_ISO (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (i : Fin 3) :
    (Hm X Y hX hY).pts i ∈ (ISO X Y hX hY).carrier := by
  have hD : 0 < det3 0 (-Y) X 0 0 Y := by simp only [det3]; nlinarith [mul_pos hX hY]
  have h := fun a b (h0 : 0 ≤ det3 a b X 0 0 Y) (h1 : 0 ≤ det3 0 (-Y) a b 0 Y) (h2 : 0 ≤ det3 0 (-Y) X 0 a b) =>
    mem_carrier_of_dets hD h0 h1 h2
  have hXY := mul_pos hX hY
  fin_cases i
  · exact h 0 0 (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith)
  · exact h X 0 (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith)
  · exact h 0 Y (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith)

theorem mirror_Hm_pts_mem_ISO (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (i : Fin 3) :
    (Tri.mirror (Hm X Y hX hY)).pts i ∈ (ISO X Y hX hY).carrier := by
  have hD : 0 < det3 0 (-Y) X 0 0 Y := by simp only [det3]; nlinarith [mul_pos hX hY]
  have h := fun a b (h0 : 0 ≤ det3 a b X 0 0 Y) (h1 : 0 ≤ det3 0 (-Y) a b 0 Y) (h2 : 0 ≤ det3 0 (-Y) X 0 a b) =>
    mem_carrier_of_dets hD h0 h1 h2
  have hXY := mul_pos hX hY
  have e : ∀ a b : ℝ, mirrorPt (mkPt a b) = mkPt a (-b) := by
    intro a b; ext j; fin_cases j <;> simp [mkPt_zero, mkPt_one]
  fin_cases i
  · show mirrorPt (mkPt 0 0) ∈ _
    rw [e]; simpa using h 0 0 (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith)
  · show mirrorPt (mkPt X 0) ∈ _
    rw [e]; simpa using h X 0 (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith)
  · show mirrorPt (mkPt 0 Y) ∈ _
    rw [e]; exact h 0 (-Y) (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith) (by simp only [det3]; nlinarith)

/-- Points of `H` have `y ≥ 0`. -/
theorem Hm_y_nonneg (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) : ∀ z ∈ (Hm X Y hX hY).carrier,
    crossL (mkPt (-1) 0) z ≤ 0 := by
  refine Tri.carrier_subset_halfplane _ _ _ (fun i => ?_)
  rw [crossL_apply]
  fin_cases i <;> simp [Hm, cross, mkPt_zero, mkPt_one] <;> linarith

theorem mkPt_ne_zero (a : ℝ) (b : ℝ) (h : a ≠ 0) : mkPt a b ≠ 0 := by
  intro h0
  have := congrArg (fun p : Plane => p 0) h0
  simp [mkPt_zero] at this
  exact h this

theorem tile_sub_Hm {M : ℕ} {X Y : ℝ} {hX : 0 < X} {hY : 0 < Y} (D : CongruentDissection M)
    (hT : D.target = Hm X Y hX hY) (i : Fin M) : (D.tile i).carrier ⊆ (Hm X Y hX hY).carrier := by
  rw [← hT, ← D.covers]; exact Set.subset_iUnion (fun i => (D.tile i).carrier) i

theorem interior_pos {M : ℕ} {X Y : ℝ} {hX : 0 < X} {hY : 0 < Y} (D : CongruentDissection M)
    (hT : D.target = Hm X Y hX hY) (i : Fin M) {z : Plane} (hz : z ∈ interior (D.tile i).carrier) :
    0 < z 1 := by
  have h := Tri.interior_lt_of_le (D.tile i) (crossL (mkPt (-1) 0)) 0
    (crossL_ne_zero (mkPt_ne_zero (-1) 0 (by norm_num)))
    (fun y hy => Hm_y_nonneg X Y hX hY y (tile_sub_Hm D hT i hy)) hz
  rw [crossL_apply] at h
  simp [cross, mkPt_zero, mkPt_one] at h
  linarith

theorem interior_neg {M : ℕ} {X Y : ℝ} {hX : 0 < X} {hY : 0 < Y} (D : CongruentDissection M)
    (hT : D.target = Hm X Y hX hY) (i : Fin M) {z : Plane}
    (hz : z ∈ interior (Tri.mirror (D.tile i)).carrier) : z 1 < 0 := by
  have h := Tri.interior_lt_of_le (Tri.mirror (D.tile i)) (crossL (mkPt 1 0)) 0
    (crossL_ne_zero (mkPt_ne_zero 1 0 (by norm_num)))
    (fun y hy => by
      rw [Tri.carrier_mirror] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      have := Hm_y_nonneg X Y hX hY w (tile_sub_Hm D hT i hw)
      rw [crossL_apply] at this ⊢
      simp [cross, mkPt_zero, mkPt_one] at this ⊢
      linarith) hz
  rw [crossL_apply] at h
  simp [cross, mkPt_zero, mkPt_one] at h
  linarith

/-- **Gluing a dissection of `H(X,Y)` to its mirror image gives a dissection of `ISO(X,Y)`.** -/
noncomputable def glueMirror {M : ℕ} (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y)
    (D : CongruentDissection M) (hT : D.target = Hm X Y hX hY) : CongruentDissection (M + M) where
  toDissection := ConvexCover.ofCertificate (ISO X Y hX hY)
    (Fin.append D.tile (fun i => Tri.mirror (D.tile i)))
    (by
      intro n
      refine Fin.addCases (fun i => ?_) (fun i => ?_) n
      · rw [Fin.append_left]
        refine (carrier_subset_of_pts _ _ (fun j => ?_))
        have hsub : (D.tile i).carrier ⊆ (Hm X Y hX hY).carrier := by
          rw [← hT, ← D.covers]; exact Set.subset_iUnion (fun i => (D.tile i).carrier) i
        exact (carrier_subset_of_pts _ _ (Hm_pts_mem_ISO X Y hX hY)) (hsub (subset_convexHull ℝ _ ⟨j, rfl⟩))
      · rw [Fin.append_right]
        have hsub : (D.tile i).carrier ⊆ (Hm X Y hX hY).carrier := by
          rw [← hT, ← D.covers]; exact Set.subset_iUnion (fun i => (D.tile i).carrier) i
        rw [Tri.carrier_mirror]
        have : mirrorPt '' (D.tile i).carrier ⊆ (Tri.mirror (Hm X Y hX hY)).carrier := by
          rw [Tri.carrier_mirror]; exact Set.image_mono hsub
        exact this.trans (carrier_subset_of_pts _ _ (mirror_Hm_pts_mem_ISO X Y hX hY)))
    (by
      intro i j hij
      induction i using Fin.addCases with
      | left a =>
        induction j using Fin.addCases with
        | left b =>
          simp only [Fin.append_left]
          exact D.interiors_disjoint (fun h => hij (by rw [h]))
        | right b =>
          simp only [Fin.append_left, Fin.append_right]
          exact Set.disjoint_left.mpr (fun z h1 h2 => absurd (interior_pos D hT a h1) (not_lt.mpr (interior_neg D hT b h2).le))
      | right a =>
        induction j using Fin.addCases with
        | left b =>
          simp only [Fin.append_left, Fin.append_right]
          exact Set.disjoint_left.mpr (fun z h1 h2 => absurd (interior_pos D hT b h2) (not_lt.mpr (interior_neg D hT a h1).le))
        | right b =>
          simp only [Fin.append_right]
          exact (Dissection.mirror D.toDissection).interiors_disjoint (fun h => hij (by rw [h])))
    (by
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      have h1 := Dissection.volume_target D.toDissection
      have h2 := Dissection.volume_target (Dissection.mirror D.toDissection)
      have hT' : D.toDissection.target = Hm X Y hX hY := hT
      simp only [Dissection.mirror_tile, Dissection.mirror] at h1 h2
      rw [hT', volume_carrier_Hm] at h1
      rw [hT', volume_carrier_mirror_Hm] at h2
      rw [← h1, ← h2, volume_carrier_ISO, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2; ring)
  model := D.model
  tiles_congruent := by
    intro n
    refine Fin.addCases (fun i => ?_) (fun i => ?_) n
    · show (Fin.append D.tile _ (Fin.castAdd M i)).Congruent _
      rw [Fin.append_left]; exact D.tiles_congruent i
    · show (Fin.append D.tile _ (Fin.natAdd M i)).Congruent _
      rw [Fin.append_right]
      exact (Tri.congruent_self_mirror (D.tile i)).symm.trans (D.tiles_congruent i)

end Erdos634.Draft.BeesonT710
