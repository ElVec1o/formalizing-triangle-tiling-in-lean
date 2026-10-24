import Mathlib
import Erdos634.Draft.LaczFormal23W
import Erdos634.Draft.LaczFormal23X
import Erdos634.Draft.LaczFormal23M
import Erdos634.Draft.LaczFormal23L
import Erdos634.Draft.LaczFormal1990H

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part Y: dissections into similar triangles; uniform orientation of the conjugate

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemmas 6, 12 and the proof of Theorem 23), Beeson-Zhang.

* `SimilarRegionDissection`: a `RegionDissection` whose tiles are equiangular to a model (tile `i` has the angles of the model, up to a
  permutation `labOf i` of its corners): similar triangles of arbitrary scale.
* `tile_side_rel_A`: the three sides of a tile whose angles are model angles are related modulo the angle group of the model
  (`L1990H.tile_side_rel` for equiangular tiles).
* `sign_uniform`: for the conjugate by `psi` of tiles with common cotangent data, the signs of `psi(p_i)` agree: otherwise the
  conjugate corner angles of two tiles would be `x` and `pi - x` and their angle sums `pi` and `2 pi`.
* `conj_signed_S`: `L23M.conj_signed` for tiles of different areas.
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.KMoment Erdos634.RegionDissection Erdos634.MirrorGauge
open Erdos634.Laczkovich.L1990A (lcot)

namespace Erdos634.Laczkovich.L23Y

open Erdos634.Laczkovich.L1990G Erdos634.Laczkovich.L1990H
open Erdos634.Laczkovich.L1990N (Rect)
open Erdos634.Laczkovich.L1990O (RectI RectI_eq_Rect)
open Erdos634.Laczkovich.L23K Erdos634.Laczkovich.L23J Erdos634.Laczkovich.L23I Erdos634.Laczkovich.L23L
open Erdos634.Laczkovich.L23X

/-- A dissection into triangles equiangular to a model. -/
structure SimilarRegionDissection (N : ℕ) extends RegionDissection N where
  model : Tri
  tiles_similar : ∀ i, ∃ τ : Equiv.Perm (Fin 3), ∀ k, angleAt (tile i) k = angleAt model (τ k)

noncomputable def labOf {N : ℕ} (C : SimilarRegionDissection N) (i : Fin N) : Equiv.Perm (Fin 3) :=
  Classical.choose (C.tiles_similar i)

theorem labOf_spec {N : ℕ} (C : SimilarRegionDissection N) (i : Fin N) (k : Fin 3) :
    angleAt (C.tile i) k = angleAt C.model (labOf C i k) :=
  Classical.choose_spec (C.tiles_similar i) k

theorem tile_side_rel_succ_A {T M : Tri}
    (hang : ∀ j : Fin 3, ∃ k' : Fin 3, cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))
      = cornerAngle (M.pts (k' + 1)) (M.pts k') (M.pts (k' + 2))) (k : Fin 3) :
    DirRel (modelAngles M) (side T k) (side T (k + 1)) := by
  obtain ⟨k', hk'⟩ := hang (k + 1)
  rw [fin3_a, fin3_b] at hk'
  have hcomm : cornerAngle (T.pts (k + 2)) (T.pts (k + 1)) (T.pts k)
      = cornerAngle (T.pts k) (T.pts (k + 1)) (T.pts (k + 2)) :=
    EuclideanGeometry.angle_comm (V := Plane) _ _ _
  rw [hcomm] at hk'
  have hmem : cornerAngle (T.pts k) (T.pts (k + 1)) (T.pts (k + 2)) ∈ modelAngles M :=
    ⟨k', hk'⟩
  have ha : T.pts k - T.pts (k + 1) = -(side T k) := by simp [side]
  have hb : T.pts (k + 2) - T.pts (k + 1) = side T (k + 1) := by
    simp only [side, fin3_b]
  have hAng : cornerAngle (T.pts k) (T.pts (k + 1)) (T.pts (k + 2))
      = InnerProductGeometry.angle (-(side T k)) (side T (k + 1)) := by
    rw [← ha, ← hb]
    simp [cornerAngle, EuclideanGeometry.angle, vsub_eq_sub]
  have hne1 : -(side T k) ≠ 0 := neg_ne_zero.mpr (side_ne_zero T k)
  have hne2 : side T (k + 1) ≠ 0 := side_ne_zero T (k + 1)
  rcases rotPar_angle hne1 hne2 with h1 | h1
  · rw [← hAng] at h1
    exact ⟨_, mem_angleGroup hmem, rotPar_neg_left.mp h1⟩
  · rw [← hAng] at h1
    exact ⟨_, (angleGroup _).neg_mem (mem_angleGroup hmem), rotPar_neg_left.mp h1⟩

theorem tile_side_rel_A {T M : Tri}
    (hang : ∀ j : Fin 3, ∃ k' : Fin 3, cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))
      = cornerAngle (M.pts (k' + 1)) (M.pts k') (M.pts (k' + 2))) (k l : Fin 3) :
    DirRel (modelAngles M) (side T k) (side T l) := by
  have s1 := fun j => tile_side_rel_succ_A hang j
  have hl : l = k ∨ l = k + 1 ∨ l = k + 2 := by
    revert k l; decide
  rcases hl with rfl | rfl | rfl
  · exact dirRel_refl _ _
  · exact s1 k
  · have e : k + 2 = (k + 1) + 1 := (fin3_b k).symm
    rw [e]
    exact dirRel_trans (side_ne_zero T (k + 1)) (s1 k) (s1 (k + 1))

theorem hS_similar {N : ℕ} (C : SimilarRegionDissection N) :
    ∀ i k l, DirRel (modelAngles C.model) (side (C.tile i) k) (side (C.tile i) l) := by
  intro i k l
  refine tile_side_rel_A (fun j => ⟨labOf C i j, ?_⟩) k l
  exact labOf_spec C i j

theorem sign_uniform {F : Type*} [Field F] [CharZero F] (ι ψ : F →+* ℝ) {N : ℕ} (T T' : Fin N → Tri)
    (c : Fin N → Fin 3 → Fin 2 → F)
    (hT : ∀ i k v, (T i).pts k v = ι (c i k v)) (hT' : ∀ i k v, (T' i).pts k v = ψ (c i k v))
    (p : Fin N → F) (hp : ∀ i, 0 < ι (p i)) (hdet : ∀ i, detc (c i) = p i ∨ detc (c i) = -p i)
    (lab : Fin N → Equiv.Perm (Fin 3)) (e : Fin 3 → F)
    (he : ∀ i k, ι (e (lab i k)) = lcot (angleAt (T i) k)) :
    (∀ i, 0 < ψ (p i)) ∨ (∀ i, ψ (p i) < 0) := by
  have hne : ∀ i, ψ (p i) ≠ 0 := by
    intro i h0
    have : p i = 0 := ψ.injective (by rw [h0, map_zero])
    have h1 := hp i
    rw [this, map_zero] at h1; exact lt_irrefl _ h1
  have hcot : ∀ i k, lcot (angleAt (T' i) k) = ψ (e (lab i k)) * (ψ (p i) / |ψ (p i)|) :=
    fun i k => lcot_conj ι ψ (T i) (T' i) (c i) (hT i) (hT' i) (p i) (hp i) (hdet i) k (e (lab i k)) (he i k)
  by_contra h
  push Not at h
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := h
  have hi' : ψ (p i) < 0 := lt_of_le_of_ne hi (hne i)
  have hj' : 0 < ψ (p j) := lt_of_le_of_ne hj (hne j).symm
  have hneg : ψ (p i) / |ψ (p i)| = -1 := by rw [abs_of_neg hi', div_neg, div_self (hne i)]
  have hpos : ψ (p j) / |ψ (p j)| = 1 := by rw [abs_of_pos hj']; field_simp
  have key : ∀ k, angleAt (T' j) (((lab i).trans (lab j).symm) k) = Real.pi - angleAt (T' i) k := by
    intro k
    set k' := ((lab i).trans (lab j).symm) k with hk'
    have hl : lab j k' = lab i k := by simp [hk']
    have h1 := hcot j k'
    have h2 := hcot i k
    rw [hl, hpos] at h1
    rw [hneg] at h2
    have hmem := angleAt_mem (T' i) k
    apply angle_eq_of_lcot_eq (angleAt_mem _ _) ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
    rw [lcot_pi_sub, h1, h2]; ring
  have s1 : ∑ k, angleAt (T' j) (((lab i).trans (lab j).symm) k) = Real.pi := by
    rw [Equiv.sum_comp ((lab i).trans (lab j).symm) (fun k => angleAt (T' j) k)]
    exact angleAt_sum (T' j)
  have s2 : ∑ k, angleAt (T' j) (((lab i).trans (lab j).symm) k) = 2 * Real.pi := by
    simp only [key]
    rw [Finset.sum_sub_distrib, angleAt_sum (T' i)]
    simp
    ring
  have := Real.pi_pos
  linarith

variable {F : Type*} [Field F] [CharZero F]

theorem conj_signed_S {N : ℕ} (hN : 0 < N) (R : RegionDissection N) (ι ψ : F →+* ℝ)
    (c : Fin N → Fin 3 → Fin 2 → F) (hc : ∀ i k v, (R.tile i).pts k v = ι (c i k v))
    (H : F) (hH : 0 < ι H) (hreg : R.region = Rect 1 (ι H)) (p : Fin N → F) (hp : ∀ i, ι (p i) = |(R.tile i).det|)
    (hψ : (∀ i, 0 < ψ (p i)) ∨ (∀ i, ψ (p i) < 0)) :
    ∃ (s : ℝ) (R' : RegionDissection N), (s = 1 ∨ s = -1) ∧
      (∀ i k, (R'.tile i).pts k 0 = ψ (c i k 0) ∧ (R'.tile i).pts k 1 = s * ψ (c i k 1)) ∧
      R'.region = Rect 1 (s * ψ H) ∧ 0 < s * ψ H := by
  have hreg1 : R.region = Rect (ι 1) (ι H) := by simpa using hreg
  obtain ⟨R'', hpts, hR''⟩ := conj_rect_full_S hN R ι ψ c hc 1 H (by simp) hH hreg1 p hp hψ
  have hH0 : H ≠ 0 := by rintro rfl; simp at hH
  have hb : ψ H ≠ 0 := fun h => hH0 (ψ.injective (by rw [h, map_zero]))
  rw [map_one] at hR''
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · refine ⟨-1, mirrorR R'', Or.inr rfl, fun i k => ⟨?_, ?_⟩, ?_, by linarith⟩
    · show (mirrorPt ((R''.tile i).pts k)) 0 = _
      rw [mirrorPt_zero, hpts i k 0]
    · show (mirrorPt ((R''.tile i).pts k)) 1 = _
      rw [mirrorPt_one, hpts i k 1]; ring
    · show mirrorPt '' R''.region = _
      rw [hR'', mirror_RectI _ hneg]; congr 1; ring
  · refine ⟨1, R'', Or.inl rfl, fun i k => ⟨hpts i k 0, by rw [hpts i k 1]; ring⟩, ?_, by linarith⟩
    rw [hR'', RectI_eq_Rect _ _ one_pos hpos]; congr 1; ring


end Erdos634.Laczkovich.L23Y
