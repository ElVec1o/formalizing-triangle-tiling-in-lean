import Mathlib
import Erdos634.CertCoord
import Erdos634.Draft.LaczComb2VF

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 2 (verbatim) -- part VG: the normalised case

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 2), Beeson-Zhang.
Formalization debt, not progress on the /goal outcomes.

The first half of the printed proof of Theorem 2 (p.285-286): a region dissection `RX` of a convex region with all
tile-vertex abscissas in `[0, 1]`, the abscissa `0` attained at the origin and `1` attained, and a second tile vertex
on the line `x = 0`.  If the cotangent set of the tile angles is `DirOK F`, then all tile vertices have both coordinates
in `F`.
-/

namespace Erdos634.Laczkovich.LaczComb2V

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection
open Erdos634.Laczkovich.L1990F5 (SlopeIn)
open Erdos634.Laczkovich.L1990A (DirOK)
open Erdos634.Laczkovich.L1990H (side)
open Erdos634.Laczkovich.L1990G (DirRel dot dirRel_symm dirRel_trans)
open Erdos634.Laczkovich.L1990T1D (allAngles)
open Erdos634.Laczkovich.L1990F3 (absc mem_absc mem_absc_iff)
open Erdos634.DissectionMap

variable {N : ℕ}

theorem slopeIn_swap (F : Subfield ℝ) (T : Tri) (h : SlopeIn F T) :
    SlopeIn F (mapTri Erdos634.Laczkovich.L1990T1B.swapE T) := by
  intro j k hjk
  have e0 : ∀ m, (mapTri Erdos634.Laczkovich.L1990T1B.swapE T).pts m 0 = T.pts m 1 := by
    intro m
    show (Erdos634.Laczkovich.L1990T1B.swapE (T.pts m)) 0 = _
    rw [Erdos634.Laczkovich.L1990T1B.swapE_apply, Erdos634.Laczkovich.L1990T1B.swapL_zero]
  have e1 : ∀ m, (mapTri Erdos634.Laczkovich.L1990T1B.swapE T).pts m 1 = T.pts m 0 := by
    intro m
    show (Erdos634.Laczkovich.L1990T1B.swapE (T.pts m)) 1 = _
    rw [Erdos634.Laczkovich.L1990T1B.swapE_apply, Erdos634.Laczkovich.L1990T1B.swapL_one]
  simp only [Erdos634.Laczkovich.L1990F2.px, Erdos634.Laczkovich.L1990F2.py, e0, e1] at hjk ⊢
  by_cases hx : T.pts j 0 = T.pts k 0
  · rw [hx, sub_self, zero_div]; exact F.zero_mem
  · have hs := h j k hx
    simp only [Erdos634.Laczkovich.L1990F2.px, Erdos634.Laczkovich.L1990F2.py] at hs
    have := F.inv_mem hs
    rwa [inv_div] at this

/-- **The normalised case of Theorem 2.** -/
theorem normalized_case (RX : RegionDissection N) (hconv : Convex ℝ RX.region) (F : Subfield ℝ)
    (hS : ∀ a ∈ allAngles RX, DirOK F a)
    (hx01 : ∀ y ∈ tilePts RX, 0 ≤ y 0 ∧ y 0 ≤ 1) (h1 : ∃ y ∈ tilePts RX, y 0 = 1)
    (O : Plane) (hO : O ∈ tilePts RX) (hO0 : O 0 = 0) (hO1 : O 1 = 0)
    (t' : Plane) (ht : t' ∈ tilePts RX) (ht0 : t' 0 = 0) (ht1 : t' 1 ≠ 0) :
    ∀ i k, (RX.tile i).pts k 0 ∈ F ∧ (RX.tile i).pts k 1 ∈ F := by
  have hne : O ≠ t' := by
    intro h; apply ht1; rw [← h, hO1]
  have hrel0 := vertical_rel RX hconv O t' hO ht (fun y hy => (hx01 y hy).1) hO0 ht0 hne
  have he00 : (t' - O) 0 = 0 := by simp [hO0, ht0]
  have he01 : (t' - O) 1 ≠ 0 := by simp [hO1, ht1]
  have hsl : ∀ i, SlopeIn F (RX.tile i) := by
    intro i
    refine Erdos634.Laczkovich.L1990T1A.slopeIn_of_rel F (s := mkPt 0 1)
      (by intro h; have := congrArg (fun v : Plane => v 1) h; simp at this)
      (by simp [Subfield.zero_mem]) (by simp [Subfield.one_mem]) (RX.tile i) (fun k => ?_)
    exact rel_of_vert F he00 he01 (Erdos634.Laczkovich.L1990L.dirRel_cot hS (hrel0 i k))
  -- abscissas
  obtain ⟨⟨iO, kO⟩, hqO⟩ := hO
  obtain ⟨y1, ⟨⟨i1, k1⟩, hq1⟩, hy1⟩ := h1
  have hq1' : (RX.tile i1).pts k1 = y1 := hq1
  have hqO' : (RX.tile iO).pts kO = O := hqO
  have hneA : (absc RX).Nonempty := ⟨_, mem_absc RX iO kO⟩
  have hmin : (absc RX).min' hneA = 0 := by
    apply le_antisymm
    · apply Finset.min'_le
      rw [mem_absc_iff]
      exact ⟨iO, kO, by simp only [Erdos634.Laczkovich.L1990F2.px]; rw [hqO', hO0]⟩
    · apply Finset.le_min'
      intro y hy
      obtain ⟨i, k, rfl⟩ := (mem_absc_iff RX y).1 hy
      exact (hx01 _ (mem_tilePts RX i k)).1
  have hmax : (absc RX).max' hneA = 1 := by
    apply le_antisymm
    · apply Finset.max'_le
      intro y hy
      obtain ⟨i, k, rfl⟩ := (mem_absc_iff RX y).1 hy
      exact (hx01 _ (mem_tilePts RX i k)).2
    · apply Finset.le_max'
      rw [mem_absc_iff]
      exact ⟨i1, k1, by simp only [Erdos634.Laczkovich.L1990F2.px]; rw [hq1', hy1]⟩
  have habsc := Erdos634.Laczkovich.L1990F6c.abscissas_in_field RX hconv F hsl hneA
    (by rw [hmin]; exact F.zero_mem) (by rw [hmax]; exact F.one_mem)
  have hxF : ∀ i k, (RX.tile i).pts k 0 ∈ F := fun i k => habsc _ (mem_absc RX i k)
  -- ordinates of the exposed vertices
  have hOmem : O ∈ tilePts RX := ⟨(iO, kO), hqO⟩
  have hOmax : ∀ x ∈ tilePts RX, dp (mkPt (-1) 0) x ≤ dp (mkPt (-1) 0) O := by
    intro x hx
    rw [dp_mkPt, dp_mkPt, hO0]
    have := (hx01 x hx).1
    simp only [mul_zero, add_zero]; linarith
  have hexpo := expo_ordinates RX hconv F hS hsl hxF (t' - O) he00 he01 hrel0 O hOmem
    (by rw [hO1]; exact F.zero_mem) hOmax
  -- ordinates of all vertices, through the swap
  set RY := mapRegionDissection Erdos634.Laczkovich.L1990T1B.swapE RX with hRY
  have hconvY : Convex ℝ RY.region := by
    rw [hRY, mapRegionDissection_region]
    exact convex_image_affine _ hconv
  have hslY : ∀ i, SlopeIn F (RY.tile i) := fun i => slopeIn_swap F _ (hsl i)
  have hpx : ∀ i k, (RY.tile i).pts k 0 = (RX.tile i).pts k 1 := by
    intro i k
    show (Erdos634.Laczkovich.L1990T1B.swapE ((RX.tile i).pts k)) 0 = _
    rw [Erdos634.Laczkovich.L1990T1B.swapE_apply, Erdos634.Laczkovich.L1990T1B.swapL_zero]
  have hneY : (absc RY).Nonempty := ⟨_, mem_absc RY iO kO⟩
  have hymin : (absc RY).min' hneY ∈ F := by
    have hm := Finset.min'_mem _ hneY
    obtain ⟨i, k, hik⟩ := (mem_absc_iff RY _).1 hm
    simp only [Erdos634.Laczkovich.L1990F2.px] at hik
    rw [← hik, hpx]
    apply hexpo
    refine ⟨mkPt 0 (-1), ?_, mem_tilePts RX i k, fun y hy => ?_⟩
    · intro h; have := congrArg (fun v : Plane => v 1) h; simp at this
    · obtain ⟨⟨i', k'⟩, rfl⟩ := hy
      have : (absc RY).min' hneY ≤ (RY.tile i').pts k' 0 := Finset.min'_le _ _ (mem_absc RY i' k')
      rw [dp_mkPt, dp_mkPt]
      simp only [zero_mul, zero_add]
      show -1 * (RX.tile i').pts k' 1 ≤ -1 * (RX.tile i).pts k 1
      rw [← hpx, ← hpx, hik]
      linarith
  have hymax : (absc RY).max' hneY ∈ F := by
    have hm := Finset.max'_mem _ hneY
    obtain ⟨i, k, hik⟩ := (mem_absc_iff RY _).1 hm
    simp only [Erdos634.Laczkovich.L1990F2.px] at hik
    rw [← hik, hpx]
    apply hexpo
    refine ⟨mkPt 0 1, ?_, mem_tilePts RX i k, fun y hy => ?_⟩
    · intro h; have := congrArg (fun v : Plane => v 1) h; simp at this
    · obtain ⟨⟨i', k'⟩, rfl⟩ := hy
      have : (RY.tile i').pts k' 0 ≤ (absc RY).max' hneY := Finset.le_max' _ _ (mem_absc RY i' k')
      rw [dp_mkPt, dp_mkPt]
      simp only [zero_mul, zero_add]
      show 1 * (RX.tile i').pts k' 1 ≤ 1 * (RX.tile i).pts k 1
      rw [← hpx, ← hpx, hik]
      linarith
  have hyF := Erdos634.Laczkovich.L1990F6c.abscissas_in_field RY hconvY F hslY hneY hymin hymax
  intro i k
  refine ⟨hxF i k, ?_⟩
  have h2 : (RY.tile i).pts k 0 ∈ F := hyF _ (mem_absc RY i k)
  rwa [hpx] at h2

end Erdos634.Laczkovich.LaczComb2V

#print axioms Erdos634.Laczkovich.LaczComb2V.normalized_case
