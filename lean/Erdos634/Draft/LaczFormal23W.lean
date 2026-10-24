import Mathlib
import Erdos634.Draft.LaczFormal1990N
import Erdos634.Draft.LaczFormal1990O
import Erdos634.Draft.LaczFormal1990Q
import Erdos634.Draft.LaczFormal1990L
import Erdos634.Draft.LaczFormal1990R
import Erdos634.Draft.LaczFormal1990F6c

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part W: Theorem 2 for a rectangle tiled by SIMILAR triangles

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorems 1, 2), Beeson-Zhang.

The proofs of `L1990L`/`L1990R` (B2, B1, B3 for a rectangle tiling) use the congruence of the tiles only through
`tile_side_rel : DirRel (modelAngles model) (side T k) (side T l)` (the three sides of one tile are related modulo the angle group of the
model).  Here that fact is the hypothesis `hS : forall i k l, DirRel S (side (R.tile i) k) (side (R.tile i) l)` for a plain
`RegionDissection R` and a set `S` of angles, so that dissections into SIMILAR triangles (equiangular, arbitrary scale) are covered.
`coords_S`: if `R.region = Rect W H` and `W in cotFieldS S`, all vertex coordinates lie in `cotFieldS S`.
(Textual port of `L1990L`, `L1990R` with `C` replaced by `(R, S, hS)`.)
-/

open Erdos634.Laczkovich.L1990G Erdos634.Laczkovich.L1990O
open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.Laczkovich.L1990N
  Erdos634.Laczkovich.L1990H Erdos634.Laczkovich.L1990L Erdos634.Laczkovich.L1990F2
  Erdos634.Laczkovich.L1990R

namespace Erdos634.Laczkovich.L23W

open Erdos634.Laczkovich.L1990J Erdos634.Laczkovich.L1990K Erdos634.Laczkovich.L1990I Erdos634.Laczkovich.L1990Q

/-- the cotangent field of a set of angles -/
noncomputable def cotFieldS (S : Set ℝ) : Subfield ℝ :=
  Subfield.closure (Erdos634.Laczkovich.L1990A.lcot '' S)

theorem S_dirOK (S : Set ℝ) : ∀ a ∈ S, Erdos634.Laczkovich.L1990A.DirOK (cotFieldS S) a :=
  fun a ha => Or.inr (Subfield.subset_closure ⟨a, ha, rfl⟩)

theorem adj_dirRel {N : ℕ} (R : RegionDissection N) (S : Set ℝ)
    (hS : ∀ i k l, DirRel S (side (R.tile i) k) (side (R.tile i) l)) {v w : Fin N}
    (h : Adj R v w) (k l : Fin 3) :
    DirRel S (side (R.tile v) k) (side (R.tile w) l) := by
  obtain ⟨hvw, x, y, hxy, hseg⟩ := h
  obtain ⟨⟨k', hk'⟩, ⟨l', hl'⟩⟩ :=
    contact_parallel (R.interiors_disjoint hvw) (x := x) (y := y) hseg
  have hn : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hcr : cross (side (R.tile v) k') (side (R.tile w) l') = 0 :=
    Erdos634.Geometry.cross_eq_zero_of_common_ker hn hk' hl'
  have a1 := hS v k k'
  have a2 : DirRel S (side (R.tile v) k') (side (R.tile w) l') := dirRel_of_cross hcr
  have a3 := hS w l' l
  exact dirRel_trans (side_ne_zero _ _) (dirRel_trans (side_ne_zero _ _) a1 a2) a3

/-- **B2.**  In a dissection of a convex region by triangles similar to `C.model` (similar pieces, arbitrary scale; not congruent), any two tile sides are
`DirRel` modulo the angle group of the model. -/
theorem sides_dirRel {N : ℕ} (R : RegionDissection N) (S : Set ℝ)
    (hS : ∀ i k l, DirRel S (side (R.tile i) k) (side (R.tile i) l)) (hconv : Convex ℝ R.region)
    (i j : Fin N) (k l : Fin 3) :
    DirRel S (side (R.tile i) k) (side (R.tile j) l) := by
  have hreach := reach_all R hconv i j
  induction hreach generalizing k l with
  | refl => exact hS i k l
  | @step v w hr hadj ih =>
    have hadj' : Adj R v w := by
      rcases hadj with h | h
      · exact h
      · exact h.symm'
    exact dirRel_trans (side_ne_zero (R.tile v) 0) (ih k 0) (adj_dirRel R S hS hadj' 0 l)

theorem region_isClosed {N : ℕ} (R : RegionDissection N) : IsClosed R.region := by
  rw [← R.covers]
  exact isClosed_iUnion_of_finite (fun i => (R.tile i).isCompact.isClosed)

/-- **B2, boundary form.**  A positive-length segment of the frontier of the region (a side of the target
polygon) has a direction related to every tile side. -/
theorem boundary_segment_dirRel {N : ℕ} (R : RegionDissection N) (S : Set ℝ)
    (hS : ∀ i k l, DirRel S (side (R.tile i) k) (side (R.tile i) l)) (hconv : Convex ℝ R.region)
    {x y : Plane} (hxy : x ≠ y) (hseg : segment ℝ x y ⊆ frontier R.region) (j : Fin N) (l : Fin 3) :
    DirRel S (y - x) (side (R.tile j) l) := by
  obtain ⟨i, k, hik⟩ := exists_side_parallel (ι := Fin N) R.tile (x := x) (y := y) (by
    intro t ht
    have hz := hseg (point_mem_segment x y ht)
    have hzR : x + t • (y - x) ∈ R.region := (region_isClosed R).frontier_subset hz
    have hzR' := hzR
    rw [← R.covers] at hzR'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hzR'
    refine ⟨i, hi, fun hint => hz.2 (R.tile_interior_subset i hint)⟩)
  have h1 : DirRel S (y - x) (side (R.tile i) k) := dirRel_of_cross hik
  exact dirRel_trans (side_ne_zero (R.tile i) k) h1 (sides_dirRel R S hS hconv i j k l)


theorem slopeIn_rect {N : ℕ} (R : RegionDissection N) (S : Set ℝ)
    (hS : ∀ i k l, DirRel S (side (R.tile i) k) (side (R.tile i) l)) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hreg : R.region = Rect W H) (j : Fin N) :
    Erdos634.Laczkovich.L1990F5.SlopeIn (cotFieldS S) (R.tile j) := by
  intro a b hab
  have hconv : Convex ℝ R.region := by rw [hreg]; exact convex_Rect W H hW hH
  have hxy : (mkPt 0 0 : Plane) ≠ mkPt 0 H := by
    intro h
    have := congrArg (fun p : Plane => p 1) h
    simp at this; exact hH.ne this
  have hne : a ≠ b := fun h => hab (by rw [h])
  have key : ∀ l, DirRel S (mkPt 0 H - mkPt 0 0) (side (R.tile j) l) := fun l =>
    boundary_segment_dirRel R S hS hconv hxy (by rw [hreg]; exact left_seg_frontier W H hW hH) j l
  have hu0 : (mkPt 0 H - mkPt 0 0 : Plane) 0 = 0 := by simp
  have hu1 : (mkPt 0 H - mkPt 0 0 : Plane) 1 = H := by simp
  have main : ∀ v : Plane, (∃ l, side (R.tile j) l = v) → v 0 ≠ 0 → v 1 / v 0 ∈ cotFieldS S := by
    rintro v ⟨l, rfl⟩ hv0
    rcases dirRel_cot (S_dirOK S) (key l) with h | h
    · exfalso
      simp only [cross, hu0, hu1] at h
      have : H * (side (R.tile j) l) 0 = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact hH.ne' h'
      · exact hv0 h'
    · have hc : cross (mkPt 0 H - mkPt 0 0) (side (R.tile j) l) = -(H * (side (R.tile j) l) 0) := by
        simp [cross, hu0, hu1]
      have hd : dot (mkPt 0 H - mkPt 0 0) (side (R.tile j) l) = H * (side (R.tile j) l) 1 := by
        simp [dot, hu0, hu1]
      rw [hc, hd] at h
      have : (side (R.tile j) l) 1 / (side (R.tile j) l) 0
          = -(H * (side (R.tile j) l) 1 / -(H * (side (R.tile j) l) 0)) := by
        field_simp [hH.ne', hv0]
      rw [this]
      exact (cotFieldS S).neg_mem h
  have hnum : px (R.tile j) a - px (R.tile j) b ≠ 0 := sub_ne_zero.mpr hab
  rcases side_cases (R.tile j) hne with ⟨l, hl⟩ | ⟨l, hl⟩
  · have := main _ ⟨l, hl⟩ (by simpa [px] using hnum)
    simpa [py, px] using this
  · have := main _ ⟨l, hl⟩ (by
      simp only [PiLp.sub_apply]; intro h; apply hnum; simp only [px]; linarith)
    have h2 : (py (R.tile j) a - py (R.tile j) b) / (px (R.tile j) a - px (R.tile j) b)
        = ((R.tile j).pts b - (R.tile j).pts a) 1 / ((R.tile j).pts b - (R.tile j).pts a) 0 := by
      simp only [PiLp.sub_apply, py, px]
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [h2]; exact this



theorem abscissas_all {N : ℕ} (R : RegionDissection N) (S : Set ℝ)
    (hS : ∀ i k l, DirRel S (side (R.tile i) k) (side (R.tile i) l)) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hreg : R.region = Rect W H) (hWF : W ∈ cotFieldS S) (i : Fin N) (k : Fin 3) :
    (R.tile i).pts k 0 ∈ cotFieldS S := by
  classical
  set F := cotFieldS S
  set R := R with hR
  have hconv : Convex ℝ R.region := by
    show Convex ℝ R.region; rw [hreg]; exact convex_Rect W H hW hH
  have hreg' : R.region = Rect W H := hreg
  obtain ⟨l, hl⟩ := exists_chain hreg' hH.le hW.le
  have h0 : (0 : ℝ) ∈ Erdos634.Laczkovich.L1990F3.absc R := by
    rcases Chain.first_or hl with ⟨rfl, h⟩ | ⟨e, _, he⟩
    · exact absurd h.symm hW.ne'
    · rw [Erdos634.Laczkovich.L1990F3.mem_absc_iff]; exact ⟨e.i, e.a, he⟩
  have hW' : W ∈ Erdos634.Laczkovich.L1990F3.absc R := by
    rcases Chain.last_or hl with ⟨_, h⟩ | ⟨e, _, he⟩
    · exact absurd h hW.ne
    · rw [Erdos634.Laczkovich.L1990F3.mem_absc_iff]; exact ⟨e.i, e.b, he⟩
  have hne : (Erdos634.Laczkovich.L1990F3.absc R).Nonempty := ⟨0, h0⟩
  have hbd : ∀ x ∈ Erdos634.Laczkovich.L1990F3.absc R, 0 ≤ x ∧ x ≤ W := by
    intro x hx
    rw [Erdos634.Laczkovich.L1990F3.mem_absc_iff] at hx
    obtain ⟨i, k, rfl⟩ := hx
    exact (vertex_mem_rect hreg' i k).1
  have hmin : (Erdos634.Laczkovich.L1990F3.absc R).min' hne = 0 :=
    le_antisymm (Finset.min'_le _ _ h0) (Finset.le_min' _ _ _ fun x hx => (hbd x hx).1)
  have hmax : (Erdos634.Laczkovich.L1990F3.absc R).max' hne = W :=
    le_antisymm (Finset.max'_le _ _ _ fun x hx => (hbd x hx).2) (Finset.le_max' _ _ hW')
  have := Erdos634.Laczkovich.L1990F6c.abscissas_in_field R hconv F
    (fun j => slopeIn_rect R S hS hW hH hreg j) hne (by rw [hmin]; exact F.zero_mem) (by rw [hmax]; exact hWF)
  exact this _ ((Erdos634.Laczkovich.L1990F3.mem_absc_iff R _).2 ⟨i, k, rfl⟩)



theorem dirRel_swap {S : Set ℝ} {u v : Plane} (h : DirRel S u v) : DirRel S (sw u) (sw v) := by
  obtain ⟨θ, hθ, hr⟩ := h
  refine ⟨-θ, (angleGroup S).neg_mem hθ, ?_⟩
  unfold RotPar at hr ⊢
  have c1 : cross (sw u) (sw v) = - cross u v := by
    simp only [cross, sw_apply0, sw_apply1]; ring
  have c2 : dot (sw u) (sw v) = dot u v := by
    simp only [dot, sw_apply0, sw_apply1]; ring
  rw [c1, c2, Real.cos_neg, Real.sin_neg]
  linarith

theorem hS_swap {N : ℕ} (R : RegionDissection N) (S : Set ℝ)
    (hS : ∀ i k l, DirRel S (side (R.tile i) k) (side (R.tile i) l)) :
    ∀ i k l, DirRel S (side ((swapR R).tile i) k) (side ((swapR R).tile i) l) := by
  intro i k l
  have e : ∀ m : Fin 3, side ((swapR R).tile i) m = sw (side (R.tile i) m) := by
    intro m
    show (swapTri (R.tile i)).pts (m + 1) - (swapTri (R.tile i)).pts m = _
    simp [swapTri_pts, side, map_sub]
  rw [e k, e l]
  exact dirRel_swap (hS i k l)

theorem swapR_region {N : ℕ} (R : RegionDissection N) {W H : ℝ} (h : R.region = Rect W H) :
    (swapR R).region = Rect H W := by
  show sw '' R.region = _
  rw [h, swap_rect]


theorem H_mem_S {N : ℕ} (R : RegionDissection N) (S : Set ℝ)
    (hS : ∀ i k l, DirRel S (side (R.tile i) k) (side (R.tile i) l)) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hreg : R.region = Rect W H) (hWF : W ∈ cotFieldS S) : H ∈ cotFieldS S := by
  classical
  set F := cotFieldS S
  have hreg' : (swapR R).region = Rect H W :=
    swapR_region R hreg
  obtain ⟨l, hl⟩ := exists_chain (R := (swapR R)) hreg' hW.le hH.le
  have hsum := hl.sum_width
  rw [sub_zero] at hsum
  rw [← hsum]
  refine list_sum_mem ?_
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have hok := hl.ok e he
  have hapex := apex_pos hreg' hok
  obtain ⟨hab, hak, hbk, ha, hb, hlt⟩ := hok
  have hi : (swapR R).tile e.i = swapTri (R.tile e.i) := rfl
  simp only [hi, swapTri_pts1, swapTri_pts0] at ha hb hapex
  have hxa : BE.xa (swapR R) e = (R.tile e.i).pts e.a 1 := by
    simp only [BE.xa, hi, swapTri_pts0]
  have hxb : BE.xb (swapR R) e = (R.tile e.i).pts e.b 1 := by
    simp only [BE.xb, hi, swapTri_pts0]
  rw [hxa, hxb]
  have hs := slopeIn_rect R S hS hW hH hreg e.i
  have hkF := abscissas_all R S hS hW hH hreg hWF e.i e.k
  have hdiff : ∀ m : Fin 3, m ≠ e.k → (R.tile e.i).pts m 0 = 0 → (R.tile e.i).pts e.k 1 - (R.tile e.i).pts m 1 ∈ F := by
    intro m hm h0
    have hne : px (R.tile e.i) e.k ≠ px (R.tile e.i) m := by
      simp only [px, h0]; exact hapex.ne'
    have := hs e.k m hne
    simp only [px, py, h0, sub_zero] at this
    have hk0 : (R.tile e.i).pts e.k 0 ≠ 0 := hapex.ne'
    have := F.mul_mem this hkF
    rwa [div_mul_cancel₀ _ hk0] at this
  have h1 := hdiff e.a hak ha
  have h2 := hdiff e.b hbk hb
  have := F.sub_mem h1 h2
  convert this using 1; ring

theorem coords_S {N : ℕ} (R : RegionDissection N) (S : Set ℝ)
    (hS : ∀ i k l, DirRel S (side (R.tile i) k) (side (R.tile i) l)) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hreg : R.region = Rect W H) (hWF : W ∈ cotFieldS S) (i : Fin N) (k : Fin 3) (v : Fin 2) :
    (R.tile i).pts k v ∈ cotFieldS S := by
  fin_cases v
  · exact abscissas_all R S hS hW hH hreg hWF i k
  · have hHF := H_mem_S R S hS hW hH hreg hWF
    have hreg' : (swapR R).region = Rect H W :=
      swapR_region R hreg
    have := abscissas_all (swapR R) S (hS_swap R S hS) hH hW hreg' hHF i k
    simpa [swapR, swapTri_pts0, cotFieldS] using this


end Erdos634.Laczkovich.L23W
