import Mathlib
import Erdos634.Draft.LaczFormal1990N
import Erdos634.Draft.LaczFormal1990O
import Erdos634.Draft.LaczFormal1990Q
import Erdos634.Draft.LaczFormal1990L
import Erdos634.Draft.LaczFormal1990F6c

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.9 (B4), part R: coordinates of a rectangle tiling lie in the cotangent field

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorems 1, 2; DCG 48 (2012), Lemma 3.9), Beeson-Zhang.
For a `CongruentRegionDissection` of `Rect W H` with `W` in `F = cotFieldOf model`: slopes of tile sides lie in `F`
(`slopeIn_rect`, from the vertical boundary side via B2), every vertex abscissa lies in `F` (`abscissas_all`, B1 =
`L1990F6c.abscissas_in_field`), `H` lies in `F` (`H_mem`, boundary chain on the left side via the coordinate swap),
and then every vertex coordinate lies in `F` (`coords_in_cotField`; ordinates by B1 on the swapped dissection).
This discharges `h_chain`/`hnorm` for the rectangle case without any open hypothesis beyond `W in F`.
-/

open Erdos634.Laczkovich.L1990G Erdos634.Laczkovich.L1990O
open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.Laczkovich.L1990N
  Erdos634.Laczkovich.L1990H Erdos634.Laczkovich.L1990L Erdos634.Laczkovich.L1990F2

namespace Erdos634.Laczkovich.L1990R

theorem frontier_of_escape {S : Set Plane} (hS : IsClosed S) {z : Plane} (hz : z ∈ S)
    (h : ∀ ε > 0, ∃ w, dist w z < ε ∧ w ∉ S) : z ∈ frontier S := by
  refine ⟨hS.closure_eq.symm ▸ hz, fun hint => ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hint
  obtain ⟨w, hw, hwS⟩ := h ε hε
  exact hwS (interior_subset (hball (Metric.mem_ball.mpr hw)))

theorem isClosed_Rect (W H : ℝ) : IsClosed (Rect W H) := by
  have : Rect W H = ⋂ k : Fin 4, {z : Plane | match k with
      | 0 => 0 ≤ z 0 | 1 => z 0 ≤ W | 2 => 0 ≤ z 1 | 3 => z 1 ≤ H} := by
    ext z; simp [Rect, Fin.forall_fin_succ, and_assoc]
  rw [this]
  refine isClosed_iInter fun k => ?_
  fin_cases k
  · exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)
  · exact isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const
  · exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)
  · exact isClosed_le (PiLp.continuous_apply 2 _ 1) continuous_const

theorem left_seg_frontier (W H : ℝ) (hW : 0 < W) (hH : 0 < H) :
    segment ℝ (mkPt 0 0) (mkPt 0 H) ⊆ frontier (Rect W H) := by
  intro z hz
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  have h0 : (s • mkPt 0 0 + t • mkPt 0 H) 0 = 0 := by simp [PiLp.add_apply, PiLp.smul_apply]
  have h1 : (s • mkPt 0 0 + t • mkPt 0 H) 1 = t * H := by simp [PiLp.add_apply, PiLp.smul_apply]
  refine frontier_of_escape (isClosed_Rect W H) ⟨by rw [h0], by rw [h0]; exact hW.le, by rw [h1]; positivity,
    by rw [h1]; nlinarith⟩ (fun ε hε => ?_)
  refine ⟨(s • mkPt 0 0 + t • mkPt 0 H) - (ε / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ?_, ?_⟩
  · rw [dist_eq_norm]; simp [norm_smul, abs_of_pos hε]; linarith
  · intro hmem
    have := hmem.1
    simp [PiLp.sub_apply, h0] at this
    linarith

theorem bottom_seg_frontier (W H : ℝ) (hW : 0 < W) (hH : 0 < H) :
    segment ℝ (mkPt 0 0) (mkPt W 0) ⊆ frontier (Rect W H) := by
  intro z hz
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  have h0 : (s • mkPt 0 0 + t • mkPt W 0) 0 = t * W := by simp [PiLp.add_apply, PiLp.smul_apply]
  have h1 : (s • mkPt 0 0 + t • mkPt W 0) 1 = 0 := by simp [PiLp.add_apply, PiLp.smul_apply]
  refine frontier_of_escape (isClosed_Rect W H) ⟨by rw [h0]; positivity, by rw [h0]; nlinarith, by rw [h1],
    by rw [h1]; exact hH.le⟩ (fun ε hε => ?_)
  refine ⟨(s • mkPt 0 0 + t • mkPt W 0) - (ε / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ), ?_, ?_⟩
  · rw [dist_eq_norm]; simp [norm_smul, abs_of_pos hε]; linarith
  · intro hmem
    have := hmem.2.2.1
    simp [PiLp.sub_apply, h1] at this
    linarith


theorem convex_Rect (W H : ℝ) (hW : 0 < W) (hH : 0 < H) : Convex ℝ (Rect W H) := by
  rw [← RectI_eq_Rect W H hW hH]; exact convex_RectI W H

theorem side_cases (T : Tri) {j k : Fin 3} (h : j ≠ k) :
    (∃ l, side T l = T.pts j - T.pts k) ∨ (∃ l, side T l = T.pts k - T.pts j) := by
  have : ∀ j k : Fin 3, j ≠ k → k = j + 1 ∨ j = k + 1 := by decide
  rcases this j k h with hk | hj
  · right; exact ⟨j, by simp [side, hk]⟩
  · left; exact ⟨k, by simp [side, hj]⟩

theorem slopeIn_rect {N : ℕ} (C : CongruentRegionDissection N) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hreg : C.region = Rect W H) (j : Fin N) :
    Erdos634.Laczkovich.L1990F5.SlopeIn (cotFieldOf C.model) (C.tile j) := by
  intro a b hab
  have hconv : Convex ℝ C.region := by rw [hreg]; exact convex_Rect W H hW hH
  have hxy : (mkPt 0 0 : Plane) ≠ mkPt 0 H := by
    intro h
    have := congrArg (fun p : Plane => p 1) h
    simp at this; exact hH.ne this
  have hne : a ≠ b := fun h => hab (by rw [h])
  have key : ∀ l, DirRel (modelAngles C.model) (mkPt 0 H - mkPt 0 0) (side (C.tile j) l) := fun l =>
    boundary_segment_dirRel C hconv hxy (by rw [hreg]; exact left_seg_frontier W H hW hH) j l
  have hu0 : (mkPt 0 H - mkPt 0 0 : Plane) 0 = 0 := by simp
  have hu1 : (mkPt 0 H - mkPt 0 0 : Plane) 1 = H := by simp
  have main : ∀ v : Plane, (∃ l, side (C.tile j) l = v) → v 0 ≠ 0 → v 1 / v 0 ∈ cotFieldOf C.model := by
    rintro v ⟨l, rfl⟩ hv0
    rcases dirRel_cot (modelAngles_dirOK C.model) (key l) with h | h
    · exfalso
      simp only [cross, hu0, hu1] at h
      have : H * (side (C.tile j) l) 0 = 0 := by linarith
      rcases mul_eq_zero.mp this with h' | h'
      · exact hH.ne' h'
      · exact hv0 h'
    · have hc : cross (mkPt 0 H - mkPt 0 0) (side (C.tile j) l) = -(H * (side (C.tile j) l) 0) := by
        simp [cross, hu0, hu1]
      have hd : dot (mkPt 0 H - mkPt 0 0) (side (C.tile j) l) = H * (side (C.tile j) l) 1 := by
        simp [dot, hu0, hu1]
      rw [hc, hd] at h
      have : (side (C.tile j) l) 1 / (side (C.tile j) l) 0
          = -(H * (side (C.tile j) l) 1 / -(H * (side (C.tile j) l) 0)) := by
        field_simp [hH.ne', hv0]
      rw [this]
      exact (cotFieldOf C.model).neg_mem h
  have hnum : px (C.tile j) a - px (C.tile j) b ≠ 0 := sub_ne_zero.mpr hab
  rcases side_cases (C.tile j) hne with ⟨l, hl⟩ | ⟨l, hl⟩
  · have := main _ ⟨l, hl⟩ (by simpa [px] using hnum)
    simpa [py, px] using this
  · have := main _ ⟨l, hl⟩ (by
      simp only [PiLp.sub_apply]; intro h; apply hnum; simp only [px]; linarith)
    have h2 : (py (C.tile j) a - py (C.tile j) b) / (px (C.tile j) a - px (C.tile j) b)
        = ((C.tile j).pts b - (C.tile j).pts a) 1 / ((C.tile j).pts b - (C.tile j).pts a) 0 := by
      simp only [PiLp.sub_apply, py, px]
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [h2]; exact this


theorem Chain.last_or {N : ℕ} {R : RegionDissection N} {W u : ℝ} {l : List (BE N)} (h : Chain R W u l) :
    (l = [] ∧ u = W) ∨ ∃ e ∈ l, e.xb R = W := by
  induction h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons e l' he _ ih =>
    rcases ih with ⟨rfl, h2⟩ | ⟨e', he', h2⟩
    · exact Or.inr ⟨e, by simp, h2⟩
    · exact Or.inr ⟨e', by simp [he'], h2⟩

theorem Chain.first_or {N : ℕ} {R : RegionDissection N} {W u : ℝ} {l : List (BE N)} (h : Chain R W u l) :
    (l = [] ∧ u = W) ∨ ∃ e, e ∈ l ∧ e.xa R = u := by
  cases h with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | cons e l' he _ => exact Or.inr ⟨e, by simp, rfl⟩

theorem abscissas_all {N : ℕ} (C : CongruentRegionDissection N) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hreg : C.region = Rect W H) (hWF : W ∈ cotFieldOf C.model) (i : Fin N) (k : Fin 3) :
    (C.tile i).pts k 0 ∈ cotFieldOf C.model := by
  classical
  set F := cotFieldOf C.model
  set R := C.toRegionDissection with hR
  have hconv : Convex ℝ R.region := by
    show Convex ℝ C.region; rw [hreg]; exact convex_Rect W H hW hH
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
    (fun j => slopeIn_rect C hW hH hreg j) hne (by rw [hmin]; exact F.zero_mem) (by rw [hmax]; exact hWF)
  exact this _ ((Erdos634.Laczkovich.L1990F3.mem_absc_iff R _).2 ⟨i, k, rfl⟩)


theorem H_mem {N : ℕ} (C : CongruentRegionDissection N) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hreg : C.region = Rect W H) (hWF : W ∈ cotFieldOf C.model) : H ∈ cotFieldOf C.model := by
  classical
  set F := cotFieldOf C.model
  have hreg' : (Erdos634.Laczkovich.L1990Q.swapC C).toRegionDissection.region = Rect H W :=
    Erdos634.Laczkovich.L1990Q.swapC_region C hreg
  obtain ⟨l, hl⟩ := exists_chain (R := (Erdos634.Laczkovich.L1990Q.swapC C).toRegionDissection) hreg' hW.le hH.le
  have hsum := hl.sum_width
  rw [sub_zero] at hsum
  rw [← hsum]
  refine list_sum_mem ?_
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have hok := hl.ok e he
  have hapex := apex_pos hreg' hok
  obtain ⟨hab, hak, hbk, ha, hb, hlt⟩ := hok
  have hi : (Erdos634.Laczkovich.L1990Q.swapC C).toRegionDissection.tile e.i = Erdos634.Laczkovich.L1990Q.swapTri (C.tile e.i) := rfl
  simp only [hi, Erdos634.Laczkovich.L1990Q.swapTri_pts1, Erdos634.Laczkovich.L1990Q.swapTri_pts0] at ha hb hapex
  have hxa : BE.xa (Erdos634.Laczkovich.L1990Q.swapC C).toRegionDissection e = (C.tile e.i).pts e.a 1 := by
    simp only [BE.xa, hi, Erdos634.Laczkovich.L1990Q.swapTri_pts0]
  have hxb : BE.xb (Erdos634.Laczkovich.L1990Q.swapC C).toRegionDissection e = (C.tile e.i).pts e.b 1 := by
    simp only [BE.xb, hi, Erdos634.Laczkovich.L1990Q.swapTri_pts0]
  rw [hxa, hxb]
  have hs := slopeIn_rect C hW hH hreg e.i
  have hkF := abscissas_all C hW hH hreg hWF e.i e.k
  have hdiff : ∀ m : Fin 3, m ≠ e.k → (C.tile e.i).pts m 0 = 0 → (C.tile e.i).pts e.k 1 - (C.tile e.i).pts m 1 ∈ F := by
    intro m hm h0
    have hne : px (C.tile e.i) e.k ≠ px (C.tile e.i) m := by
      simp only [px, h0]; exact hapex.ne'
    have := hs e.k m hne
    simp only [px, py, h0, sub_zero] at this
    have hk0 : (C.tile e.i).pts e.k 0 ≠ 0 := hapex.ne'
    have := F.mul_mem this hkF
    rwa [div_mul_cancel₀ _ hk0] at this
  have h1 := hdiff e.a hak ha
  have h2 := hdiff e.b hbk hb
  have := F.sub_mem h1 h2
  convert this using 1; ring

theorem coords_in_cotField {N : ℕ} (C : CongruentRegionDissection N) {W H : ℝ} (hW : 0 < W) (hH : 0 < H)
    (hreg : C.region = Rect W H) (hWF : W ∈ cotFieldOf C.model) (i : Fin N) (k : Fin 3) (v : Fin 2) :
    (C.tile i).pts k v ∈ cotFieldOf C.model := by
  fin_cases v
  · exact abscissas_all C hW hH hreg hWF i k
  · have hHF := H_mem C hW hH hreg hWF
    have hreg' : (Erdos634.Laczkovich.L1990Q.swapC C).region = Rect H W :=
      Erdos634.Laczkovich.L1990Q.swapC_region C hreg
    have := abscissas_all (Erdos634.Laczkovich.L1990Q.swapC C) hH hW hreg' hHF i k
    simpa [Erdos634.Laczkovich.L1990Q.swapC, Erdos634.Laczkovich.L1990Q.swapR,
      Erdos634.Laczkovich.L1990Q.swapTri_pts0, cotFieldOf] using this

end Erdos634.Laczkovich.L1990R
