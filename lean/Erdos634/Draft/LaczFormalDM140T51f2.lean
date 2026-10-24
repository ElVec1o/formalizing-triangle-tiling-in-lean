import Mathlib
import Erdos634.Draft.LaczFormal23W
import Erdos634.Draft.LaczFormal1990F6c
import Erdos634.Draft.LaczFormalDM140T51f1

/-!
# Laczkovich, Discrete Math. 140 (1995) Thm 5.1, ingredient C2 (generic part): coordinates of a dissection of a convex region by similar pieces

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Thm 2 / Lemma 3; DM 140 (1995) Thm 5.1), Beeson-Zhang.

`coords_conv_base`: let `R` be a `RegionDissection` of a convex region whose tiles satisfy `hS` (the three sides of every tile are `DirRel S`),
and suppose the frontier contains a HORIZONTAL segment (a side of the target on the x-axis).  If the minimum and maximum abscissa and the
minimum and maximum ordinate of the tile vertices (all attained) lie in `cotFieldS S`, then every tile-vertex coordinate lies in `cotFieldS S`.
This is the triangle analogue of `L23W.coords_S` (there min/max were `0, W` and `0, H` of the rectangle); the base-segment slope argument is
the same as `slopeIn_rect` with the vertical left side replaced by a horizontal side (the slope `v1/v0` is then the inverse cotangent).
Witness: the unit square cut by its diagonal (trivial dissection), see `coords_witness`.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.Laczkovich.L1990G Erdos634.Laczkovich.L1990H
  Erdos634.Laczkovich.L1990L Erdos634.Laczkovich.L1990N Erdos634.Laczkovich.L1990Q Erdos634.Laczkovich.L1990R
  Erdos634.Laczkovich.L23W Erdos634.Laczkovich.L1990F2

namespace Erdos634.Draft.LaczFormal.T51f2

variable {N : ℕ}

theorem slope_of_sides (F : Subfield ℝ) (T : Tri)
    (h0 : ∀ l : Fin 3, side T l 0 ≠ 0 → side T l 1 / side T l 0 ∈ F) :
    Erdos634.Laczkovich.L1990F5.SlopeIn F T := by
  intro a b hab
  have hne : a ≠ b := fun h => hab (by rw [h])
  have hnum : px T a - px T b ≠ 0 := sub_ne_zero.mpr hab
  rcases side_cases T hne with ⟨l, hl⟩ | ⟨l, hl⟩
  · have := h0 l (by rw [hl]; simpa [px] using hnum)
    rw [hl] at this
    simpa [py, px] using this
  · have := h0 l (by
      rw [hl]; simp only [PiLp.sub_apply]; intro h; apply hnum; simp only [px]; linarith)
    rw [hl] at this
    have h2 : (py T a - py T b) / (px T a - px T b) = (T.pts b - T.pts a) 1 / (T.pts b - T.pts a) 0 := by
      simp only [PiLp.sub_apply, py, px]
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [h2]; exact this

theorem side_swap (T : Tri) (l : Fin 3) (v : Fin 2) :
    side (swapTri T) l v = side T l (1 - v) := by
  unfold side
  fin_cases v
  · simp [sw_apply0, sw_apply1]
  · simp [sw_apply0, sw_apply1]

theorem side_slopes {S : Set ℝ} {w : ℝ} (hw : w ≠ 0) {v : Plane} (key : DirRel S (mkPt w 0) v) :
    (v 0 ≠ 0 → v 1 / v 0 ∈ cotFieldS S) ∧ (v 1 ≠ 0 → v 0 / v 1 ∈ cotFieldS S) := by
  have hc : cross (mkPt w 0) v = w * v 1 := by simp [cross]
  have hd : dot (mkPt w 0) v = w * v 0 := by simp [dot]
  rcases dirRel_cot (S_dirOK S) key with h | h
  · rw [hc] at h
    have : v 1 = 0 := by
      rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hw
      · exact h'
    refine ⟨fun _ => ?_, fun h1 => absurd this h1⟩
    rw [this, zero_div]; exact (cotFieldS S).zero_mem
  · rw [hc, hd] at h
    have e : ∀ a b : ℝ, w * a / (w * b) = a / b := fun a b => by
      by_cases hb : b = 0
      · simp [hb]
      · field_simp
    rw [e] at h
    refine ⟨fun h0 => ?_, fun _ => h⟩
    by_cases h1 : v 1 = 0
    · rw [h1, zero_div]; exact (cotFieldS S).zero_mem
    · have := (cotFieldS S).inv_mem h
      rwa [inv_div] at this

theorem coords_conv_base (R : RegionDissection N) (S : Set ℝ)
    (hS : ∀ i k l, DirRel S (side (R.tile i) k) (side (R.tile i) l)) (hconv : Convex ℝ R.region)
    {x y : Plane} (hxy : x ≠ y) (hu1 : (y - x) 1 = 0)
    (hseg : segment ℝ x y ⊆ frontier R.region)
    {xlo xhi ylo yhi : ℝ}
    (hxlo : xlo ∈ cotFieldS S) (hxhi : xhi ∈ cotFieldS S) (hylo : ylo ∈ cotFieldS S) (hyhi : yhi ∈ cotFieldS S)
    (hxlo' : ∀ i k, xlo ≤ (R.tile i).pts k 0) (hxhi' : ∀ i k, (R.tile i).pts k 0 ≤ xhi)
    (hylo' : ∀ i k, ylo ≤ (R.tile i).pts k 1) (hyhi' : ∀ i k, (R.tile i).pts k 1 ≤ yhi)
    (hxlo'' : ∃ i k, (R.tile i).pts k 0 = xlo) (hxhi'' : ∃ i k, (R.tile i).pts k 0 = xhi)
    (hylo'' : ∃ i k, (R.tile i).pts k 1 = ylo) (hyhi'' : ∃ i k, (R.tile i).pts k 1 = yhi)
    (i : Fin N) (k : Fin 3) (v : Fin 2) : (R.tile i).pts k v ∈ cotFieldS S := by
  classical
  set F := cotFieldS S
  have hw : (y - x) 0 ≠ 0 := by
    intro h; apply hxy
    ext m; fin_cases m
    · have := sub_eq_zero.mp (by simpa using h : y 0 - x 0 = 0); simpa using this.symm
    · have := sub_eq_zero.mp (by simpa using hu1 : y 1 - x 1 = 0); simpa using this.symm
  have hvec : (y - x : Plane) = mkPt ((y - x) 0) 0 := by
    ext m; fin_cases m
    · simp [mkPt]
    · simp [mkPt, hu1]
  have key : ∀ j l, DirRel S (mkPt ((y - x) 0) 0) (side (R.tile j) l) := fun j l => by
    have := boundary_segment_dirRel R S hS hconv hxy hseg j l
    rwa [hvec] at this
  have hsl := fun j l => side_slopes hw (key j l)
  have hslope : ∀ j, Erdos634.Laczkovich.L1990F5.SlopeIn F (R.tile j) := fun j =>
    slope_of_sides F _ (fun l => (hsl j l).1)
  have hslope' : ∀ j, Erdos634.Laczkovich.L1990F5.SlopeIn F ((swapR R).tile j) := fun j =>
    slope_of_sides F _ (fun l h => by
      show side (swapTri (R.tile j)) l 1 / side (swapTri (R.tile j)) l 0 ∈ F
      rw [side_swap, side_swap]
      have h' : side (R.tile j) l (1 - 0) ≠ 0 := by
        have := h; rw [show ((swapR R).tile j) = swapTri (R.tile j) from rfl, side_swap] at this; exact this
      simpa using (hsl j l).2 (by simpa using h'))
  have hconv' : Convex ℝ (swapR R).region := hconv.linear_image sw.toLinearEquiv.toLinearMap
  have hmemx : ∀ q : ℝ, q ∈ Erdos634.Laczkovich.L1990F3.absc R ↔ ∃ i k, px (R.tile i) k = q :=
    Erdos634.Laczkovich.L1990F3.mem_absc_iff R
  have hmemy : ∀ q : ℝ, q ∈ Erdos634.Laczkovich.L1990F3.absc (swapR R) ↔ ∃ i k, px ((swapR R).tile i) k = q :=
    Erdos634.Laczkovich.L1990F3.mem_absc_iff (swapR R)
  fin_cases v
  · have hne : (Erdos634.Laczkovich.L1990F3.absc R).Nonempty := ⟨xlo, (hmemx _).2 (by simpa [px] using hxlo'')⟩
    have hmin : (Erdos634.Laczkovich.L1990F3.absc R).min' hne = xlo :=
      le_antisymm (Finset.min'_le _ _ ((hmemx _).2 (by simpa [px] using hxlo'')))
        (Finset.le_min' _ _ _ fun q hq => by obtain ⟨i, k, rfl⟩ := (hmemx _).1 hq; exact hxlo' i k)
    have hmax : (Erdos634.Laczkovich.L1990F3.absc R).max' hne = xhi :=
      le_antisymm (Finset.max'_le _ _ _ fun q hq => by obtain ⟨i, k, rfl⟩ := (hmemx _).1 hq; exact hxhi' i k)
        (Finset.le_max' _ _ ((hmemx _).2 (by simpa [px] using hxhi'')))
    have := Erdos634.Laczkovich.L1990F6c.abscissas_in_field R hconv F hslope hne (by rw [hmin]; exact hxlo)
      (by rw [hmax]; exact hxhi)
    exact this _ ((hmemx _).2 ⟨i, k, rfl⟩)
  · have hylo3 : ∃ i k, px ((swapR R).tile i) k = ylo := by
      obtain ⟨i, k, h⟩ := hylo''; exact ⟨i, k, by simpa [px, swapR, swapTri_pts0] using h⟩
    have hyhi3 : ∃ i k, px ((swapR R).tile i) k = yhi := by
      obtain ⟨i, k, h⟩ := hyhi''; exact ⟨i, k, by simpa [px, swapR, swapTri_pts0] using h⟩
    have hne : (Erdos634.Laczkovich.L1990F3.absc (swapR R)).Nonempty := ⟨ylo, (hmemy _).2 hylo3⟩
    have hmin : (Erdos634.Laczkovich.L1990F3.absc (swapR R)).min' hne = ylo :=
      le_antisymm (Finset.min'_le _ _ ((hmemy _).2 hylo3))
        (Finset.le_min' _ _ _ fun q hq => by
          obtain ⟨i, k, rfl⟩ := (hmemy _).1 hq
          simpa [px, swapR, swapTri_pts0] using hylo' i k)
    have hmax : (Erdos634.Laczkovich.L1990F3.absc (swapR R)).max' hne = yhi :=
      le_antisymm (Finset.max'_le _ _ _ fun q hq => by
          obtain ⟨i, k, rfl⟩ := (hmemy _).1 hq
          simpa [px, swapR, swapTri_pts0] using hyhi' i k)
        (Finset.le_max' _ _ ((hmemy _).2 hyhi3))
    have := Erdos634.Laczkovich.L1990F6c.abscissas_in_field (swapR R) hconv' F hslope' hne
      (by rw [hmin]; exact hylo) (by rw [hmax]; exact hyhi)
    have h2 := this _ ((hmemy _).2 ⟨i, k, rfl⟩)
    simpa [px, swapR, swapTri_pts0] using h2

end Erdos634.Draft.LaczFormal.T51f2
