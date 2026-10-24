import Mathlib
import Erdos634.CertCoord
import Erdos634.Draft.LaczComb2VE

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 2 (verbatim) -- part VF: ordinates of the exposed vertices

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 2), Beeson-Zhang.
Formalization debt, not progress on the /goal outcomes.

In the normalised frame (a vertical frontier edge `[O, t']` with `O` the origin, all abscissas of tile vertices in `F`),
every exposed tile vertex has its ordinate in `F` (`expo_ordinates`).  The proof is the boundary chain of the printed
proof (p.285-286), done through `conn`: if some exposed vertex had its ordinate outside `F`, a supporting line would join
an exposed vertex with ordinate in `F` to one without; a non-vertical frontier segment has slope in `F`, and a vertical
one is handled by `vertical_line_in_field`.
-/

namespace Erdos634.Laczkovich.LaczComb2V

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection
open Erdos634.Laczkovich.L1990F5 (SlopeIn)
open Erdos634.Laczkovich.L1990A (DirOK)
open Erdos634.Laczkovich.L1990H (side)
open Erdos634.Laczkovich.L1990G (DirRel dot dirRel_symm dirRel_trans)
open Erdos634.Laczkovich.L1990T1D (allAngles boundary_segment_dirRel_gen region_isClosed_gen)

variable {N : ℕ}

theorem region_dp_le (R : RegionDissection N) (d : Plane) (c : ℝ)
    (h : ∀ y ∈ tilePts R, dp d y ≤ c) : ∀ x ∈ R.region, dp d x ≤ c := by
  intro x hx
  rw [← R.covers] at hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  have hsub : (R.tile i).carrier ⊆ {x | dp d x ≤ c} := by
    show convexHull ℝ (Set.range (R.tile i).pts) ⊆ _
    apply convexHull_min
    · rintro _ ⟨k, rfl⟩; exact h _ (mem_tilePts R i k)
    · intro x hx y hy a b ha hb hab
      simp only [Set.mem_setOf_eq] at *
      rw [dp_comb]
      have e : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_nonneg ha (sub_nonneg.2 hx), mul_nonneg hb (sub_nonneg.2 hy), e]
  exact hsub hi

theorem tilePts_mem_region (R : RegionDissection N) {x : Plane} (hx : x ∈ tilePts R) : x ∈ R.region := by
  obtain ⟨⟨i, k⟩, rfl⟩ := hx
  exact Erdos634.Laczkovich.L1990T1F.tile_vertex_mem_region R i k

theorem rel_of_vert (F : Subfield ℝ) {e w : Plane} (he0 : e 0 = 0) (he1 : e 1 ≠ 0)
    (h : cross e w = 0 ∨ dot e w / cross e w ∈ F) :
    cross (mkPt 0 1) w = 0 ∨ dot (mkPt 0 1) w / cross (mkPt 0 1) w ∈ F := by
  have c1 : cross e w = -(e 1) * w 0 := by simp [cross, he0]
  have d1 : dot e w = e 1 * w 1 := by simp [dot, he0]
  have c2 : cross (mkPt 0 1) w = -w 0 := by simp [cross]
  have d2 : dot (mkPt 0 1) w = w 1 := by simp [dot]
  rcases h with h | h
  · left
    rw [c2]
    rw [c1] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd (neg_eq_zero.mp h) he1
    · rw [h]; simp
  · by_cases hw : w 0 = 0
    · left; rw [c2, hw]; simp
    · right
      rw [c2, d2]
      rw [c1, d1] at h
      have h2 : e 1 * w 1 / (-(e 1) * w 0) = w 1 / -w 0 := by
        field_simp
      rw [h2] at h
      exact h

theorem tilePts_x_mem {R : RegionDissection N} {F : Subfield ℝ} (hxF : ∀ i k, (R.tile i).pts k 0 ∈ F)
    {x : Plane} (hx : x ∈ tilePts R) : x 0 ∈ F := by
  obtain ⟨⟨i, k⟩, rfl⟩ := hx
  exact hxF i k

/-- The vertical frontier edge `[O, t']` is `DirRel` to every tile side. -/
theorem vertical_rel (RX : RegionDissection N) (hconv : Convex ℝ RX.region) (O t' : Plane)
    (hO : O ∈ tilePts RX) (ht : t' ∈ tilePts RX) (hOx : ∀ y ∈ tilePts RX, 0 ≤ y 0)
    (hO0 : O 0 = 0) (ht0 : t' 0 = 0) (hne : O ≠ t') :
    ∀ j l, DirRel (allAngles RX) (t' - O) (side (RX.tile j) l) := by
  intro j l
  have hd : mkPt (-1) 0 ≠ 0 := by
    intro h
    have := congrArg (fun v : Plane => v 0) h
    simp at this
  have hmax : ∀ x ∈ RX.region, dp (mkPt (-1) 0) x ≤ dp (mkPt (-1) 0) O :=
    region_dp_le RX _ _ (fun y hy => by
      rw [dp_mkPt, dp_mkPt, hO0]
      have := hOx y hy
      simp only [mul_zero, add_zero]; linarith)
  have hst : dp (mkPt (-1) 0) t' = dp (mkPt (-1) 0) O := by
    rw [dp_mkPt, dp_mkPt, hO0, ht0]; ring
  have hseg := seg_frontier RX.region (region_isClosed_gen RX) hconv _ hd O t' (tilePts_mem_region RX hO)
    (tilePts_mem_region RX ht) hmax hst
  exact boundary_segment_dirRel_gen RX hconv hne hseg j l

/-- **Ordinates of the exposed tile vertices.** -/
theorem expo_ordinates (RX : RegionDissection N) (hconv : Convex ℝ RX.region) (F : Subfield ℝ)
    (hS : ∀ a ∈ allAngles RX, DirOK F a) (hsl : ∀ i, SlopeIn F (RX.tile i))
    (hxF : ∀ i k, (RX.tile i).pts k 0 ∈ F) (e0 : Plane) (he00 : e0 0 = 0) (he01 : e0 1 ≠ 0)
    (hrel : ∀ j l, DirRel (allAngles RX) e0 (side (RX.tile j) l))
    (O : Plane) (hO : O ∈ tilePts RX) (hO1 : O 1 ∈ F)
    (hOmax : ∀ x ∈ tilePts RX, dp (mkPt (-1) 0) x ≤ dp (mkPt (-1) 0) O) :
    ∀ u ∈ Expo (tilePts RX), u 1 ∈ F := by
  classical
  by_contra hbad
  push Not at hbad
  obtain ⟨u, huE, hu1⟩ := hbad
  have hP := tilePts_finite RX
  have hd1 : mkPt (-1) 0 ≠ 0 := by
    intro h
    have := congrArg (fun v : Plane => v 0) h
    simp at this
  have hOE : O ∈ Expo (tilePts RX) := ⟨mkPt (-1) 0, hd1, hO, hOmax⟩
  obtain ⟨d, hd0, s, hs, t, ht, hms, hmt⟩ := conn (tilePts RX) hP
    {x | x ∈ Expo (tilePts RX) ∧ x 1 ∈ F} (fun x hx => hx.1) ⟨O, hOE, hO1⟩ ⟨u, huE, fun h => hu1 h.2⟩
  have hs1 : s 1 ∈ F := hs.2
  have ht1 : t 1 ∉ F := fun h => ht.2 ⟨ht.1, h⟩
  have hdt : dp d t = dp d s := le_antisymm (hms.2 t hmt.1) (hmt.2 s hms.1)
  have hst : s ≠ t := by
    rintro rfl; exact ht1 hs1
  obtain ⟨⟨i0, k0⟩, hq0⟩ := hms.1
  by_cases hx : s 0 = t 0
  · -- vertical supporting line
    have hd1' : d 1 = 0 := by
      simp only [dp] at hdt
      have h1 : d 1 * (t 1 - s 1) = 0 := by rw [← hx] at hdt; linarith
      rcases mul_eq_zero.mp h1 with h | h
      · exact h
      · exfalso
        apply hst
        ext m; fin_cases m
        · exact hx
        · simp only [Fin.zero_eta, Fin.mk_one]; linarith
    have hd0' : d 0 ≠ 0 := by
      intro h
      apply hd0
      ext m; fin_cases m <;> simp [h, hd1']
    have hside : ∀ i k, 0 ≤ (-(d 0)) * ((RX.tile i).pts k 0 - s 0) := by
      intro i k
      have := hms.2 _ (mem_tilePts RX i k)
      simp only [dp, hd1', zero_mul, add_zero] at this
      linarith
    have h0x : (RX.tile i0).pts k0 0 = s 0 := by rw [show (RX.tile i0).pts k0 = s from hq0]
    have h0y : (RX.tile i0).pts k0 1 ∈ F := by rw [show (RX.tile i0).pts k0 = s from hq0]; exact hs1
    have hall := vertical_line_in_field RX hconv F hsl hxF (-(d 0)) (s 0) (neg_ne_zero.mpr hd0') hside
      i0 k0 h0x h0y
    obtain ⟨⟨i, k⟩, hik⟩ := hmt.1
    have : t 1 ∈ F := by
      rw [← hik]
      exact hall i k (by show (RX.tile i).pts k 0 = s 0; rw [show (RX.tile i).pts k = t from hik]; exact hx.symm)
    exact ht1 this
  · -- non-vertical frontier segment: slope in F
    have hseg := seg_frontier RX.region (region_isClosed_gen RX) hconv d hd0 s t
      (tilePts_mem_region RX hms.1) (tilePts_mem_region RX hmt.1)
      (region_dp_le RX d (dp d s) hms.2) hdt
    have hw := boundary_segment_dirRel_gen RX hconv hst hseg i0 0
    have hside0 := Erdos634.Laczkovich.L1990H.side_ne_zero (RX.tile i0) 0
    have h1 : DirRel (allAngles RX) e0 (t - s) :=
      dirRel_trans hside0 (hrel i0 0) (dirRel_symm hw)
    have h2 := rel_of_vert F he00 he01 (Erdos634.Laczkovich.L1990L.dirRel_cot hS h1)
    have hu0 : (t - s) 0 ≠ 0 := by
      simp only [PiLp.sub_apply]; intro h; exact hx (by linarith)
    have h3 := Erdos634.Laczkovich.L1990T1A.slope_of_rel F (s := mkPt 0 1)
      (by intro h; have := congrArg (fun v : Plane => v 1) h; simp at this)
      (by simp [Subfield.zero_mem]) (by simp [Subfield.one_mem]) h2 hu0
    simp only [PiLp.sub_apply] at h3 hu0
    have hxs : s 0 ∈ F := tilePts_x_mem hxF hms.1
    have hxt : t 0 ∈ F := tilePts_x_mem hxF hmt.1
    have : t 1 = s 1 + ((t 1 - s 1) / (t 0 - s 0)) * (t 0 - s 0) := by
      rw [div_mul_cancel₀ _ hu0]; ring
    rw [this] at ht1
    exact ht1 (F.add_mem hs1 (F.mul_mem h3 (F.sub_mem hxt hxs)))

end Erdos634.Laczkovich.LaczComb2V

#print axioms Erdos634.Laczkovich.LaczComb2V.expo_ordinates
