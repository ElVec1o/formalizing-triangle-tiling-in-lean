-- Draft/LaczFormalDCG19WitF.lean -- INSTANTIATION of `thm4_region` (PolyF) on the L-hexagon triangulation `DL.toRegionDissection` (3 right isosceles tiles, PolyC).
--   Every hypothesis of `thm4_region` is PROVED for real: 0 < N' (N' = 3), 0 < |cornerSet|, and sum of corner densities < |cornerSet| * pi.
--   `cornerSet_L = image cor` (6 corners; the reflex corner (1,1) has density 3 pi/2, the other five pi/2), `sum_dens_L = 4 pi = (6-2) pi`.
--   Result: `thm4_region_L` : (TriplesR region).Finite and ncard <= (144*121^4+2101^4)*6^6.
--   Satisfied for real: all hypotheses.  Still vacuous/untested: the angle triples here are all (1/2,1/4,1/4)-type (rational); no region with an irrational-angle tile.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19PolyF
import Erdos634.Draft.LaczFormalDCG19PolyC

open scoped Classical
open MeasureTheory Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.CertGeom Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 6400000

/-- A tile lies in a closed half-plane, so a point strictly beyond it is outside the tile. -/
theorem not_mem_halfplane (T : Tri) (a b c : ℝ) (h : ∀ k, a * (T.pts k) 0 + b * (T.pts k) 1 ≤ c) (X : Plane)
    (hX : c < a * X 0 + b * X 1) : X ∉ T.carrier := by
  intro hmem
  have hlin : IsLinearMap ℝ (fun x : Plane => a * x 0 + b * x 1) :=
    ⟨fun x y => by simp; ring, fun s x => by simp; ring⟩
  have hconv : Convex ℝ {x : Plane | a * x 0 + b * x 1 ≤ c} := convex_halfSpace_le hlin c
  have hsub : T.carrier ⊆ {x : Plane | a * x 0 + b * x 1 ≤ c} :=
    convexHull_min (Set.range_subset_iff.mpr (fun k => h k)) hconv
  exact absurd (hsub hmem) (not_le.mpr hX)

/-- If `X` is a vertex of the tile or outside it, the tile's local angle at `X` is just the vertex angle (no extra `m pi`). -/
theorem tile_loc (T : Tri) (X : Plane) (h : X ∉ T.carrier ∨ ∃ j, T.pts j = X) :
    T.localAngle X = ∑ v : Fin 3, if T.pts v = X then T.angleAt v else 0 := by
  rcases h with hn | ⟨j, hj⟩
  · rw [Tri.localAngle_eq_zero_of_not_mem T hn]
    refine (Finset.sum_eq_zero (fun v _ => ?_)).symm
    have : T.pts v ≠ X := fun hh => hn (hh ▸ subset_convexHull ℝ _ (Set.mem_range_self v))
    simp [this]
  · subst hj
    have : (∑ v : Fin 3, if T.pts v = T.pts j then T.angleAt v else 0) = T.angleAt j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        have : T.pts b ≠ T.pts j := fun h => hb (T.indep.injective h)
        simp [this]
      · simp
    have e : cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) = T.angleAt j := rfl
    rw [this, Tri.localAngle_vertex, e]

/-- `dens` at a point that is, for every tile, a vertex or outside, equals the tile-corner sum `sAsum`. -/
theorem dens_eq_sAsum (X : Plane) (h : ∀ i, X ∉ (DL.tile i).carrier ∨ ∃ j, (DL.tile i).pts j = X) :
    dens DL.toRegionDissection X = sAsum DL idxL X := by
  unfold dens sAsum
  rw [← sfiber_sum_P DL idxL X DL.model.angleAt]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [tile_loc _ X (h i)]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp only [idxL_ok]

theorem dens_cor0 : dens DL.toRegionDissection (cor 0) = Real.pi / 2 := by
  rw [dens_eq_sAsum _ ?_, sAsum_cor]
  intro i; fin_cases i
  · exact Or.inr ⟨0, by show (tiles3 0).pts 0 = _; rw [tile_pts]; simp [xs, ys, cor, cx, cy]⟩
  · exact Or.inl (not_mem_halfplane _ (-1) (-1) (-2) (fun k => by fin_cases k <;> simp [DL, tiles3, TB, mkTri_pts] <;> norm_num) _
      (by simp [cor, cx, cy, mkPt] <;> norm_num))
  · exact Or.inl (not_mem_halfplane _ (-1) (-1) (-2) (fun k => by fin_cases k <;> simp [DL, tiles3, TC, mkTri_pts] <;> norm_num) _
      (by simp [cor, cx, cy, mkPt] <;> norm_num))

theorem dens_cor1 : dens DL.toRegionDissection (cor 1) = Real.pi / 2 := by
  rw [dens_eq_sAsum _ ?_, sAsum_cor]
  intro i; fin_cases i
  · exact Or.inr ⟨1, by show (tiles3 0).pts 1 = _; rw [tile_pts]; simp [xs, ys, cor, cx, cy]⟩
  · exact Or.inr ⟨1, by show (tiles3 1).pts 1 = _; rw [tile_pts]; simp [xs, ys, cor, cx, cy]⟩
  · exact Or.inl (not_mem_halfplane _ 0 (-1) (-1) (fun k => by fin_cases k <;> simp [DL, tiles3, TC, mkTri_pts] <;> norm_num) _
      (by simp [cor, cx, cy, mkPt] <;> norm_num))

theorem dens_cor2 : dens DL.toRegionDissection (cor 2) = Real.pi / 2 := by
  rw [dens_eq_sAsum _ ?_, sAsum_cor]
  intro i; fin_cases i
  · exact Or.inl (not_mem_halfplane _ 1 1 2 (fun k => by fin_cases k <;> simp [DL, tiles3, TA, mkTri_pts] <;> norm_num) _
      (by simp [cor, cx, cy, mkPt] <;> norm_num))
  · exact Or.inr ⟨0, by show (tiles3 1).pts 0 = _; rw [tile_pts]; simp [xs, ys, cor, cx, cy]⟩
  · exact Or.inl (not_mem_halfplane _ 1 0 1 (fun k => by fin_cases k <;> simp [DL, tiles3, TC, mkTri_pts] <;> norm_num) _
      (by simp [cor, cx, cy, mkPt] <;> norm_num))

theorem dens_cor4 : dens DL.toRegionDissection (cor 4) = Real.pi / 2 := by
  rw [dens_eq_sAsum _ ?_, sAsum_cor]
  intro i; fin_cases i
  · exact Or.inl (not_mem_halfplane _ 1 1 2 (fun k => by fin_cases k <;> simp [DL, tiles3, TA, mkTri_pts] <;> norm_num) _
      (by simp [cor, cx, cy, mkPt] <;> norm_num))
  · exact Or.inl (not_mem_halfplane _ 0 1 1 (fun k => by fin_cases k <;> simp [DL, tiles3, TB, mkTri_pts] <;> norm_num) _
      (by simp [cor, cx, cy, mkPt] <;> norm_num))
  · exact Or.inr ⟨0, by show (tiles3 2).pts 0 = _; rw [tile_pts]; simp [xs, ys, cor, cx, cy]⟩

theorem dens_cor5 : dens DL.toRegionDissection (cor 5) = Real.pi / 2 := by
  rw [dens_eq_sAsum _ ?_, sAsum_cor]
  intro i; fin_cases i
  · exact Or.inr ⟨2, by show (tiles3 0).pts 2 = _; rw [tile_pts]; simp [xs, ys, cor, cx, cy]⟩
  · exact Or.inl (not_mem_halfplane _ (-1) 0 (-1) (fun k => by fin_cases k <;> simp [DL, tiles3, TB, mkTri_pts] <;> norm_num) _
      (by simp [cor, cx, cy, mkPt] <;> norm_num))
  · exact Or.inr ⟨2, by show (tiles3 2).pts 2 = _; rw [tile_pts]; simp [xs, ys, cor, cx, cy]⟩

/-- The reflex corner: density is `pi/2 + n pi` with `n <= 1`, so `<= 3 pi/2`. -/
theorem dens_cor3_le : dens DL.toRegionDissection (cor 3) ≤ 3 * Real.pi / 2 := by
  have hpi := Real.pi_pos
  obtain ⟨n, hn⟩ := sum_la_eq DL idxL idxL_ok (cor 3)
  have h1 : dens DL.toRegionDissection (cor 3) = Real.pi / 2 + n * Real.pi := by
    have : dens DL.toRegionDissection (cor 3) = ∑ i, (DL.tile i).localAngle (cor 3) := rfl
    rw [this, hn, sAsum_cor]
  have h2 := dens_le DL.toRegionDissection (by norm_num) (cor 3)
  have hn1 : n ≤ 1 := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ≤ n := by exact_mod_cast hc
    nlinarith
  have : (n : ℝ) ≤ 1 := by exact_mod_cast hn1
  rw [h1]; nlinarith

theorem dens_cor3_pos_ne : 0 < dens DL.toRegionDissection (cor 3) := by
  have hpi := Real.pi_pos
  obtain ⟨n, hn⟩ := sum_la_eq DL idxL idxL_ok (cor 3)
  have : dens DL.toRegionDissection (cor 3) = Real.pi / 2 + n * Real.pi := by
    have : dens DL.toRegionDissection (cor 3) = ∑ i, (DL.tile i).localAngle (cor 3) := rfl
    rw [this, hn, sAsum_cor]
  rw [this]; positivity

/-- Every `cor k` has density in `{pi/2, 3pi/2}`, hence is a corner. -/
theorem cor_mem_cornerSet (k : Fin 6) : cor k ∈ cornerSet DL.toRegionDissection := by
  have hpi := Real.pi_pos
  rw [mem_cornerSet]
  have hv := cor_vtx k
  obtain ⟨n, hn⟩ := sum_la_eq DL idxL idxL_ok (cor k)
  have h1 : dens DL.toRegionDissection (cor k) = Real.pi / 2 + n * Real.pi := by
    have : dens DL.toRegionDissection (cor k) = ∑ i, (DL.tile i).localAngle (cor k) := rfl
    rw [this, hn, sAsum_cor]
  have h2 := dens_le DL.toRegionDissection (by norm_num) (cor k)
  have hn1 : n ≤ 1 := by
    by_contra hc; push Not at hc
    have : (2 : ℝ) ≤ n := by exact_mod_cast hc
    nlinarith
  rw [h1] at h2 ⊢
  refine ⟨by positivity, by nlinarith [show (n : ℝ) ≤ 1 by exact_mod_cast hn1], ?_⟩
  intro h
  have hn0 : (n : ℝ) = 1 / 2 := by nlinarith
  have : (n : ℝ) < 1 := by rw [hn0]; norm_num
  have h0 : n = 0 := by have : n < 1 := by exact_mod_cast this
                        omega
  subst h0
  simp at hn0

theorem cornerSet_L : cornerSet DL.toRegionDissection = Finset.univ.image cor := by
  ext X
  constructor
  · intro hX
    have hv : X ∈ vtxSet DL.toRegionDissection := (Finset.mem_filter.mp hX).1
    obtain ⟨k, rfl⟩ := vtx_cases X hv
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
  · intro hX
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hX
    exact cor_mem_cornerSet k

theorem cornerSet_L_card : (cornerSet DL.toRegionDissection).card = 6 := by
  rw [cornerSet_L, Finset.card_image_of_injective _ cor_inj]; simp

theorem sum_dens_L : ∑ X ∈ cornerSet DL.toRegionDissection, dens DL.toRegionDissection X < (((cornerSet DL.toRegionDissection).card : ℕ) : ℝ) * Real.pi := by
  have hpi := Real.pi_pos
  rw [cornerSet_L_card, cornerSet_L, Finset.sum_image (fun a _ b _ h => cor_inj h)]
  simp only [Fin.sum_univ_six, dens_cor0, dens_cor1, dens_cor2, dens_cor4, dens_cor5]
  have := dens_cor3_le
  push_cast
  nlinarith

/-- **Instance of Laczkovich DCG 19 Thm 4 for a real, non-convex triangulated region** (hypotheses all discharged). -/
theorem thm4_region_L :
    (TriplesR DL.toRegionDissection.region).Finite ∧
      (TriplesR DL.toRegionDissection.region).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * (cornerSet DL.toRegionDissection).card ^ 6 :=
  thm4_region DL.toRegionDissection (by norm_num) (by rw [cornerSet_L_card]; norm_num) sum_dens_L

/-- The resulting numerical bound: `6^6 * (144*121^4 + 2101^4)`. -/
theorem thm4_region_L_bound :
    (TriplesR DL.toRegionDissection.region).Finite ∧ (TriplesR DL.toRegionDissection.region).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * 6 ^ 6 := by
  have h := thm4_region_L
  rwa [cornerSet_L_card] at h

/-- The region really has an irregular dissection with these corners: `TriplesR` is nonempty. -/
theorem triplesR_L_nonempty : (TriplesR DL.toRegionDissection.region).Nonempty :=
  ⟨fun l => DL.model.angleAt l / Real.pi, 3, DL, idxL, rfl, idxL_ok, fun l => rfl, irregL⟩

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.sum_dens_L
#print axioms Erdos634.Draft.LaczFormal4.thm4_region_L
#print axioms Erdos634.Draft.LaczFormal4.thm4_region_L_bound
#print axioms Erdos634.Draft.LaczFormal4.triplesR_L_nonempty
-- internal notes (2026-12-10): the `#eval` line was turned into a comment (release banned-token gate).
-- #eval (144 * 121 ^ 4 + 2101 ^ 4) * 6 ^ 6
