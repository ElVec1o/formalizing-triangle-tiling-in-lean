-- Draft/LaczFormalREG5CT2.lean -- CT2: `thm4_region` (Laczkovich DCG 19 (1998) Thm 4, region form) on a region with IRRATIONAL tile angles.
--   Region: the isosceles triangle B=(-2,0), C=(2,0), A=(0,1) (FluxGRow3Witness.dissection, N=2, tiles with angles alpha, pi/2-alpha, pi/2, alpha irrational, Niven in 32e4).
--   Triangulation E used for the corners: the ONE-tile region dissection of the target; 3 corners, density sum pi < 3 pi.
--   `thm4_region_tri` (any triangle), `thm4_region_irr` (finite, ncard <= c*3^6), `triplesR_irr_nonempty` (the 2-tile dissection is an IRREGULAR
--   similar-triangle dissection of the same region: pairwise count-separated corner types, alpha irrational), `triplesR_irr_angle_irrational`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998) Thm 4), Beeson, Beeson-Zhang, Rosu.
import Erdos634.Draft.LaczFormalDCG19PolyF
import Erdos634.Draft.LaczFormal32e4

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.LaczFormal4.CT2

/-- The one-tile region dissection of a triangle. -/
def oneTile (T : Tri) : RegionDissection 1 where
  region := T.carrier
  tile := fun _ => T
  covers := Set.iUnion_const _
  interiors_disjoint := by intro i j h; exact absurd (Subsingleton.elim i j) h

theorem dens_oneTile (T : Tri) (X : Plane) : dens (oneTile T) X = T.localAngle X := by
  unfold dens; simp [oneTile]

theorem angleAt_lt_pi (T : Tri) (k : Fin 3) : T.angleAt k < Real.pi := by
  have hs := Erdos634.Draft.LaczFormal.angleAt_sum T
  have h0 := Erdos634.MarchFlank.cornerAngle_pos T
  have a : 0 < T.angleAt 0 := h0 0
  have b : 0 < T.angleAt 1 := h0 1
  have c : 0 < T.angleAt 2 := h0 2
  fin_cases k <;> simp <;> linarith

theorem dens_pts (T : Tri) (k : Fin 3) : dens (oneTile T) (T.pts k) = T.angleAt k := by
  rw [dens_oneTile, Tri.localAngle_vertex]; rfl

theorem cornerSet_oneTile (T : Tri) : cornerSet (oneTile T) = Finset.univ.image T.pts := by
  ext X
  unfold cornerSet
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hv, -⟩
    obtain ⟨j, k, hk⟩ := mem_vtxSet.mp hv
    exact ⟨k, Finset.mem_univ _, hk⟩
  · rintro ⟨k, -, rfl⟩
    have hpi := Real.pi_pos
    refine ⟨mem_vtxSet.mpr ⟨0, k, rfl⟩, ?_⟩
    rw [dens_pts]
    exact ⟨Erdos634.MarchFlank.cornerAngle_pos T k, by linarith [angleAt_lt_pi T k], (angleAt_lt_pi T k).ne⟩

theorem cornerSet_oneTile_card (T : Tri) : (cornerSet (oneTile T)).card = 3 := by
  rw [cornerSet_oneTile, Finset.card_image_of_injective _ T.indep.injective]; simp

theorem sum_dens_oneTile (T : Tri) :
    ∑ X ∈ cornerSet (oneTile T), dens (oneTile T) X < (((cornerSet (oneTile T)).card : ℕ) : ℝ) * Real.pi := by
  have hpi := Real.pi_pos
  rw [cornerSet_oneTile_card, cornerSet_oneTile, Finset.sum_image (fun a _ b _ h => T.indep.injective h)]
  simp only [dens_pts]
  have hs := Erdos634.Draft.LaczFormal.angleAt_sum T
  rw [Fin.sum_univ_three, hs]; push_cast; linarith

/-- **Thm 4 (region form) for every triangle** (3 corners). -/
theorem thm4_region_tri (T : Tri) :
    (TriplesR T.carrier).Finite ∧ (TriplesR T.carrier).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * 3 ^ 6 := by
  have h := thm4_region (oneTile T) (by norm_num) (by rw [cornerSet_oneTile_card]; norm_num) (sum_dens_oneTile T)
  rw [cornerSet_oneTile_card] at h
  exact h

open Erdos634.Draft.LaczFormal.RG4 in
/-- The 2-tile irrational-angle witness as a similar-pieces dissection with the identity vertex correspondence. -/
noncomputable def DW : SimRD 2 where
  toRegionDissection := WI.toRegion.toRegionDissection
  model := WI.model
  angles_match := fun i => ⟨1, fun v => w_idxA i v⟩

open Erdos634.Draft.LaczFormal.RG4 in
theorem DW_region : DW.region = WI.target.carrier := rfl

open Erdos634.Draft.LaczFormal.RG4 in
theorem scnt_eq (X : Plane) (l : Fin 3) :
    scnt DW (fun _ => (1 : Equiv.Perm (Fin 3))) X l = Erdos634.Draft.LaczFormal.Thm21.cntR WI.toRegion (fun _ => 1) X l := by
  unfold scnt Erdos634.Draft.LaczFormal.Thm21.cntR
  congr

open Erdos634.Draft.LaczFormal.RG4 in
theorem DW_irregular : Irregular DW (fun _ => 1) := by
  obtain ⟨⟨X01, h01⟩, ⟨X02, h02⟩, ⟨X12, h12⟩⟩ := Erdos634.Draft.LaczFormal.RG4.w_irr
  have vt : ∀ X l l', Erdos634.Draft.LaczFormal.Thm21.cntR WI.toRegion (fun _ => 1) X l ≠
      Erdos634.Draft.LaczFormal.Thm21.cntR WI.toRegion (fun _ => 1) X l' → X ∈ vtxSet DW.toRegionDissection := by
    intro X l l' h
    exact Erdos634.Draft.LaczFormal.RG.mem_vtx_of_cnt_ne WI.toRegion (fun _ => 1) (l := l) (l' := l')
      (by rw [Erdos634.Draft.LaczFormal.RG.cnt_eq_cntR', Erdos634.Draft.LaczFormal.RG.cnt_eq_cntR']; exact h)
  intro l l' hll
  fin_cases l <;> fin_cases l' <;> simp at hll
  · exact ⟨X01, vt _ _ _ h01, by rw [scnt_eq, scnt_eq]; exact h01⟩
  · exact ⟨X02, vt _ _ _ h02, by rw [scnt_eq, scnt_eq]; exact h02⟩
  · exact ⟨X01, vt _ _ _ h01, by rw [scnt_eq, scnt_eq]; exact h01.symm⟩
  · exact ⟨X12, vt _ _ _ h12, by rw [scnt_eq, scnt_eq]; exact h12⟩
  · exact ⟨X02, vt _ _ _ h02, by rw [scnt_eq, scnt_eq]; exact h02.symm⟩
  · exact ⟨X12, vt _ _ _ h12, by rw [scnt_eq, scnt_eq]; exact h12.symm⟩

open Erdos634.Draft.LaczFormal.RG4 in
theorem triplesR_irr_nonempty : (TriplesR WI.target.carrier).Nonempty :=
  ⟨fun l => DW.model.angleAt l / Real.pi, 2, DW, fun _ => 1, DW_region, w_idxA, fun l => rfl, DW_irregular⟩

open Erdos634.Draft.LaczFormal.RG4 in
/-- **Instance**: the region of the irrational-angle witness; every hypothesis proved, irregular dissection exists, bound holds. -/
theorem thm4_region_irr :
    (TriplesR WI.target.carrier).Finite ∧ (TriplesR WI.target.carrier).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * 3 ^ 6 :=
  thm4_region_tri _

open Erdos634.Draft.LaczFormal.RG4 in
/-- the tile angle alpha of this region's dissection is irrational (Niven, `alpha_irr` of 32e4). -/
theorem triplesR_irr_angle_irrational : ¬ ∃ r : ℚ, DW.model.angleAt 0 = (r : ℝ) * Real.pi := alpha_irr

end Erdos634.Draft.LaczFormal4.CT2

#print axioms Erdos634.Draft.LaczFormal4.CT2.thm4_region_tri
#print axioms Erdos634.Draft.LaczFormal4.CT2.DW_irregular
#print axioms Erdos634.Draft.LaczFormal4.CT2.triplesR_irr_nonempty
#print axioms Erdos634.Draft.LaczFormal4.CT2.thm4_region_irr
#print axioms Erdos634.Draft.LaczFormal4.CT2.triplesR_irr_angle_irrational
