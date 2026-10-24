-- Draft/LaczFormalDCG19PolyC.lean -- the L-shape dissection `DL : SimRD 3` (TA,TB,TC of PolyB), its `CornerData`, irregular labelling, and
--   `lshape_triples_nonempty` (a NON-CONVEX instance of `thm4_poly`'s hypotheses with a reflex corner of angle 3 pi/2), `thm4_lshape`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19PolyB

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.CertGeom Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 6400000

/-- Disjoint interiors from a separating line `lineFun p q = c`. -/
theorem sep_lt (t u : Tri) (px py qx qy c : ℝ) (hne : px ≠ qx ∨ py ≠ qy)
    (h1 : ∀ k, (qx - px) * ((t.pts k) 1 - py) - ((t.pts k) 0 - px) * (qy - py) ≤ c)
    (h2 : ∀ k, c ≤ (qx - px) * ((u.pts k) 1 - py) - ((u.pts k) 0 - px) * (qy - py)) :
    Disjoint (interior t.carrier) (interior u.carrier) := by
  refine interiors_disjoint_of_separating (lineFun px py qx qy) (lineFun_linear_ne_zero hne) c
    (le_of_forall_pts_le _ (fun k => by simpa using h1 k)) ?_
  have hconv : Convex ℝ ((lineFun px py qx qy) ⁻¹' Set.Ici c) := (convex_Ici c).affine_preimage _
  have hsub : u.carrier ⊆ (lineFun px py qx qy) ⁻¹' Set.Ici c :=
    convexHull_min (Set.range_subset_iff.mpr (fun k => by simpa using h2 k)) hconv
  exact fun x hx => hsub hx

noncomputable def tiles3 : Fin 3 → Tri := ![TA, TB, TC]

def xs : Fin 3 → Fin 3 → ℝ := ![![0, 2, 0], ![2, 2, 1], ![1, 1, 0]]
def ys : Fin 3 → Fin 3 → ℝ := ![![0, 0, 2], ![1, 0, 1], ![2, 1, 2]]

theorem tile_pts (i k : Fin 3) : (tiles3 i).pts k = mkPt (xs i k) (ys i k) := by
  fin_cases i <;> fin_cases k <;> simp [tiles3, TA, TB, TC, xs, ys, mkTri_pts]

theorem dAB : Disjoint (interior TA.carrier) (interior TB.carrier) :=
  sep_lt TA TB 0 2 2 0 0 (Or.inl (by norm_num))
    (fun k => by fin_cases k <;> simp [TA, mkTri_pts] <;> norm_num)
    (fun k => by fin_cases k <;> simp [TB, mkTri_pts] <;> norm_num)
theorem dAC : Disjoint (interior TA.carrier) (interior TC.carrier) :=
  sep_lt TA TC 0 2 2 0 0 (Or.inl (by norm_num))
    (fun k => by fin_cases k <;> simp [TA, mkTri_pts] <;> norm_num)
    (fun k => by fin_cases k <;> simp [TC, mkTri_pts] <;> norm_num)
theorem dBC : Disjoint (interior TB.carrier) (interior TC.carrier) :=
  sep_lt TB TC 0 0 1 1 0 (Or.inl (by norm_num))
    (fun k => by fin_cases k <;> simp [TB, mkTri_pts] <;> norm_num)
    (fun k => by fin_cases k <;> simp [TC, mkTri_pts] <;> norm_num)

noncomputable def DL : SimRD 3 where
  region := ⋃ i, (tiles3 i).carrier
  tile := tiles3
  covers := rfl
  interiors_disjoint := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact dAB
    · exact dAC
    · exact dAB.symm
    · exact absurd rfl hij
    · exact dBC
    · exact dAC.symm
    · exact dBC.symm
    · exact absurd rfl hij
  model := T0
  angles_match := fun i => ⟨1, fun v => by
    fin_cases i
    · exact (TA_ang v).symm
    · exact (TB_ang v).symm
    · exact (TC_ang v).symm⟩

/-- Labelling: the vertex number itself (type 0 = right angle). -/
def idxL : Fin 3 → Equiv.Perm (Fin 3) := fun _ => 1

theorem idxL_ok : ∀ i k, DL.model.angleAt (idxL i k) = (DL.tile i).angleAt k := by
  intro i k
  show T0.angleAt k = (tiles3 i).angleAt k
  fin_cases i
  · exact (TA_ang k).symm
  · exact (TB_ang k).symm
  · exact (TC_ang k).symm

def cx : Fin 6 → ℝ := ![0, 2, 2, 1, 1, 0]
def cy : Fin 6 → ℝ := ![0, 0, 1, 1, 2, 2]
noncomputable def cor (k : Fin 6) : Plane := mkPt (cx k) (cy k)
def cntT : Fin 6 → Fin 3 → ℕ := ![![1, 0, 0], ![0, 2, 0], ![1, 0, 0], ![0, 1, 1], ![1, 0, 0], ![0, 0, 2]]
noncomputable def thL : Fin 6 → ℝ := ![Real.pi / 2, Real.pi / 2, Real.pi / 2, 3 * Real.pi / 2, Real.pi / 2, Real.pi / 2]

theorem scnt_cor (k : Fin 6) (l : Fin 3) : scnt DL idxL (cor k) l = cntT k l := by
  unfold scnt
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp only [DL, cor, idxL, tile_pts, mkPt_inj]
  fin_cases k <;> fin_cases l <;> simp [Fin.sum_univ_three, xs, ys, cx, cy, cntT, -Finset.sum_boole] <;> norm_num

theorem sAsum_cor (k : Fin 6) : sAsum DL idxL (cor k) = Real.pi / 2 := by
  unfold sAsum
  simp only [scnt_cor, Fin.sum_univ_three]
  show _ * T0.angleAt 0 + _ * T0.angleAt 1 + _ * T0.angleAt 2 = _
  rw [T0_ang0, T0_ang1, T0_ang2]
  fin_cases k <;> simp [cntT] <;> ring

theorem vtx_cases (X : Plane) (hX : X ∈ vtxSet DL.toRegionDissection) : ∃ k, X = cor k := by
  obtain ⟨i, k, hk⟩ := mem_vtxSet.mp hX
  have h : (tiles3 i).pts k = X := hk
  rw [tile_pts] at h
  subst h
  fin_cases i <;> fin_cases k
  · exact ⟨0, by simp [cor, cx, cy, xs, ys]⟩
  · exact ⟨1, by simp [cor, cx, cy, xs, ys]⟩
  · exact ⟨5, by simp [cor, cx, cy, xs, ys]⟩
  · exact ⟨2, by simp [cor, cx, cy, xs, ys]⟩
  · exact ⟨1, by simp [cor, cx, cy, xs, ys]⟩
  · exact ⟨3, by simp [cor, cx, cy, xs, ys]⟩
  · exact ⟨4, by simp [cor, cx, cy, xs, ys]⟩
  · exact ⟨3, by simp [cor, cx, cy, xs, ys]⟩
  · exact ⟨5, by simp [cor, cx, cy, xs, ys]⟩

theorem cor_vtx (k : Fin 6) : cor k ∈ vtxSet DL.toRegionDissection := by
  refine mem_vtxSet.mpr ?_
  fin_cases k
  · exact ⟨0, 0, by show (tiles3 0).pts 0 = _; rw [tile_pts]; simp [xs, ys, cor, cx, cy]⟩
  · exact ⟨0, 1, by show (tiles3 0).pts 1 = _; rw [tile_pts]; simp [xs, ys, cor, cx, cy]⟩
  · exact ⟨1, 0, by show (tiles3 1).pts 0 = _; rw [tile_pts]; simp [xs, ys, cor, cx, cy]⟩
  · exact ⟨1, 2, by show (tiles3 1).pts 2 = _; rw [tile_pts]; simp [xs, ys, cor, cx, cy]⟩
  · exact ⟨2, 0, by show (tiles3 2).pts 0 = _; rw [tile_pts]; simp [xs, ys, cor, cx, cy]⟩
  · exact ⟨0, 2, by show (tiles3 0).pts 2 = _; rw [tile_pts]; simp [xs, ys, cor, cx, cy]⟩

theorem cor_inj : Function.Injective cor := by
  intro k k' h
  have := mkPt_inj.mp h
  fin_cases k <;> fin_cases k' <;> simp [cx, cy] at this ⊢

noncomputable def cdL : CornerData DL idxL thL where
  corner := cor
  inj := cor_inj
  isVtx := cor_vtx
  sum_corner := fun k => by
    rw [sAsum_cor]
    fin_cases k <;> simp [thL]
    · ring
  sum_other := fun X hX hne => by
    obtain ⟨k, hk⟩ := vtx_cases X hX
    exact absurd hk (hne k)

theorem irregL : Irregular DL idxL := by
  intro l l' hll
  have hc0 : ∀ l, scnt DL idxL (cor 0) l = cntT 0 l := scnt_cor 0
  have hc1 : ∀ l, scnt DL idxL (cor 1) l = cntT 1 l := scnt_cor 1
  fin_cases l <;> fin_cases l'
  all_goals try exact absurd rfl hll
  · exact ⟨cor 0, cor_vtx 0, by rw [hc0, hc0]; simp [cntT]⟩
  · exact ⟨cor 0, cor_vtx 0, by rw [hc0, hc0]; simp [cntT]⟩
  · exact ⟨cor 0, cor_vtx 0, by rw [hc0, hc0]; simp [cntT]⟩
  · exact ⟨cor 1, cor_vtx 1, by rw [hc1, hc1]; simp [cntT]⟩
  · exact ⟨cor 0, cor_vtx 0, by rw [hc0, hc0]; simp [cntT]⟩
  · exact ⟨cor 1, cor_vtx 1, by rw [hc1, hc1]; simp [cntT]⟩

/-- **A non-convex instance** (reflex corner `3 π / 2`, tile side through the corner): `GenTriples thL` contains `(1/2, 1/4, 1/4)`. -/
theorem lshape_triples_nonempty : (GenTriples thL).Nonempty := by
  refine ⟨fun l => DL.model.angleAt l / Real.pi, 3, DL, idxL, ⟨cdL⟩, idxL_ok, fun l => rfl, irregL⟩

theorem thL_props : (∀ k, 0 < thL k ∧ thL k < 2 * Real.pi ∧ thL k ≠ Real.pi) ∧ ∑ k, thL k = (((6 : ℕ) : ℝ) - 2) * Real.pi := by
  have hpi := Real.pi_pos
  refine ⟨fun k => ?_, ?_⟩
  · fin_cases k <;> simp [thL] <;> refine ⟨?_, ?_, ?_⟩ <;> first | positivity | linarith | (intro h; linarith)
  · simp [thL, Fin.sum_univ_six]; ring

theorem thm4_lshape : (GenTriples thL).Finite ∧ (GenTriples thL).ncard ≤ (144 * 121 ^ 4 + 2101 ^ 4) * 6 ^ 6 :=
  thm4_poly (by norm_num) thL thL_props.1 thL_props.2

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.cdL
#print axioms Erdos634.Draft.LaczFormal4.irregL
#print axioms Erdos634.Draft.LaczFormal4.lshape_triples_nonempty
#print axioms Erdos634.Draft.LaczFormal4.thm4_lshape
