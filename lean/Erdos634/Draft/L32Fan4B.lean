import Mathlib
import Erdos634.Draft.L32Fan4A

/-!
# DCG 48 (2012) Remark 2.3, N = 4, part B: the kite as an irregular `PolyTiling 2 4`

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Remark 2.3, Lemma 3.2), Beeson-Zhang.  Formalization debt.
-/

namespace Erdos634.Draft.L32Fan4

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.AreaDet Erdos634.TilePlacement Erdos634.Draft.LaczFormal.Thm21
open Erdos634.Draft.LaczFormal.RG Erdos634.Draft.L32Fan3
open Erdos634.Draft.FluxGRow3Witness (interior_lt0_of_le0 interior_gt0_of_ge0 convex_le0 convex_ge0)

variable (b : ℝ) (hb : 1 < b)
include hb

theorem hd01 : ∀ i, dist ((tileF b hb i).pts 0) ((tileF b hb i).pts 1) = dist ((tileR b hb).pts 0) ((tileR b hb).pts 1) := by
  intro i; fin_cases i
  · rfl
  · show dist ((tileL b hb).pts 0) ((tileL b hb).pts 1) = dist ((tileR b hb).pts 0) ((tileR b hb).pts 1)
    rw [tileL_pts, tileR_pts]
    show dist (mkPt 0 0) (mkPt (-1) 1) = dist (mkPt 0 0) (mkPt 1 1)
    apply Erdos634.SssCongruent.dist_of_sq
    rw [dist_sq_mkPt, dist_sq_mkPt]; ring

theorem hd12 : ∀ i, dist ((tileF b hb i).pts 1) ((tileF b hb i).pts 2) = dist ((tileR b hb).pts 1) ((tileR b hb).pts 2) := by
  intro i; fin_cases i
  · rfl
  · show dist ((tileL b hb).pts 1) ((tileL b hb).pts 2) = dist ((tileR b hb).pts 1) ((tileR b hb).pts 2)
    rw [tileL_pts, tileR_pts]
    show dist (mkPt (-1) 1) (mkPt 0 b) = dist (mkPt 1 1) (mkPt 0 b)
    apply Erdos634.SssCongruent.dist_of_sq
    rw [dist_sq_mkPt, dist_sq_mkPt]; ring

theorem hd20 : ∀ i, dist ((tileF b hb i).pts 2) ((tileF b hb i).pts 0) = dist ((tileR b hb).pts 2) ((tileR b hb).pts 0) := by
  intro i; fin_cases i
  · rfl
  · show dist ((tileL b hb).pts 2) ((tileL b hb).pts 0) = dist ((tileR b hb).pts 2) ((tileR b hb).pts 0)
    rw [tileL_pts, tileR_pts]; simp

theorem tileL_le0 : (tileL b hb).carrier ⊆ {p : Plane | p 0 ≤ 0} := by
  show Tri.carrier (tileL b hb) ⊆ _
  unfold Tri.carrier
  rw [tileL_pts]
  apply convexHull_min _ convex_le0
  rintro p ⟨i, rfl⟩
  fin_cases i <;> simp [mkPt_zero]

theorem tileR_ge0 : (tileR b hb).carrier ⊆ {p : Plane | 0 ≤ p 0} := by
  show Tri.carrier (tileR b hb) ⊆ _
  unfold Tri.carrier
  rw [tileR_pts]
  apply convexHull_min _ convex_ge0
  rintro p ⟨i, rfl⟩
  fin_cases i <;> simp [mkPt_zero]

theorem hdisj : Pairwise fun i j => Disjoint (interior (tileF b hb i).carrier) (interior (tileF b hb j).carrier) := by
  have key : Disjoint (interior (tileR b hb).carrier) (interior (tileL b hb).carrier) := by
    rw [Set.disjoint_left]
    intro p hp0 hp1
    have h0 : 0 < p 0 := interior_gt0_of_ge0 _ (tileR_ge0 b hb) hp0
    have h1 : p 0 < 0 := interior_lt0_of_le0 _ (tileL_le0 b hb) hp1
    linarith
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | exact key
    | exact key.symm

/-- the kite cut along its axis: a `CongruentRegionDissection 2` of the kite. -/
noncomputable def kiteCRD : CongruentRegionDissection 2 where
  region := (kite b hb).carrier
  tile := tileF b hb
  covers := (kite_region b hb).symm
  interiors_disjoint := hdisj b hb
  model := tileR b hb
  tiles_congruent := fun i =>
    Erdos634.SssCongruent.congruent_of_dist_three (hd01 b hb i) (hd12 b hb i) (hd20 b hb i)

noncomputable def kitePT : PolyTiling 2 4 where
  C := kiteCRD b hb
  P := kite b hb
  region_eq := rfl

theorem idxA : ∀ (i : Fin 2) (v : Fin 3), angleAt (kiteCRD b hb).model ((fun _ => (1 : Equiv.Perm (Fin 3))) i v)
    = angleAt ((kiteCRD b hb).tile i) v := by
  intro i v
  fin_cases i
  · rfl
  · exact angleAt_eq_of_dists _ _ (hd01 b hb 1).symm (hd12 b hb 1).symm (hd20 b hb 1).symm v

theorem irr : IrregularIdx (kiteCRD b hb) (fun _ => 1) := by
  have hb0 : b ≠ 0 := by intro h; rw [h] at hb; linarith
  refine ⟨⟨mkPt 0 0, cntR_ne _ 0 1 ⟨0, ?_⟩ ?_⟩, ⟨mkPt 0 0, cntR_ne _ 0 2 ⟨0, ?_⟩ ?_⟩,
    ⟨mkPt 1 1, cntR_ne _ 1 2 ⟨0, ?_⟩ ?_⟩⟩
  · show (tileR b hb).pts 0 = _; rw [tileR_pts]; rfl
  · intro i; fin_cases i
    · show (tileR b hb).pts 1 ≠ _; rw [tileR_pts]; exact mk_ne (Or.inl (by norm_num))
    · show (tileL b hb).pts 1 ≠ _; rw [tileL_pts]; exact mk_ne (Or.inl (by norm_num))
  · show (tileR b hb).pts 0 = _; rw [tileR_pts]; rfl
  · intro i; fin_cases i
    · show (tileR b hb).pts 2 ≠ _; rw [tileR_pts]; exact mk_ne (Or.inr hb0)
    · show (tileL b hb).pts 2 ≠ _; rw [tileL_pts]; exact mk_ne (Or.inr hb0)
  · show (tileR b hb).pts 1 = _; rw [tileR_pts]; rfl
  · intro i; fin_cases i
    · show (tileR b hb).pts 2 ≠ _; rw [tileR_pts]; exact mk_ne (Or.inl (by norm_num))
    · show (tileL b hb).pts 2 ≠ _; rw [tileL_pts]; exact mk_ne (Or.inl (by norm_num))

end Erdos634.Draft.L32Fan4
