import Mathlib
import Erdos634.CertBridge
import Erdos634.CertCoord
import Erdos634.Draft.FluxGRow3Witness
import Erdos634.Draft.LaczFormal32e3

/-!
# Laczkovich, DCG 48 (2012), Remark 2.3, triangles (N = 3): a one-parameter family of irregular tilings

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Remark 2.3 and Lemma 3.2; Combinatorica 10 (1990)); Beeson-Zhang.
Formalization debt, not progress on the /goal outcomes.

For every `t > 0`: the isosceles triangle `B = (-1,0)`, `C = (1,0)`, `A = (0,t)` is cut by its altitude into the two mirror tiles
`(B,M,A)` and `(C,M,A)`, `M = (0,0)`.  This is a real `CongruentDissection 2`; with the identity vertex correspondence it is
IRREGULAR in the sense of `IrregularIdx` (corner counts B (1,0,0), C (1,0,0), M (0,2,0), A (0,0,2)).  The target base angle
`alpha_t` (`tan alpha_t = t`) is injective in `t`, and the angle multiset `{alpha, alpha, pi - 2 alpha}` of the target determines
`alpha` (similar triangles have equal angle multisets), so these are continuum many non-similar triangles with irregular tilings.

This covers only the case N = 3 of the printed Remark 2.3 (whose own fan has N-2 = 1 tile for N = 3, hence is not irregular);
N = 4 is `L32Fan4`; N >= 5 is recorded as open in `internal working notes`.
-/

namespace Erdos634.Draft.L32Fan3

open Erdos634.Geometry Erdos634.CertCoord Erdos634.AreaDet Erdos634.TilePlacement
open Erdos634.Draft.FluxGRow3Witness (interior_lt0_of_le0 interior_gt0_of_ge0 convex_le0 convex_ge0)

variable (t : ℝ) (ht : 0 < t)
include ht

theorem hdet0 : det3 (-1) 0 0 0 0 t ≠ 0 := by simp only [det3]; nlinarith [ht]
theorem hdet1 : det3 1 0 0 0 0 t ≠ 0 := by simp only [det3]; nlinarith [ht]
theorem hDT : 0 < det3 (-1) 0 1 0 0 t := by simp only [det3]; nlinarith [ht]

noncomputable def tile0 : Tri := mkTri (-1) 0 0 0 0 t (hdet0 t ht)
noncomputable def tile1 : Tri := mkTri 1 0 0 0 0 t (hdet1 t ht)
noncomputable def target : Tri := mkTri (-1) 0 1 0 0 t (hDT t ht).ne'
noncomputable def tileF : Fin 2 → Tri := ![tile0 t ht, tile1 t ht]

theorem tile0_pts : (tile0 t ht).pts = ![mkPt (-1) 0, mkPt 0 0, mkPt 0 t] := mkTri_pts _ _ _ _ _ _ _
theorem tile1_pts : (tile1 t ht).pts = ![mkPt 1 0, mkPt 0 0, mkPt 0 t] := mkTri_pts _ _ _ _ _ _ _
theorem target_pts : (target t ht).pts = ![mkPt (-1) 0, mkPt 1 0, mkPt 0 t] := mkTri_pts _ _ _ _ _ _ _

theorem hd01 : ∀ i, dist ((tileF t ht i).pts 0) ((tileF t ht i).pts 1) = dist ((tile0 t ht).pts 0) ((tile0 t ht).pts 1) := by
  intro i; fin_cases i
  · rfl
  · show dist ((tile1 t ht).pts 0) ((tile1 t ht).pts 1) = dist ((tile0 t ht).pts 0) ((tile0 t ht).pts 1)
    rw [tile0_pts, tile1_pts]
    show dist (mkPt 1 0) (mkPt 0 0) = dist (mkPt (-1) 0) (mkPt 0 0)
    apply Erdos634.SssCongruent.dist_of_sq
    rw [dist_sq_mkPt, dist_sq_mkPt]; ring

theorem hd12 : ∀ i, dist ((tileF t ht i).pts 1) ((tileF t ht i).pts 2) = dist ((tile0 t ht).pts 1) ((tile0 t ht).pts 2) := by
  intro i; fin_cases i
  · rfl
  · show dist ((tile1 t ht).pts 1) ((tile1 t ht).pts 2) = dist ((tile0 t ht).pts 1) ((tile0 t ht).pts 2)
    rw [tile0_pts, tile1_pts]; simp

theorem hd20 : ∀ i, dist ((tileF t ht i).pts 2) ((tileF t ht i).pts 0) = dist ((tile0 t ht).pts 2) ((tile0 t ht).pts 0) := by
  intro i; fin_cases i
  · rfl
  · show dist ((tile1 t ht).pts 2) ((tile1 t ht).pts 0) = dist ((tile0 t ht).pts 2) ((tile0 t ht).pts 0)
    rw [tile0_pts, tile1_pts]
    show dist (mkPt 0 t) (mkPt 1 0) = dist (mkPt 0 t) (mkPt (-1) 0)
    apply Erdos634.SssCongruent.dist_of_sq
    rw [dist_sq_mkPt, dist_sq_mkPt]; ring

/-! ## Containment -/

theorem memB : mkPt (-1 : ℝ) 0 ∈ (target t ht).carrier :=
  mem_carrier_of_dets (hDT t ht) (by simp only [det3]; nlinarith [ht]) (by simp only [det3]; nlinarith [ht])
    (by simp only [det3]; nlinarith [ht])
theorem memC : mkPt (1 : ℝ) 0 ∈ (target t ht).carrier :=
  mem_carrier_of_dets (hDT t ht) (by simp only [det3]; nlinarith [ht]) (by simp only [det3]; nlinarith [ht])
    (by simp only [det3]; nlinarith [ht])
theorem memM : mkPt (0 : ℝ) 0 ∈ (target t ht).carrier :=
  mem_carrier_of_dets (hDT t ht) (by simp only [det3]; nlinarith [ht]) (by simp only [det3]; nlinarith [ht])
    (by simp only [det3]; nlinarith [ht])
theorem memA : mkPt (0 : ℝ) t ∈ (target t ht).carrier :=
  mem_carrier_of_dets (hDT t ht) (by simp only [det3]; nlinarith [ht]) (by simp only [det3]; nlinarith [ht])
    (by simp only [det3]; nlinarith [ht])

theorem hsub : ∀ i, (tileF t ht i).carrier ⊆ (target t ht).carrier := by
  intro i
  fin_cases i
  · show Tri.carrier (tile0 t ht) ⊆ _
    unfold Tri.carrier
    rw [tile0_pts]
    apply convexHull_min _ (target t ht).convex
    rintro p ⟨i, rfl⟩
    fin_cases i
    · exact memB t ht
    · exact memM t ht
    · exact memA t ht
  · show Tri.carrier (tile1 t ht) ⊆ _
    unfold Tri.carrier
    rw [tile1_pts]
    apply convexHull_min _ (target t ht).convex
    rintro p ⟨i, rfl⟩
    fin_cases i
    · exact memC t ht
    · exact memM t ht
    · exact memA t ht

/-! ## Disjoint interiors -/

theorem tile0_le0 : (tile0 t ht).carrier ⊆ {p : Plane | p 0 ≤ 0} := by
  show Tri.carrier (tile0 t ht) ⊆ _
  unfold Tri.carrier
  rw [tile0_pts]
  apply convexHull_min _ convex_le0
  rintro p ⟨i, rfl⟩
  fin_cases i <;> simp [mkPt_zero]

theorem tile1_ge0 : (tile1 t ht).carrier ⊆ {p : Plane | 0 ≤ p 0} := by
  show Tri.carrier (tile1 t ht) ⊆ _
  unfold Tri.carrier
  rw [tile1_pts]
  apply convexHull_min _ convex_ge0
  rintro p ⟨i, rfl⟩
  fin_cases i <;> simp [mkPt_zero]

theorem hdisj : Pairwise fun i j => Disjoint (interior (tileF t ht i).carrier) (interior (tileF t ht j).carrier) := by
  have key : Disjoint (interior (tile0 t ht).carrier) (interior (tile1 t ht).carrier) := by
    rw [Set.disjoint_left]
    intro p hp0 hp1
    have h0 : p 0 < 0 := interior_lt0_of_le0 _ (tile0_le0 t ht) hp0
    have h1 : 0 < p 0 := interior_gt0_of_ge0 _ (tile1_ge0 t ht) hp1
    linarith
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | exact key
    | exact key.symm

theorem hdetSum : ∑ i, |detTri (tileF t ht i)| = |detTri (target t ht)| := by
  have e0 : detTri (tile0 t ht) = det3 (-1) 0 0 0 0 t := detTri_mkTri _ _ _ _ _ _ (hdet0 t ht)
  have e1 : detTri (tile1 t ht) = det3 1 0 0 0 0 t := detTri_mkTri _ _ _ _ _ _ (hdet1 t ht)
  have eT : detTri (target t ht) = det3 (-1) 0 1 0 0 t := detTri_mkTri _ _ _ _ _ _ (hDT t ht).ne'
  simp only [tileF, Fin.sum_univ_two]
  show |detTri (tile0 t ht)| + |detTri (tile1 t ht)| = _
  rw [e0, e1, eT]
  have a : det3 (-1) 0 0 0 0 t = t := by simp only [det3]; ring
  have b : det3 1 0 0 0 0 t = -t := by simp only [det3]; ring
  have c : det3 (-1) 0 1 0 0 t = 2 * t := by simp only [det3]; ring
  rw [a, b, c, abs_neg, abs_of_pos ht, abs_of_pos (by linarith)]
  ring

/-- **The family**: a real `CongruentDissection 2` of the isosceles triangle with apex height `t`. -/
noncomputable def dissection : CongruentDissection 2 :=
  Erdos634.CertBridge.ofCert (target t ht) (tile0 t ht) (tileF t ht) (hd01 t ht) (hd12 t ht) (hd20 t ht)
    (hsub t ht) (hdisj t ht) (hdetSum t ht)

end Erdos634.Draft.L32Fan3
