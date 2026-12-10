import Mathlib
import Erdos634.Draft.Wk41C

/-!
# Wk44A: orientation of tiles and the area identity `sum_j det T_j = shoe P` for a tiling of a simple polygon (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), proof of Theorem 5: "the sum of the cycles `d Delta_j` equals the cycle `Gamma`"), Beeson-Zhang (corpus machinery reused).

The printed proof of Theorem 5 integrates `x dy` over the cycles.  Here the same fact is obtained WITHOUT measure theory from the chain relation of Lemma 12
(`Wk27L12Final.horig_th`, a statement about the winding functions `th`): the cochain `cc (x, y) = x_0 y_1 - x_1 y_0` is antisymmetric and collinear-additive
(`cc x y + cc y z + cc z x = oriP x y z`), so `chain_identity` gives `sum_j oriP (a_j, b_j, c_j) = sum_i cc (P_i, P_{i+1}) = shoe P`.
* `ob`, `oc`, `oriP_ord`, `carrier_ord`: every tile `T` has a counter-clockwise ordering `(T.pts 0, ob T, oc T)` of its vertices, with `oriP = |T.det|` and the same carrier.
* `area_identity`: for counter-clockwise triples tiling `loopRegion P` (`P` a `SimpleLoop`, `0 < shoe`), `sum_j oriP (a_j, b_j, c_j) = shoe P.v`.
* `area_identity_region`: the same for a `RegionDissection` with `R.region = loopRegion P`: `sum_j |det (R.tile j)| = shoe P.v`.
-/

namespace Erdos634.Draft.Wk44A

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25Shoe (shoe cc cc_anti oriP_cc)
open Erdos634.Draft.Wk27L12Core Erdos634.Draft.Wk27L12Chain Erdos634.Draft.Wk27L12Final

theorem det_eq_oriP (T : Tri) : T.det = oriP (T.pts 0) (T.pts 1) (T.pts 2) := by
  unfold Tri.det oriP
  simp only [PiLp.sub_apply]

/-- the second vertex of the counter-clockwise ordering of a tile -/
noncomputable def ob (T : Tri) : Plane := if 0 < T.det then T.pts 1 else T.pts 2
/-- the third vertex of the counter-clockwise ordering of a tile -/
noncomputable def oc (T : Tri) : Plane := if 0 < T.det then T.pts 2 else T.pts 1

theorem oriP_ord (T : Tri) : oriP (T.pts 0) (ob T) (oc T) = |T.det| := by
  have hne := T.det_ne_zero
  unfold ob oc
  by_cases h : 0 < T.det
  · rw [if_pos h, if_pos h, abs_of_pos h, det_eq_oriP]
  · have hneg : T.det < 0 := lt_of_le_of_ne (not_lt.mp h) hne
    rw [if_neg h, if_neg h, abs_of_neg hneg, det_eq_oriP]
    unfold oriP
    ring

theorem oriP_ord_pos (T : Tri) : 0 < oriP (T.pts 0) (ob T) (oc T) := by
  rw [oriP_ord]; exact abs_pos.mpr T.det_ne_zero

theorem mem_range3 (f : Fin 3 → Plane) (x : Plane) : x ∈ Set.range f ↔ x = f 0 ∨ x = f 1 ∨ x = f 2 := by
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

theorem carrier_ord (T : Tri) : T.carrier = closedTri (T.pts 0) (ob T) (oc T) := by
  refine carrier_of_range T _ _ _ (oriP_ord_pos T) ?_
  ext x
  rw [mem_range3, mem_range3]
  simp only [triOf]
  unfold ob oc
  by_cases h : 0 < T.det
  · simp only [if_pos h]
    simp
  · simp only [if_neg h]
    simp
    tauto

theorem ob_oc_mem (T : Tri) : (ob T = T.pts 1 ∧ oc T = T.pts 2) ∨ (ob T = T.pts 2 ∧ oc T = T.pts 1) := by
  unfold ob oc
  by_cases h : 0 < T.det
  · left; simp [h]
  · right; simp [h]

/-- **Area identity (counter-clockwise triples).** -/
theorem area_identity {m N : ℕ} (P : SimpleLoop (m + 3)) (hccw : 0 < shoe P.v)
    (a b c : Fin N → Plane) (hpos : ∀ j, 0 < oriP (a j) (b j) (c j))
    (hcover : (⋃ j, closedTri (a j) (b j) (c j)) = loopRegion P)
    (hdisj : ∀ j k, j ≠ k → Disjoint (interior (closedTri (a j) (b j) (c j))) (interior (closedTri (a k) (b k) (c k)))) :
    ∑ j, oriP (a j) (b j) (c j) = shoe P.v := by
  classical
  have hinj := Erdos634.Draft.Wk41A.inj_of_shoe_pos P hccw
  set U : Finset Plane := (Finset.univ.image a) ∪ (Finset.univ.image b) ∪ (Finset.univ.image c) ∪ (Finset.univ.image P.v) with hU
  have haU : ∀ j, a j ∈ U := fun j => by simp [hU]
  have hbU : ∀ j, b j ∈ U := fun j => by simp [hU]
  have hcU : ∀ j, c j ∈ U := fun j => by simp [hU]
  have hPU : ∀ i, P.v i ∈ U := fun i => by simp [hU]
  have hth := horig_th P hinj hccw a b c hpos hcover hdisj U haU hbU hcU hPU
  have hcoch : IsCochain U (fun x y => cc x y) := by
    refine ⟨fun x _ y _ => by show cc x y + cc y x = 0; rw [cc_anti x y]; ring, ?_⟩
    intro x _ y _ z _ h
    have h1 := oriP_cc x y z
    have h2 := cc_anti x z
    simp only
    linarith
  have key := chain_identity P.v a b c U haU hbU hcU hPU hth (fun x y => cc x y) hcoch
  have e1 : ∀ j, oriP (a j) (b j) (c j) = cc (a j) (b j) + cc (b j) (c j) + cc (c j) (a j) := fun j => oriP_cc _ _ _
  simp only at key
  rw [Finset.sum_congr rfl (fun j _ => e1 j)]
  exact key

/-- **Area identity for a region dissection**: `sum_j |det T_j| = shoe P`. -/
theorem area_identity_region {m N : ℕ} (P : SimpleLoop (m + 3)) (hccw : 0 < shoe P.v)
    (R : RegionDissection N) (hreg : R.region = loopRegion P) :
    ∑ j, |(R.tile j).det| = shoe P.v := by
  have hcar : ∀ j, (R.tile j).carrier = closedTri ((R.tile j).pts 0) (ob (R.tile j)) (oc (R.tile j)) := fun j => carrier_ord _
  have h := area_identity P hccw (fun j => (R.tile j).pts 0) (fun j => ob (R.tile j)) (fun j => oc (R.tile j))
    (fun j => oriP_ord_pos _)
    (by rw [← hreg, ← R.covers]; exact Set.iUnion_congr (fun j => (hcar j).symm))
    (fun j k hjk => by
      have h0 : Disjoint (interior (R.tile j).carrier) (interior (R.tile k).carrier) := R.interiors_disjoint hjk
      rwa [hcar j, hcar k] at h0)
  simpa [oriP_ord] using h

end Erdos634.Draft.Wk44A

#print axioms Erdos634.Draft.Wk44A.carrier_ord
#print axioms Erdos634.Draft.Wk44A.area_identity
#print axioms Erdos634.Draft.Wk44A.area_identity_region
