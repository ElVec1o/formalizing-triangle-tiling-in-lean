import Mathlib
import Erdos634.Draft.Wk45D
import Erdos634.Draft.Wk44B
import Erdos634.Draft.Wk41C
import Erdos634.Draft.Wk24L6Print

/-!
# Wk45E: the conjugate tiling of a convex polygon (Laczkovich, Combinatorica 10 (1990), proof of Theorem 14, "the previous section") (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 6, Theorem 5, Lemma 12, "the isomorphism `phi` induces a tiling of `P` with triangles of angles ..."), Beeson-Zhang (corpus machinery).

`conj_tiling`: let `D : SimRD N` tile the strictly convex polygon `P`, `F` a subfield of `R` containing the vertex coordinates of `P` and all tile-angle cotangents, `phi : F -> R` a ring homomorphism fixing the vertex coordinates.
Then there is a `SimRD D'` with region `P.carrier` whose tile `j` has vertices `Phi (vertices of tile j)` and angle cotangents `phi (cot of the corresponding angle of tile j)`.
Proof (the printed one): Theorem 5 (`Wk44B.thm5`, applied to the loop `convLoop P`, `Wk45A`, `Wk45B`) gives two positive among the `phi (cot)` for one tile, hence (all tiles carry the same three cotangents) for every tile;
by Lemma 6 `cot (angle of T'_j) = eps_j phi (cot ..)`, and a triangle has two positive cotangents, so `eps_j = 1`: every image tile keeps its orientation; Lemma 12 (`Wk41C.lemma12_all`, vertices fixed by `Phi`)
gives disjoint interiors and cover of `loopRegion (convLoop P) = P.carrier`; an angle in `(0, pi)` is determined by its cotangent (`Wk45C.lcot_inj`), which gives the angle matching.
-/

namespace Erdos634.Draft.Wk45E

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.KMoment Erdos634.Draft.LaczFormal.Thm21
open Erdos634.Laczkovich.L1990A (lcot)
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25Shoe (shoe cc)
open Erdos634.Draft.LaczFormal.RG (SimRD)
open Erdos634.Draft.Wk45D
open Erdos634.Draft.Wk44A (ob oc)

theorem Phi_apply {F : Subfield ℝ} (φ : F →+* ℝ) (p : Plane) (v : Fin 2) : Phi φ p v = phi' φ (p v) := by
  fin_cases v
  · exact Phi_coord0 φ p
  · exact Phi_coord1 φ p

theorem conj_tiling {m N : ℕ} (P : ConvPoly (m + 3)) (D : SimRD N) (hreg : D.region = P.carrier)
    (F : Subfield ℝ) (hFv : ∀ i v, P.v i v ∈ F) (hFc : ∀ j k, lcot ((D.tile j).angleAt k) ∈ F)
    (φ : F →+* ℝ) (hphi : ∀ i v, φ ⟨P.v i v, hFv i v⟩ = P.v i v) :
    ∃ D' : SimRD N, D'.region = P.carrier ∧ (∀ j k, (D'.tile j).pts k = Phi φ ((D.tile j).pts k)) ∧
      ∀ j k, lcot ((D'.tile j).angleAt k) = phi' φ (lcot ((D.tile j).angleAt k)) := by
  classical
  set Q : SimpleLoop (m + 3) := Erdos634.Draft.Wk45A.convLoop P with hQdef
  have hccw : 0 < shoe Q.v := Erdos634.Draft.Wk45A.shoe_pos P
  have hcorner : ∀ i : Fin (m + 3), oriP (Q.v (i - 1)) (Q.v i) (Q.v (i + 1)) ≠ 0 := Erdos634.Draft.Wk45A.hcorner_conv P
  have hregQ : D.toRegionDissection.region = loopRegion Q := by
    show D.region = _
    rw [hreg, Erdos634.Draft.Wk45B.loopRegion_convLoop P]
  have hFvQ : ∀ i v, Q.v i v ∈ F := hFv
  have hmem := Erdos634.Draft.Wk45C.tile_coords_in_F Q hccw hcorner D.toRegionDissection hregQ F hFvQ hFc
  obtain ⟨j0, hj0⟩ := Erdos634.Draft.Wk44B.thm5 Q hccw hcorner D.toRegionDissection hregQ F hFvQ hFc φ hphi
  -- labels
  choose σ hσ using D.angles_match
  let g : Fin 3 → ℝ := fun l => phi' φ (lcot (D.model.angleAt l))
  have hg : ∀ j k, phi' φ (lcot ((D.tile j).angleAt k)) = g (σ j k) := by
    intro j k
    simp only [g]
    rw [hσ j k]
  have hcnt : ∀ j, (Finset.univ.filter (fun k : Fin 3 => 0 < φ ⟨lcot ((D.tile j).angleAt k), hFc j k⟩)).card
      = (Finset.univ.filter (fun l : Fin 3 => 0 < g l)).card := by
    intro j
    apply Finset.card_equiv (σ j)
    intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← phi'_of_mem φ (hFc j k), hg j k]
  have hpos2 : ∀ j, 2 ≤ (Finset.univ.filter (fun k : Fin 3 => 0 < φ ⟨lcot ((D.tile j).angleAt k), hFc j k⟩)).card := by
    intro j
    rw [hcnt j, ← hcnt j0]
    exact hj0
  -- tile coordinates in F and the image tiles
  let c : Fin N → Fin 3 → Fin 2 → F := fun j k v => ⟨(D.tile j).pts k v, hmem j k v⟩
  have hT : ∀ j k v, (D.tile j).pts k v = F.subtype (c j k v) := fun j k v => rfl
  have hd : ∀ j, detc (c j) ≠ 0 := fun j => Erdos634.H1hCT.detc_ne_of_coords F.subtype (D.tile j) (c j) (hT j)
  let T' : Fin N → Tri := fun j => Erdos634.H1hCT.conjTri φ (c j) (hd j)
  have hT' : ∀ j k v, (T' j).pts k v = φ (c j k v) := fun j k v => Erdos634.H1hCT.conjTri_pts φ (c j) (hd j) k v
  have hTP : ∀ j k, (T' j).pts k = Phi φ ((D.tile j).pts k) := by
    intro j k
    ext v
    rw [Phi_apply, phi'_of_mem φ (hmem j k v)]
    exact hT' j k v
  have hL6 : ∀ j k, lcot ((T' j).angleAt k) = Erdos634.Draft.Wk24L6Print.eps (D.tile j) (T' j) * phi' φ (lcot ((D.tile j).angleAt k)) := by
    intro j k
    obtain ⟨e, he, hl⟩ := Erdos634.Draft.Wk24L6Print.lemma6 F φ (D.tile j) (T' j) (c j) (fun k v => rfl) (hT' j) k
    have hee : (⟨lcot ((D.tile j).angleAt k), hFc j k⟩ : F) = e := Subtype.ext he.symm
    rw [phi'_of_mem φ (hFc j k), hee]
    exact hl
  -- every image tile keeps its orientation
  have heps : ∀ j, Erdos634.Draft.Wk24L6Print.eps (D.tile j) (T' j) = 1 := by
    intro j
    by_contra hne
    have hm1 : Erdos634.Draft.Wk24L6Print.eps (D.tile j) (T' j) = -1 := by
      unfold Erdos634.Draft.Wk24L6Print.eps at hne ⊢
      split_ifs at hne ⊢ with h
      · exact absurd rfl hne
      · rfl
    have h2 := Erdos634.Draft.Wk44B.two_pos_cot (T' j)
    have hc2 := hpos2 j
    have hsub : (Finset.univ.filter (fun k : Fin 3 => 0 < lcot ((T' j).angleAt k)))
        = Finset.univ.filter (fun k : Fin 3 => φ ⟨lcot ((D.tile j).angleAt k), hFc j k⟩ < 0) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hL6 j k, hm1, phi'_of_mem φ (hFc j k)]
      constructor <;> intro h <;> linarith
    rw [hsub] at h2
    have hdis : Disjoint (Finset.univ.filter (fun k : Fin 3 => 0 < φ ⟨lcot ((D.tile j).angleAt k), hFc j k⟩))
        (Finset.univ.filter (fun k : Fin 3 => φ ⟨lcot ((D.tile j).angleAt k), hFc j k⟩ < 0)) := by
      rw [Finset.disjoint_filter]
      intro k _ h1 h2
      linarith
    have hu := Finset.card_union_of_disjoint hdis
    have hle := Finset.card_le_univ (Finset.univ.filter (fun k : Fin 3 => 0 < φ ⟨lcot ((D.tile j).angleAt k), hFc j k⟩) ∪
        Finset.univ.filter (fun k : Fin 3 => φ ⟨lcot ((D.tile j).angleAt k), hFc j k⟩ < 0))
    simp only [Fintype.card_fin] at hle
    omega
  have hang : ∀ j k, lcot ((T' j).angleAt k) = phi' φ (lcot ((D.tile j).angleAt k)) := by
    intro j k
    rw [hL6, heps, one_mul]
  have hdetpos : ∀ j, 0 < (D.tile j).det * (T' j).det := by
    intro j
    have := heps j
    unfold Erdos634.Draft.Wk24L6Print.eps at this
    by_contra h
    rw [if_neg h] at this
    norm_num at this
  have hsame : ∀ j, (0 < (T' j).det ↔ 0 < (D.tile j).det) := by
    intro j
    exact (pos_iff_pos_of_mul_pos (hdetpos j)).symm
  have hob : ∀ j, ob (T' j) = Phi φ (ob (D.tile j)) := by
    intro j
    unfold ob
    by_cases h : 0 < (D.tile j).det
    · rw [if_pos ((hsame j).mpr h), if_pos h]; exact hTP j 1
    · rw [if_neg (fun h' => h ((hsame j).mp h')), if_neg h]; exact hTP j 2
  have hoc : ∀ j, oc (T' j) = Phi φ (oc (D.tile j)) := by
    intro j
    unfold oc
    by_cases h : 0 < (D.tile j).det
    · rw [if_pos ((hsame j).mpr h), if_pos h]; exact hTP j 2
    · rw [if_neg (fun h' => h ((hsame j).mp h')), if_neg h]; exact hTP j 1
  -- Lemma 12
  let a : Fin N → Plane := fun j => (D.tile j).pts 0
  let b : Fin N → Plane := fun j => ob (D.tile j)
  let c' : Fin N → Plane := fun j => oc (D.tile j)
  have hpos : ∀ j, 0 < oriP (a j) (b j) (c' j) := fun j => Erdos634.Draft.Wk44A.oriP_ord_pos (D.tile j)
  have hcarr : ∀ j, (D.tile j).carrier = closedTri (a j) (b j) (c' j) := fun j => Erdos634.Draft.Wk44A.carrier_ord (D.tile j)
  have hcover : (⋃ j, closedTri (a j) (b j) (c' j)) = loopRegion Q := by
    calc (⋃ j, closedTri (a j) (b j) (c' j)) = ⋃ j, (D.tile j).carrier := by simp only [hcarr]
      _ = D.region := D.covers
      _ = loopRegion Q := hregQ
  have hdisj : ∀ j k, j ≠ k → Disjoint (interior (closedTri (a j) (b j) (c' j))) (interior (closedTri (a k) (b k) (c' k))) := by
    intro j k hjk
    rw [← hcarr j, ← hcarr k]
    exact D.interiors_disjoint hjk
  let U : Finset Plane := (Finset.univ.image (fun p : Fin N × Fin 3 => (D.tile p.1).pts p.2)) ∪ Finset.univ.image P.v
  have hUF : ∀ x ∈ U, InF F x := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨hmem p.1 p.2 0, hmem p.1 p.2 1⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨hFv i 0, hFv i 1⟩
  have hvU : ∀ j k, (D.tile j).pts k ∈ U := fun j k =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(j, k), Finset.mem_univ _, rfl⟩)
  have haU : ∀ j, a j ∈ U := fun j => hvU j 0
  have hbU : ∀ j, b j ∈ U := by
    intro j
    show ob (D.tile j) ∈ U
    unfold ob
    split_ifs
    · exact hvU j 1
    · exact hvU j 2
  have hcU : ∀ j, c' j ∈ U := by
    intro j
    show oc (D.tile j) ∈ U
    unfold oc
    split_ifs
    · exact hvU j 2
    · exact hvU j 1
  have hPU : ∀ i, Q.v i ∈ U := fun i => Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  have hcol : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, Collinear ℝ ({x, y, z} : Set Plane) → Collinear ℝ ({Phi φ x, Phi φ y, Phi φ z} : Set Plane) :=
    fun x hx y hy z hz h => Phi_collinear φ (hUF x hx) (hUF y hy) (hUF z hz) h
  have hΦa : ∀ j, Phi φ (a j) = (T' j).pts 0 := fun j => (hTP j 0).symm
  have hΦb : ∀ j, Phi φ (b j) = ob (T' j) := fun j => (hob j).symm
  have hΦc : ∀ j, Phi φ (c' j) = oc (T' j) := fun j => (hoc j).symm
  have hΦpos : ∀ j, 0 < oriP (Phi φ (a j)) (Phi φ (b j)) (Phi φ (c' j)) := by
    intro j
    rw [hΦa, hΦb, hΦc]
    exact Erdos634.Draft.Wk44A.oriP_ord_pos (T' j)
  have hQ : ∀ i, Q.v i = Phi φ (P.v i) := fun i =>
    (Phi_fix φ (⟨hFv i 0, hFv i 1⟩ : InF F (P.v i)) (hphi i 0) (hphi i 1)).symm
  obtain ⟨-, hdis2, hcov2⟩ := Erdos634.Draft.Wk41C.lemma12_all Q hccw a b c' hpos hcover hdisj U haU hbU hcU hPU (Phi φ) hcol
    (fun j => (hΦpos j).le) Q hQ
  have hcarr' : ∀ j, (T' j).carrier = closedTri (Phi φ (a j)) (Phi φ (b j)) (Phi φ (c' j)) := by
    intro j
    rw [hΦa, hΦb, hΦc]
    exact Erdos634.Draft.Wk44A.carrier_ord (T' j)
  have hall : {j | 0 < oriP (Phi φ (a j)) (Phi φ (b j)) (Phi φ (c' j))} = Set.univ := Set.eq_univ_of_forall hΦpos
  rw [hall, Set.biUnion_univ] at hcov2
  have hcovD : (⋃ j, (T' j).carrier) = P.carrier := by
    simp only [hcarr']
    rw [hcov2]
    exact Erdos634.Draft.Wk45B.loopRegion_convLoop P
  refine ⟨{ region := P.carrier, tile := T', covers := hcovD, interiors_disjoint := ?_, model := T' j0, angles_match := ?_ },
    rfl, hTP, hang⟩
  · intro j k hjk
    show Disjoint (interior (T' j).carrier) (interior (T' k).carrier)
    rw [hcarr' j, hcarr' k]
    exact hdis2 j k (hΦpos j) (hΦpos k) hjk
  · intro i
    refine ⟨(σ i).trans (σ j0).symm, fun v => ?_⟩
    set w : Fin 3 := (σ j0).symm (σ i v) with hw
    have hw' : σ j0 w = σ i v := Equiv.apply_symm_apply _ _
    have e1 : (D.tile j0).angleAt w = (D.tile i).angleAt v := by
      rw [← hσ j0 w, hw', hσ i v]
    have hm1 := Erdos634.Laczkovich.L23I.angleAt_mem (T' j0) w
    have hm2 := Erdos634.Laczkovich.L23I.angleAt_mem (T' i) v
    show (T' j0).angleAt w = (T' i).angleAt v
    apply Erdos634.Draft.Wk45C.lcot_inj hm1.1 hm1.2 hm2.1 hm2.2
    exact (hang j0 w).trans (by rw [e1]; exact (hang i v).symm)

end Erdos634.Draft.Wk45E

#print axioms Erdos634.Draft.Wk45E.conj_tiling
