import Mathlib
import Erdos634.Draft.Wk71H
import Erdos634.Draft.Wk69D
import Erdos634.Draft.Wk40C

/-!
# Wk71I: from a rational trapezoid decomposition to a REGULAR tiling with the labelled model (item 15e, atom G7)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335-337: "each trapezoid ... is dissected into congruent triangles similar to the triangle (Lemma 2.2 (iii)), and the
tilings are glued by Lemma 2.1 ... It is easy to check that the tiling obtained this way is regular"; Discrete Math. 140 (1995) Lemmas 2.1, 2.2), Beeson, Beeson-Zhang; `Wk69.trapDecR_spec_mem` (this project).

`trapDecR_regular`: the labelled form of `Wk69.trapDecR_spec_mem`.  `P : ConvPoly M`, `R` a rational triangle with `vang R.Delta 1 = delta`, `TrapDecR u0 (pi - delta) delta P.carrier k`: there is a `PolyTiling` of `P` by congruent
triangles which is REGULAR (`RegularPQ`: the model vertices `0, 1` are matched at every point) and whose model has the angles `vang R.Delta 0, vang R.Delta 2, vang R.Delta 1` at its vertices `0, 1, 2`.
Chain: each trapezoid (scaled to unit `1`, `isRatTrap_scale_down`) is a `CLD` of zero defect (`ratTrap_CLD`); the union over the decomposition (`cld_iUnion`, a common denominator `prod q0_i`, `ld_list`);
`LD.regular`; the homothety by `u0` (`scaleCongruentRegionDissection`) preserves the angles of every tile and the corner counts (`cntR_map`).
Control: `cld_iUnion_empty` (the empty union is the empty set, zero defect).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.Wk36 Erdos634.CertCoord Erdos634.Draft.Wk43
  Erdos634.Draft.Wk58 Erdos634.LaczL22 Erdos634.Realizable Erdos634.Draft.Wk71 Erdos634.LaczL35 Erdos634.Draft.Wk38 Erdos634.Draft.Wk68
  Erdos634.Draft.Wk69 Erdos634.Laczkovich9z6

namespace Erdos634.Draft.Wk71

/-- a finite family of zero-defect `CLD` pieces with disjoint interiors has a zero-defect union -/
theorem cld_iUnion {ι : Type*} [Fintype ι] (R : RTri) (S : ι → Set Plane) (hS : ∀ i, CLD R (S i) (fun _ => 0))
    (hdj : Pairwise fun i j => Disjoint (interior (S i)) (interior (S j))) : CLD R (⋃ i, S i) (fun _ => 0) := by
  classical
  choose q0 hq0 using hS
  refine ⟨∏ i, q0 i, fun m hm => ?_⟩
  have key := ld_list (Mq R m) ((Finset.univ : Finset ι).toList.map (fun i => (S i, fun _ : Plane => (0 : ℤ))))
    (by
      intro p hp
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hp
      obtain ⟨i, rfl⟩ := hp
      exact hq0 i m ((Finset.dvd_prod_of_mem q0 (Finset.mem_univ i)).trans hm))
    (by
      rw [List.pairwise_map]
      exact (Finset.univ.nodup_toList).imp (fun {i j} hij => hdj hij))
  refine LD.congr_d (LD.congr_R key ?_) (fun X => ?_)
  · ext x; simp
  · simp

/-- control: the empty family has the empty union -/
theorem cld_iUnion_empty (R : RTri) : CLD R (⋃ i : Empty, (∅ : Set Plane)) (fun _ => 0) :=
  cld_iUnion R (fun _ => ∅) (fun i => i.elim) (fun i => i.elim)

theorem angleAt_Mq (R : RTri) (q : ℕ+) (j : Fin 3) : angleAt (Mq R q) j = vang R.Δ (Equiv.swap (1 : Fin 3) 2 j) := by
  have hq : (0 : ℝ) < 1 / ((q : ℕ) : ℝ) := by have := q.pos; positivity
  have e1 : angleAt (Mq R q) j = angleAt (scaleTri (1 / ((q : ℕ) : ℝ)) hq.ne' R.Δ) (Equiv.swap (1 : Fin 3) 2 j) := by
    unfold Mq
    unfold angleAt cornerAngle
    simp only [Tri.relabel_pts]
    rcases perm_pair (Equiv.swap (1 : Fin 3) 2) j with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact EuclideanGeometry.angle_comm _ _ _
  rw [e1]
  exact Erdos634.Draft.Wk40.scale_ang R.Δ _ hq _

theorem angleAt_hom (T : Tri) (u0 : ℝ) (hu0 : 0 < u0) (j : Fin 3) :
    angleAt (Erdos634.DissectionMap.mapTri (homothetyEquiv 0 u0 hu0.ne') T) j = angleAt T j := by
  have hne : ∀ x y : Fin 3, x ≠ y → T.pts x ≠ T.pts y := fun x y hxy he => hxy (T.indep.injective he)
  have h1 : ∀ j : Fin 3, j + 1 ≠ j := by decide
  have h2 : ∀ j : Fin 3, j + 2 ≠ j := by decide
  unfold angleAt
  exact cornerAngle_scale_map (fun p => homothetyEquiv 0 u0 hu0.ne' p) u0 hu0
    (fun x y => by rw [homothetyEquiv_dist, abs_of_pos hu0])
    (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) (hne _ _ (h1 j)) (hne _ _ (h2 j))

theorem angleAt_hom' (e : Plane ≃ᵃ[ℝ] Plane) (T : Tri) (u0 : ℝ) (hu0 : 0 < u0) (he : e = homothetyEquiv 0 u0 hu0.ne') (j : Fin 3) :
    angleAt (Erdos634.DissectionMap.mapTri e T) j = angleAt T j := by
  subst he; exact angleAt_hom T u0 hu0 j

/-- **R11d.G7.**  A rational trapezoid decomposition and a rational triangle with the angle `delta` at vertex `1` give a REGULAR tiling. -/
theorem trapDecR_regular {M : ℕ} [NeZero M] (P : ConvPoly M) (R : RTri) {δ : ℝ} (hδ : vang R.Δ 1 = δ) (h0 : 0 < δ)
    (h1 : δ < Real.pi) {u0 : ℝ} (hu0 : 0 < u0) {k : ℕ} (hdec : TrapDecR u0 (Real.pi - δ) δ P.carrier k) :
    ∃ (N : ℕ) (T : PolyTiling N M), T.P = P ∧ RegularPQ T.C ∧ angleAt T.C.model 0 = vang R.Δ 0 ∧
      angleAt T.C.model 1 = vang R.Δ 2 ∧ angleAt T.C.model 2 = vang R.Δ 1 := by
  obtain ⟨F, -, hrat, hU, hdisj⟩ := hdec
  have hsc : ∀ T : F, ∃ T1, IsRatTrap 1 (Real.pi - δ) δ T1 ∧ (T : Set Plane) = (fun z : Plane => u0 • z) '' T1 :=
    fun T => isRatTrap_scale_down hu0 (hrat T T.2)
  choose S1 hS1rat hS1eq using hsc
  have hcld : ∀ i : F, CLD R (S1 i) (fun _ => 0) := fun i => ratTrap_CLD R hδ h0 h1 (hS1rat i)
  set e : Plane ≃ᵃ[ℝ] Plane := homothetyEquiv 0 u0 hu0.ne' with he
  have hT : ∀ i : F, (i : Set Plane) = e '' S1 i := fun i => by rw [hS1eq i, he, smul_image_eq u0 hu0]
  have hdj : Pairwise fun i j : F => Disjoint (interior (S1 i)) (interior (S1 j)) := by
    intro i j hij
    apply disjoint_interior_of_image e
    rw [← hT i, ← hT j]
    exact hdisj i i.2 j j.2 (fun h => hij (Subtype.ext h))
  obtain ⟨q0, hq0⟩ := cld_iUnion R S1 hcld hdj
  have hL := hq0 q0 dvd_rfl
  obtain ⟨N, C, hmod, hreg, hR⟩ := LD.regular hL
  let C' := scaleCongruentRegionDissection 0 u0 hu0.ne' C
  have hreg' : C'.region = P.carrier := by
    show e '' C.region = P.carrier
    have hUF : (⋃ i : F, ((i : Set Plane))) = ⋃₀ (F : Set (Set Plane)) := by
      ext z
      simp
    rw [hreg, Set.image_iUnion]
    have h3 : ∀ i : F, e '' S1 i = (i : Set Plane) := fun i => (hT i).symm
    simp only [h3]
    rw [hUF, hU]
  have hang : ∀ j : Fin 3, angleAt C'.model j = vang R.Δ (Equiv.swap (1 : Fin 3) 2 j) := by
    intro j
    show angleAt (Erdos634.DissectionMap.mapTri e C.model) j = _
    rw [angleAt_hom' e _ u0 hu0 he, hmod, angleAt_Mq]
  refine ⟨N, ⟨C', P, hreg'⟩, rfl, ?_, ?_, ?_, ?_⟩
  · obtain ⟨idx, hidx, hcnt⟩ := hR
    refine ⟨idx, fun i v => ?_, fun Y => ?_⟩
    · show angleAt (Erdos634.DissectionMap.mapTri e C.model) (idx i v) =
        angleAt (Erdos634.DissectionMap.mapTri e (C.tile i)) v
      rw [angleAt_hom' e _ u0 hu0 he, angleAt_hom' e _ u0 hu0 he]
      exact hidx i v
    · obtain ⟨X, rfl⟩ := e.toEquiv.surjective Y
      have c0 := Erdos634.Draft.Wk40.cntR_map C C' idx e.toEquiv (fun i k => rfl) X 0
      have c1 := Erdos634.Draft.Wk40.cntR_map C C' idx e.toEquiv (fun i k => rfl) X 1
      rw [c0, c1]
      exact hcnt X
  · rw [hang 0]; rfl
  · rw [hang 1]; rfl
  · rw [hang 2]; rfl

#print axioms Erdos634.Draft.Wk71.cld_iUnion
#print axioms Erdos634.Draft.Wk71.trapDecR_regular

end Erdos634.Draft.Wk71
