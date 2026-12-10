import Mathlib
import Erdos634.Draft.Wk77B
import Erdos634.Draft.Wk77E
import Erdos634.Draft.Wk26L62Kite
import Erdos634.Draft.Wk29L62Final

/-!
# Wk77F: DCG 48 Lemma 6.2 (both clauses in one statement); two further witnesses (2026-11-28)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (DCG 48 (2012), Lemmas 4.4, 4.5, 6.2), Beeson, Beeson-Zhang.

* `lemma62_printed`: printed Lemma 6.2 in the printed context, both clauses: `alpha != beta`: no kite pair; `alpha = beta`: every kite pair is a parallelogram.  Assembly of
  `Wk29L62Final.lemma62_alpha_ne_beta_printed` and `Wk26L62Kite.lemma62_alpha_eq_beta_print`.  WITNESS STATUS: clause 1 context witnessed (204-tile octagon, `lemma62_printed_witness`);
  clause 2: NO instance of a kite pair in the printed context is known (possibly vacuous; no emptiness proof); its local core is witnessed by the two-tile square (`Wk26L62KiteWit.kite_witness`).
* `lemma44_witness_no_gc`: in the `Wk77E` rectangle the printed `Gamma_c` clause of Lemma 4.4 also holds at the interior bottom vertex.
* `other_side_witness`: the geometric step of `Wk77B` (`other_side_of_inner_point`) has satisfiable hypotheses (three-triangle region dissection, not congruent tiles).
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.CertCoord Erdos634.CertGeom

namespace Erdos634.Draft.LaczFormal.RG
namespace Wk77F

/-- **Printed Laczkovich Lemma 6.2**, both clauses, in the printed context (Case II, subcase IIc, regular tiling of the polygon, `P = N`). -/
theorem lemma62_printed {N M : ℕ} [NeZero M] (T : PolyTiling N M) (hreg : RegularPQ T.C)
    (h1 : angleAt T.C.model 2 < Real.pi / 2) (h3 : angleAt T.C.model 2 ≠ Real.pi / 3)
    (hab : Comm (slen T.C 0) (slen T.C 1)) (hac : ¬ Comm (slen T.C 0) (slen T.C 2))
    (hP : ∀ j : Fin M, T.P.angle j = angleAt T.C.model 0 + angleAt T.C.model 1) :
    (angleAt T.C.model 0 ≠ angleAt T.C.model 1 →
      ∃ idx : Fin N → Equiv.Perm (Fin 3), CaseC T.C idx ∧ ∀ X Y : Plane, ¬ GKite T.C idx X Y) ∧
    (angleAt T.C.model 0 = angleAt T.C.model 1 →
      ∀ idx : Fin N → Equiv.Perm (Fin 3), CaseC T.C idx → ∀ X Y : Plane, GKite T.C idx X Y →
        ∃ (i j : Fin N) (A B : Plane), i ≠ j ∧ Set.range (T.C.tile i).pts = {X, Y, A} ∧
          Set.range (T.C.tile j).pts = {X, Y, B} ∧ X + Y = A + B ∧ ¬ Collinear ℝ ({X, Y, A} : Set Plane)) :=
  ⟨fun hne => Erdos634.Draft.Wk29L62Final.lemma62_alpha_ne_beta_printed T hreg h1 h3 hab hac hP hne,
    fun he idx hC _ _ hk => Erdos634.Draft.Wk26L62Kite.lemma62_alpha_eq_beta_print T hreg h1 h3 hab hac hP he idx hC hk⟩

/-- No edge of `Gamma_c` starts at the interior bottom vertex of the `Wk77E` rectangle. -/
theorem lemma44_witness_no_gc (H : Plane) : ¬ GcEdge Wk77E.R8 (mkPt 2 0) H := by
  haveI : HasFansC Wk77E.R8.toRegionDissection := hasFansC_poly _ Wk77E.PR Wk77E.R8_region
  have hC : CaseC Wk77E.R8 Wk77E.id8 :=
    ⟨Wk77E.R8_hidx, Wk77E.R8_hidxA, Wk77E.R8_regc, Wk30L44.notComb_swap Wk77E.R8_notComb⟩
  refine gc_no_boundary Wk77E.R8 Wk77E.id8 hC ?_
  rw [Wk77E.R8_region]
  refine not_interior_of_c_zero Wk77E.PR (i := 0) ?_
  unfold ConvPoly.c ConvPoly.e cross2
  rw [Wk77E.PR_v0, Wk77E.PR_v1]
  simp [mkPt]

noncomputable def J : Tri := mkTri 0 0 4 0 2 (-2) (by norm_num [det3])

theorem J_pts (k : Fin 3) : J.pts k = ![mkPt 0 0, mkPt 4 0, mkPt 2 (-2)] k := by fin_cases k <;> rfl

theorem J_disj (i : Fin 2) : Disjoint (interior (Wk77E.T (Fin.castLE (by decide) i)).carrier) (interior J.carrier) := by
  refine (disj_int (disj_aff (linF 0 1) (linF_ne (c := 0) (d := 1) (by norm_num)) 0 (A := J.carrier) ?_ ?_)).symm
  · intro x hx
    rw [linF_apply]
    have hconv : Convex ℝ ((linF 0 1) ⁻¹' Set.Iic 0) := (convex_Iic (0:ℝ)).affine_preimage _
    have hsub : J.carrier ⊆ (linF 0 1) ⁻¹' Set.Iic 0 := by
      refine convexHull_min ?_ hconv
      rintro _ ⟨k, rfl⟩
      show linF 0 1 (J.pts k) ≤ 0
      rw [linF_apply, J_pts]
      fin_cases k <;> simp [mkPt]
    have h' : linF 0 1 x ≤ 0 := hsub hx
    rwa [linF_apply] at h'
  · intro x hx
    rw [linF_apply]
    have := Wk77E.ge_on (Fin.castLE (by decide) i) 0 1 0 (fun k => by
      fin_cases i <;> fin_cases k <;> simp [Wk77E.co]) x hx
    exact this

noncomputable def tiles3 : Fin 3 → Tri := ![Wk77E.T 0, Wk77E.T 1, J]

noncomputable def Q3 : RegionDissection 3 where
  region := ⋃ i, (tiles3 i).carrier
  tile := tiles3
  covers := rfl
  interiors_disjoint := by
    intro i j hij
    have a : Disjoint (interior (Wk77E.T 0).carrier) (interior (Wk77E.T 1).carrier) := Wk77E.pair 0 1 (by decide)
    have b : Disjoint (interior (Wk77E.T 0).carrier) (interior J.carrier) := J_disj 0
    have c : Disjoint (interior (Wk77E.T 1).carrier) (interior J.carrier) := J_disj 1
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact a
    · exact b
    · exact a.symm
    · exact absurd rfl hij
    · exact c
    · exact b.symm
    · exact c.symm
    · exact absurd rfl hij

/-- The hypotheses of `Wk77.other_side_of_inner_point` are satisfiable, and the conclusion is obtained for them. -/
theorem other_side_witness : ∃ (d : V2) (V : Plane) (V0 V1 : Plane) (σ : ℝ),
    TriStep (Q3.tile 2) (neg2 d) V1 V0 ∧ 0 < σ ∧ σ < 1 ∧ V = V0 + σ • (V1 - V0) := by
  have hA : TriStep (Q3.tile 0) (4, 0) (mkPt 0 0) (mkPt (0 + 2) 0) := by
    have := Wk77E.supp0.1
    rw [Wk77E.PR_e0] at this
    exact this
  have hB : TriStep (Q3.tile 1) (4, 0) (mkPt (0 + 2) 0) (mkPt (2 + 2) 0) := by
    have := Wk77E.supp1.1
    rw [Wk77E.PR_e0] at this
    have e : (mkPt (0 + 2) 0 : Plane) = mkPt 2 0 := by norm_num
    rw [e]; exact this
  have hV : (mkPt (0 + 2) 0 : Plane) ∈ openSegment ℝ ((Q3.tile 2).pts 0) ((Q3.tile 2).pts 1) := by
    show _ ∈ openSegment ℝ (J.pts 0) (J.pts 1)
    rw [J_pts, J_pts]
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext n; fin_cases n <;> simp [mkPt] <;> norm_num
  obtain ⟨V0, V1, σ, h⟩ := Wk77.other_side_of_inner_point Q3 hA hB (j := 2) (k := 0) (k' := 1) (by decide) hV
  exact ⟨(4, 0), _, V0, V1, σ, h⟩

end Wk77F
end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.Wk77F.lemma62_printed
#print axioms Erdos634.Draft.LaczFormal.RG.Wk77F.lemma44_witness_no_gc
#print axioms Erdos634.Draft.LaczFormal.RG.Wk77F.other_side_witness
