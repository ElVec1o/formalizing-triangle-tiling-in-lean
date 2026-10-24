-- Draft/LaczFormalREG8L1117J.lean -- BM-L1117 chunk J: the BASE PIGEONHOLE.
--   `base_pigeon`: the first and the last step of the base walk are c steps (the corner tiles at A and at C have their c edge on AC) and the base has at most two c steps: contradiction.
--   Printed: "Then the two tiles at A and C account for both c edges that can occur on AC.  Then every tile supported by RS does not have its c edge on AC, and therefore has a gamma angle
--   on AC.  Since these gamma angles do not occur at the endpoints of RS, the number of gamma angles exceeds the number of vertices where they can occur."  Here: `first_flavor` (alpha at R),
--   `last_flavor` (alpha at S), `walk_gamma_tail` (the pigeonhole, along the walk R -> S).
-- NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.1974 v7, Lemma 11.17), Beeson-Rosu, Zhang, Laczkovich.
import Erdos634.Draft.LaczFormalREG8L1117I

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ} [NeZero M]

theorem base_pigeon {C : CongruentRegionDissection N} [HasFansC C.toRegionDissection] {P : ConvPoly 3} {idx : Fin N → Equiv.Perm (Fin 3)} (S : Ctx C P idx) (k : Fin 3)
    (hX0 : P.angle (k + 1) = C.model.angleAt 0) (hX1 : P.angle (k + 1 + 1) = C.model.angleAt 0)
    {L0 L1 L2 : List (Fin N × Plane × Plane)}
    (W0 : WalkT C.toRegionDissection (toV2 (P.e (k + 1))) (P.v (k + 1)) (P.v (k + 1 + 1)) L0)
    (W1 : WalkT C.toRegionDissection (toV2 (P.e (k + 1 + 1))) (P.v (k + 1 + 1)) (P.v (k + 1 + 1 + 1)) L1)
    (W2 : WalkT C.toRegionDissection (toV2 (P.e k)) (P.v k) (P.v (k + 1)) L2)
    (hfirst : ∃ j R rest, L0 = (j, P.v (k + 1), R) :: rest ∧ dist (P.v (k + 1)) R = slen C 2)
    (hlast : ∃ L' j S', L0 = L' ++ [(j, S', P.v (k + 1 + 1))] ∧ dist S' (P.v (k + 1 + 1)) = slen C 2)
    (h0 : ccs C L0 ≤ 2) : False := by
  obtain ⟨j, R, rest, hL0, hcR⟩ := hfirst
  obtain ⟨L', jl, S', hL0', hcS⟩ := hlast
  obtain ⟨hA0, hA1, hA2⟩ := corner_alpha_counts C P S.hreg idx S.hidxA S.hβ S.hγ S.hα k hX0
  obtain ⟨hB0, hB1, hB2⟩ := corner_alpha_counts C P S.hreg idx S.hidxA S.hβ S.hγ S.hα (k + 1) hX1
  subst hL0
  obtain ⟨-, hS1, W0'⟩ := walkT_cons_inv' W0
  rcases L' with _ | ⟨e0, L''⟩
  · simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hL0'
    obtain ⟨⟨hj, hS', hR⟩, hrest⟩ := hL0'
    obtain ⟨kk, f, hk, hf, hfk, hlab⟩ := c_step_labels S hS1 hcR
    have h0' : idx j kk = 0 := corner_label_zero hA1 hA2 hk
    have h1' : idx j f = 1 := by rcases hlab with ⟨-, h⟩ | ⟨h, -⟩ <;> [exact h; (rw [h0'] at h; exact absurd h (by decide))]
    have hRf : (C.tile j).pts f = P.v (k + 1 + 1) := hf.trans hR
    have := cnt_pos_of_corner_h1 C idx hRf h1'
    omega
  · simp only [List.cons_append, List.cons.injEq] at hL0'
    obtain ⟨he0, hrest⟩ := hL0'
    subst he0
    rcases L'' with _ | ⟨e4, M⟩
    · -- case B: the base is two steps
      simp only [List.nil_append] at hrest
      subst hrest
      obtain ⟨hSR, hS2, -⟩ := walkT_cons_inv' W0'
      have hSR' : R = S' := hSR.symm
      subst hSR'
      obtain ⟨kk, hkk, hl0⟩ := first_flavor S k hX0 W0 W2 rfl hcR
      obtain ⟨kk', f', hk', hf', hfk', hlab⟩ := c_step_labels S hS2 hcS
      have hf0 : idx jl f' = 0 := corner_label_zero hB1 hB2 hf'
      have hkk' : kk' = kk := (C.tile jl).indep.injective (hk'.trans hkk.symm)
      subst hkk'
      rcases hlab with ⟨-, h⟩ | ⟨h, -⟩
      · rw [hf0] at h; exact absurd h (by decide)
      · rw [hl0] at h; exact absurd h (by decide)
    · -- case C: at least one inner step
      subst hrest
      obtain ⟨M2, x, hMid2⟩ := (List.eq_nil_or_concat' (e4 :: M)).resolve_left (List.cons_ne_nil _ _)
      obtain ⟨j4, R4, X4⟩ := e4
      obtain ⟨j3, X3, Pt3⟩ := x
      obtain ⟨Wmid, hSl, -⟩ := walkT_last_inv W0'
      obtain ⟨hR4, hS4, -⟩ := walkT_cons_inv' Wmid
      have hR4' : R = R4 := hR4.symm
      subst hR4'
      have Wmid' : WalkT C.toRegionDissection (toV2 (P.e (k + 1))) R S' (M2 ++ [(j3, X3, Pt3)]) := hMid2 ▸ Wmid
      obtain ⟨-, hS3, hPt3⟩ := walkT_last_inv Wmid'
      have hPt3' : S' = Pt3 := hPt3.symm
      subst hPt3'
      -- alpha at R (tile j4) and alpha at S' (tile j3)
      obtain ⟨kk4, hkk4, hl4⟩ := first_flavor S k hX0 W0 W2 rfl hcR
      obtain ⟨kk3, hkk3, hl3⟩ := last_flavor S (k + 1) hX1 W1 W0 (Li' := (j, P.v (k + 1), R) :: M2) (j1 := jl) (j3 := j3) (X' := X3) (Pt := S')
        (by rw [hMid2]; simp) hcS
      -- the inner steps are not c steps
      have hcc : ccs C ((j4, R, X4) :: M) = 0 := by
        have h1 := ccs_cons C (j, P.v (k + 1), R) ((j4, R, X4) :: M ++ [(jl, S', P.v (k + 1 + 1))])
        rw [ccs_append, ccs_single C (jl, S', P.v (k + 1 + 1)) hcS] at h1
        have h2 : (if dist (j, P.v (k + 1), R).2.1 (j, P.v (k + 1), R).2.2 = slen C 2 then 1 else 0) = 1 := if_pos hcR
        omega
      have hne := (ccs_zero_iff C _).mp hcc
      have hline : crs (toV2 (P.e (k + 1))) (toV2 (R - P.v (k + 1))) = 0 := by
        obtain ⟨-, -, -, -, -, -, -, -, hpar, -⟩ := id hS1
        exact crs_of_par hpar
      have hall := walk_gamma_tail C idx (d := toV2 (P.e (k + 1))) (X0 := P.v (k + 1)) (S.hcap (k + 1)) Wmid hline
        (fun e he => step_gamma_of_ne_c S (walkT_mem_step Wmid e he) (hne e he))
        (by
          intro e he heY k' hk'
          have hxm : (j3, X3, S') ∈ (j4, R, X4) :: M := by rw [hMid2]; simp
          have hee : e = (j3, X3, S') := walkT_head_unique W0 e (List.mem_cons_of_mem _ (List.mem_append_left _ he))
            (j3, X3, S') (List.mem_cons_of_mem _ (List.mem_append_left _ hxm)) heY
          subst hee
          have : k' = kk3 := (C.tile j3).indep.injective (hk'.trans hkk3.symm)
          subst this
          rw [hl3]; decide)
        (j4, R, X4) (List.mem_cons_self ..)
      obtain ⟨k', hk', hk2⟩ := hall
      have : k' = kk4 := (C.tile j4).indep.injective (hk'.trans hkk4.symm)
      subst this
      rw [hl4] at hk2
      exact absurd hk2 (by decide)

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.base_pigeon
