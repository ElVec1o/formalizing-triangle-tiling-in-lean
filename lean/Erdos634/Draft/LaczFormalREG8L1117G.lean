-- Draft/LaczFormalREG8L1117G.lean -- BM-L1117 chunk G: LAST FLAVOUR (mirror of chunk F).  The corner tile T1 at the polygon vertex A (angle alpha) has its c edge on the INCOMING side
--   (the LAST step of the walk ending at A), and the side has a step before it.  Then the tile of the step before has its ALPHA corner at the junction Pt.
-- NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.1974 v7, Lemma 11.17), Beeson-Rosu, Zhang, Laczkovich.
import Erdos634.Draft.LaczFormalREG8L1117F

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ} [NeZero M]

theorem opp_ray2 {A Pt X' : Plane} {d : V2} (h1 : Par (toV2 (A - Pt)) d) (h2 : Par (toV2 (Pt - X')) d) :
    ∃ s : ℝ, 0 < s ∧ X' - Pt = (-s) • (A - Pt) := by
  obtain ⟨c1, hc1, e1⟩ := h1.smul
  obtain ⟨c2, hc2, e2⟩ := h2.smul
  refine ⟨c2 / c1, div_pos hc2 hc1, toV2_inj' ?_⟩
  have e3 : toV2 (X' - Pt) = (-(c2 * d.1), -(c2 * d.2)) := by
    have : toV2 (X' - Pt) = (-(toV2 (Pt - X')).1, -(toV2 (Pt - X')).2) := by unfold toV2; ext <;> simp
    rw [this, e2]
  have e4 : toV2 ((-(c2 / c1)) • (A - Pt)) = ((-(c2 / c1)) * (toV2 (A - Pt)).1, (-(c2 / c1)) * (toV2 (A - Pt)).2) := by
    unfold toV2; ext <;> simp
  rw [e4, e1, e3]
  have hc1' : c1 ≠ 0 := hc1.ne'
  ext <;> simp <;> field_simp

theorem last_flavor {C : CongruentRegionDissection N} [HasFansC C.toRegionDissection] {P : ConvPoly M} {idx : Fin N → Equiv.Perm (Fin 3)} (S : Ctx C P idx)
    (kA : Fin M) (hkA : P.angle (kA + 1) = C.model.angleAt 0) {Lo Li : List (Fin N × Plane × Plane)}
    (Wo : WalkT C.toRegionDissection (toV2 (P.e (kA + 1))) (P.v (kA + 1)) (P.v (kA + 1 + 1)) Lo)
    (Wi : WalkT C.toRegionDissection (toV2 (P.e kA)) (P.v kA) (P.v (kA + 1)) Li)
    {j1 j3 : Fin N} {Pt X' : Plane} {Li' : List (Fin N × Plane × Plane)}
    (hLi : Li = Li' ++ [(j3, X', Pt), (j1, Pt, P.v (kA + 1))]) (hc : dist Pt (P.v (kA + 1)) = slen C 2) :
    ∃ k, (C.tile j3).pts k = Pt ∧ idx j3 k = 0 := by
  subst hLi
  have Wi' : WalkT C.toRegionDissection (toV2 (P.e kA)) (P.v kA) (P.v (kA + 1)) ((Li' ++ [(j3, X', Pt)]) ++ [(j1, Pt, P.v (kA + 1))]) := by
    simpa using Wi
  obtain ⟨Wi0, hS2, -⟩ := walkT_last_inv Wi'
  obtain ⟨-, hS3, -⟩ := walkT_last_inv Wi0
  obtain ⟨t, ht0, ht1, hPte⟩ := walkT_open_side C.toRegionDissection P kA Wi (L1 := Li') (x := (j3, X', Pt)) (y := (j1, Pt, P.v (kA + 1))) (L2 := []) (by simp)
  simp only at hPte
  obtain ⟨e, rest, rfl⟩ : ∃ e rest, Lo = e :: rest := List.exists_cons_of_ne_nil (walk_ne_nil C.toRegionDissection P (kA + 1) Wo)
  obtain ⟨jq, X0, Q⟩ := e
  obtain ⟨hX0, hS1, -⟩ := walkT_cons_inv' Wo
  subst hX0
  obtain ⟨-, t', ht0', ht1', hQe⟩ := walkT_head_param C.toRegionDissection P (kA + 1) Wo
  obtain ⟨hj, k0, kQ, kPt, hkQ0, hkPt0, hkPtQ, hp0, hpQ, hpPt, hl0⟩ := corner_tile_vertices C P S.hreg idx S.hidxA S.hβ S.hγ S.hα kA hkA hS1 hS2
  have hj' : j1 = jq := hj.symm
  subst hj'
  have hd : dist ((C.tile j1).pts k0) ((C.tile j1).pts kPt) = slen C (idx j1 kQ) := tile_dist_third C idx S.hidx j1 hkPt0 hkQ0 hkPtQ.symm
  rw [hp0, hpPt, dist_comm] at hd
  have hl2 : idx j1 kQ = 2 := slen_inj S (hd.symm.trans hc)
  have hl1 : idx j1 kPt = 1 := fin3_rest _ _ _ (fun h => hkPt0 ((idx j1).injective h).symm) (fun h => hkPtQ ((idx j1).injective h))
    (fun h => hkQ0 ((idx j1).injective h).symm) hl0 hl2
  have hEF : Pt ≠ Q := fun h => hkPtQ ((C.tile j1).indep.injective (hpPt.trans (h.trans hpQ.symm)))
  obtain ⟨j2', hj2', m, m', hmm, hm, hm'⟩ := chord_other_tile S kA ht0 ht1 ht0' hPte hQe hpPt hpQ hEF
  have hcapQ : cnt C idx ((C.tile j1).pts kQ) 2 ≤ 1 := by
    rw [hpQ]; exact S.hcap (kA + 1) Q ⟨j1, kQ, hpQ⟩ (crs_param_zero P (kA + 1) hQe)
  obtain ⟨j5, m5, hm5, hmγ, hcore⟩ := chord_gamma_core S hkPt0 hkQ0 hkPtQ.symm hl0 hl1 hl2 hcapQ
    ⟨j2', hj2', m, m', hmm, hm.trans hpPt.symm, hm'.trans hpQ.symm⟩
  obtain ⟨kk, f, g, hk, hf, hfk, hgk, hgf, hpar, hleft⟩ := id hS3
  obtain ⟨-, -, -, -, -, -, -, -, hpar2, -⟩ := id hS2
  obtain ⟨s, hs, hsX⟩ := opp_ray2 hpar2 hpar
  have hX' : (C.tile j3).pts kk - (C.tile j1).pts kPt = (-s) • ((C.tile j1).pts k0 - (C.tile j1).pts kPt) := by
    rw [hp0, hpPt, hk]; exact hsX
  refine ⟨f, hf, ?_⟩
  by_contra hne0
  rcases fin3_ne0 _ hne0 with h1 | h2
  · have hc1 := S.hcap1 kA Pt ⟨j3, f, hf⟩ (crs_param_zero P kA hPte)
    have heq := corner_eq_of_cnt_le_one_h1 C idx hc1 hpPt hl1 hf h1
    subst heq
    exact no_through_step hS3 hS2
  · have hc2 := S.hcap kA Pt ⟨j3, f, hf⟩ (crs_param_zero P kA hPte)
    have heq := corner_eq_of_cnt_le_one_h1 C idx hc2 hf h2 (hm5.trans hpPt) hmγ
    exact hcore j3 f kk s hs hfk.symm (hf.trans hpPt.symm) hX' heq

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.last_flavor
