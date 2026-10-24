-- Draft/LaczFormalREG8L1117F.lean -- BM-L1117 chunk F: FIRST FLAVOUR.  The corner tile T1 at the polygon vertex A (angle alpha) has its c edge on the OUTGOING side, and the side has a second step.
--   Then the tile of the second step has its ALPHA corner at the junction Pt (printed: "Hence T2 has its alpha angle there ... the next tile on AC, with western vertex at R, has angle alpha at R").
--   Ingredients: corner tile T1 = (A alpha, Pt beta, Q gamma) (`corner_tile_vertices`), the chord Pt Q holds a second tile T2 (`chord_other_tile`), T2 has its gamma at Pt and is no tile with a
--   neighbour of Pt on the ray opposite to A (`chord_gamma_core`, angle sum pi - beta = 3 alpha vs gamma = 2 alpha), beta at Pt belongs to T1 only (`hcap1`).
-- NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.1974 v7, Lemma 11.17), Beeson-Rosu, Zhang, Laczkovich.
import Erdos634.Draft.LaczFormalREG8L1117E
import Erdos634.Draft.BeesonIso4a

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ} [NeZero M]

theorem fin3_rest : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c → a = 0 → c = 2 → b = 1 := by
  intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
theorem fin3_ne0 : ∀ x : Fin 3, x ≠ 0 → x = 1 ∨ x = 2 := by
  intro x; fin_cases x <;> simp

theorem first_flavor {C : CongruentRegionDissection N} [HasFansC C.toRegionDissection] {P : ConvPoly M} {idx : Fin N → Equiv.Perm (Fin 3)} (S : Ctx C P idx)
    (kA : Fin M) (hkA : P.angle (kA + 1) = C.model.angleAt 0) {Lo Li : List (Fin N × Plane × Plane)}
    (Wo : WalkT C.toRegionDissection (toV2 (P.e (kA + 1))) (P.v (kA + 1)) (P.v (kA + 1 + 1)) Lo)
    (Wi : WalkT C.toRegionDissection (toV2 (P.e kA)) (P.v kA) (P.v (kA + 1)) Li)
    {j1 j4 : Fin N} {Pt X' : Plane} {Lo' : List (Fin N × Plane × Plane)}
    (hLo : Lo = (j1, P.v (kA + 1), Pt) :: (j4, Pt, X') :: Lo') (hc : dist (P.v (kA + 1)) Pt = slen C 2) :
    ∃ k, (C.tile j4).pts k = Pt ∧ idx j4 k = 0 := by
  subst hLo
  obtain ⟨-, hS1, W'⟩ := walkT_cons_inv' Wo
  obtain ⟨-, hS4, -⟩ := walkT_cons_inv' W'
  obtain ⟨t', ht0', ht1', hPt⟩ := walkT_open_side C.toRegionDissection P (kA + 1) Wo (L1 := []) (x := (j1, P.v (kA + 1), Pt)) (y := (j4, Pt, X')) (L2 := Lo') rfl
  simp only at hPt
  have hLi : Li ≠ [] := walk_ne_nil C.toRegionDissection P kA Wi
  obtain ⟨L0, b, rfl⟩ := (List.eq_nil_or_concat' Li).resolve_left hLi
  obtain ⟨j2, Q, A'⟩ := b
  obtain ⟨Wi0, hS2, hA'⟩ := walkT_last_inv Wi
  subst hA'
  obtain ⟨hj, k0, k1, k2, hk10, hk20, hk21, hp0, hp1, hp2, hl0⟩ := corner_tile_vertices C P S.hreg idx S.hidxA S.hβ S.hγ S.hα kA hkA hS1 hS2
  subst hj
  have hd : dist ((C.tile j1).pts k0) ((C.tile j1).pts k1) = slen C (idx j1 k2) := tile_dist_third C idx S.hidx j1 hk10 hk20 hk21
  rw [hp0, hp1] at hd
  have hl2 : idx j1 k2 = 2 := slen_inj S (hd.symm.trans hc)
  have hl1 : idx j1 k1 = 1 := fin3_rest _ _ _ (fun h => hk10 ((idx j1).injective h).symm) (fun h => hk21 ((idx j1).injective h).symm)
    (fun h => hk20 ((idx j1).injective h).symm) hl0 hl2
  -- Q lies on the open incoming side
  have hQ : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ Q = (1 - t) • P.v kA + t • P.v (kA + 1) := by
    rcases List.eq_nil_or_concat' L0 with h0 | ⟨L1, x, rfl⟩
    · exfalso
      subst h0
      have hQ0 : P.v kA = Q := walkT_nil_inv' Wi0
      have hcn := cnt2_corner_zero C P S.hreg idx S.hidxA S.hβ S.hγ S.hα S.hPang kA
      have := cnt_pos_of_corner_h1 C idx (hp2.trans hQ0.symm) hl2
      omega
    · exact walkT_open_side C.toRegionDissection P kA Wi (L1 := L1) (x := x) (y := (j1, Q, P.v (kA + 1))) (L2 := []) (by simp)
  obtain ⟨t, ht0, ht1, hQe⟩ := hQ
  have hEF : Q ≠ Pt := fun h => hk21 ((C.tile j1).indep.injective (hp2.trans (h.trans hp1.symm)))
  obtain ⟨j2', hj2', m, m', hmm, hm, hm'⟩ := chord_other_tile S kA ht0 ht1 ht0' hQe hPt hp2 hp1 hEF
  have hcapQ : cnt C idx ((C.tile j1).pts k2) 2 ≤ 1 := by
    rw [hp2]; exact S.hcap kA Q ⟨j1, k2, hp2⟩ (crs_param_zero P kA hQe)
  obtain ⟨j5, m5, hm5, hmγ, hcore⟩ := chord_gamma_core S hk10 hk20 hk21 hl0 hl1 hl2 hcapQ
    ⟨j2', hj2', m', m, hmm.symm, hm'.trans hp1.symm, hm.trans hp2.symm⟩
  obtain ⟨kk, f, g, hk, hf, hfk, hgk, hgf, hpar, hleft⟩ := id hS4
  obtain ⟨-, -, -, -, -, -, -, -, hpar1, -⟩ := id hS1
  obtain ⟨s, hs, hsX⟩ := opp_ray hpar1 hpar
  have hX' : (C.tile j4).pts f - (C.tile j1).pts k1 = (-s) • ((C.tile j1).pts k0 - (C.tile j1).pts k1) := by
    rw [hp0, hp1, hf]; exact hsX
  refine ⟨kk, hk, ?_⟩
  by_contra hne0
  rcases fin3_ne0 _ hne0 with h1 | h2
  · have hc1 := S.hcap1 (kA + 1) Pt ⟨j4, kk, hk⟩ (crs_of_par hpar1)
    have heq := corner_eq_of_cnt_le_one_h1 C idx hc1 hp1 hl1 hk h1
    subst heq
    exact no_through_step hS1 hS4
  · have hc2 := S.hcap (kA + 1) Pt ⟨j4, kk, hk⟩ (crs_of_par hpar1)
    have heq := corner_eq_of_cnt_le_one_h1 C idx hc2 hk h2 (hm5.trans hp1) hmγ
    exact hcore j4 kk f s hs hfk (hk.trans hp1.symm) hX' heq

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.first_flavor
