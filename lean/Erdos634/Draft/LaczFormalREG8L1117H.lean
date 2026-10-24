-- Draft/LaczFormalREG8L1117H.lean -- BM-L1117 chunk H: corner dichotomy, uniqueness of heads along a walk, the case P = B (both legs one c step).
--   `corner_c_dichotomy`: at a polygon vertex of angle alpha the first outgoing and last incoming steps belong to ONE tile whose c edge lies on one of the two sides.
--   `walkT_head_unique`: two steps of one walk with the same head coincide.
--   `legs_both_single`: PRINTED GAP (g1): the case that the c edge of T1 is all of AB.  If both legs are single c edges, the unique beta corner of B would belong to the tile of each leg,
--       so the two legs are two c edges of ONE tile, sharing B: its vertices X1 and X0 would coincide.
-- NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.1974 v7, Lemma 11.17), Beeson-Rosu, Zhang, Laczkovich.
import Erdos634.Draft.LaczFormalREG8L1117G

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ} [NeZero M]

theorem fin3_has_two : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → a = 0 → b = 2 ∨ c = 2 := by
  intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp

theorem corner_c_dichotomy {C : CongruentRegionDissection N} [HasFansC C.toRegionDissection] {P : ConvPoly M} {idx : Fin N → Equiv.Perm (Fin 3)} (S : Ctx C P idx)
    (kA : Fin M) (hkA : P.angle (kA + 1) = C.model.angleAt 0) {j1 j2 : Fin N} {U1 U2 : Plane}
    (hS1 : TriStep (C.tile j1) (toV2 (P.e (kA + 1))) (P.v (kA + 1)) U1) (hS2 : TriStep (C.tile j2) (toV2 (P.e kA)) U2 (P.v (kA + 1))) :
    j1 = j2 ∧ (dist (P.v (kA + 1)) U1 = slen C 2 ∨ dist U2 (P.v (kA + 1)) = slen C 2) := by
  obtain ⟨hj, k0, k1, k2, hk10, hk20, hk21, hp0, hp1, hp2, hl0⟩ := corner_tile_vertices C P S.hreg idx S.hidxA S.hβ S.hγ S.hα kA hkA hS1 hS2
  refine ⟨hj, ?_⟩
  subst hj
  have d1 : dist ((C.tile j1).pts k0) ((C.tile j1).pts k1) = slen C (idx j1 k2) := tile_dist_third C idx S.hidx j1 hk10 hk20 hk21
  have d2 : dist ((C.tile j1).pts k0) ((C.tile j1).pts k2) = slen C (idx j1 k1) := tile_dist_third C idx S.hidx j1 hk20 hk10 (Ne.symm hk21)
  rw [hp0, hp1] at d1
  rw [hp0, hp2] at d2
  rcases fin3_has_two _ _ _ (fun h => hk10 ((idx j1).injective h).symm) (fun h => hk20 ((idx j1).injective h).symm)
      (fun h => hk21 ((idx j1).injective h).symm) hl0 with h | h
  · right
    rw [dist_comm, d2, h]
  · left
    rw [d1, h]

theorem fin3_last : ∀ a b c d : Fin 3, b ≠ a → c ≠ a → c ≠ b → d ≠ b → d ≠ c → d = a := by
  intro a b c d; fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp

theorem walkT_head_unique {D : RegionDissection N} {d : V2} {X Y : Plane} {L : List (Fin N × Plane × Plane)} (W : WalkT D d X Y L) :
    ∀ e ∈ L, ∀ e' ∈ L, e.2.2 = e'.2.2 → e = e' := by
  induction W with
  | nil X => intro e he; exact absurd he List.not_mem_nil
  | @cons i X X' Y L hS W ih =>
    have key : ∀ e' ∈ L, e'.2.2 ≠ X' := by
      intro e' he' h
      obtain ⟨Lp, Lq, hLe⟩ := List.append_of_mem he'
      obtain ⟨W1, W2⟩ := walkT_split W hLe
      obtain ⟨T, hT0, hT, -⟩ := walkT_progress W1
      have hS' := walkT_mem_step W e' he'
      obtain ⟨-, -, -, -, -, -, -, -, hpar, -⟩ := hS'
      obtain ⟨c, hc, hcw⟩ := hpar.smul
      have hd0 : d ≠ 0 := hpar.ne_right
      have h1 : toV2 (e'.2.2 - X') = ((T + c) * d.1, (T + c) * d.2) := by
        have : toV2 (e'.2.2 - X') = ((toV2 (e'.2.2 - e'.2.1)).1 + (toV2 (e'.2.1 - X')).1, (toV2 (e'.2.2 - e'.2.1)).2 + (toV2 (e'.2.1 - X')).2) := by
          unfold toV2; ext <;> simp
        rw [this, hcw, hT]; ext <;> simp <;> ring
      rw [h] at h1
      have h2 : toV2 (X' - X') = (0, 0) := by unfold toV2; simp
      rw [h2] at h1
      have e1 := congrArg Prod.fst h1
      have e2 := congrArg Prod.snd h1
      simp only at e1 e2
      have hTc : 0 < T + c := by linarith
      have d1 : d.1 = 0 := (mul_eq_zero.mp e1.symm).resolve_left hTc.ne'
      have d2 : d.2 = 0 := (mul_eq_zero.mp e2.symm).resolve_left hTc.ne'
      have hnsq := nsq_pos hd0
      unfold nsq at hnsq
      rw [d1, d2] at hnsq
      norm_num at hnsq
    intro e he e' he' hh
    rcases List.mem_cons.mp he with rfl | he1
    · rcases List.mem_cons.mp he' with rfl | he1'
      · rfl
      · exact absurd hh.symm (key e' he1')
    · rcases List.mem_cons.mp he' with rfl | he1'
      · exact absurd hh (key e he1)
      · exact ih e he1 e' he1' hh

theorem legs_both_single {C : CongruentRegionDissection N} [HasFansC C.toRegionDissection] {P : ConvPoly M} {idx : Fin N → Equiv.Perm (Fin 3)} (S : Ctx C P idx)
    {j1 j2 : Fin N} {d1 d2 : V2} {X1 B X0 : Plane} (h1 : TriStep (C.tile j1) d1 X1 B) (h2 : TriStep (C.tile j2) d2 B X0)
    (hc1 : dist X1 B = slen C 2) (hc2 : dist B X0 = slen C 2) (hX1 : cnt C idx X1 1 = 0) (hX0 : cnt C idx X0 1 = 0) (hB : cnt C idx B 1 ≤ 1) (hne : X1 ≠ X0) : False := by
  obtain ⟨kk, f, g, hk, hf, hfk, hgk, hgf, hd⟩ := step_third C idx S.hidx h1
  obtain ⟨kk2, f2, g2, hk2, hf2, hfk2, hgk2, hgf2, hd2⟩ := step_third C idx S.hidx h2
  have hg : idx j1 g = 2 := slen_inj S (hd.symm.trans hc1)
  have hg2 : idx j2 g2 = 2 := slen_inj S (hd2.symm.trans hc2)
  have n1 : idx j1 kk ≠ 1 := by
    intro h
    have := cnt_pos_of_corner_h1 C idx hk h
    omega
  have n2 : idx j2 f2 ≠ 1 := by
    intro h
    have := cnt_pos_of_corner_h1 C idx hf2 h
    omega
  have b1 : idx j1 f = 1 := by
    have e1 : idx j1 kk ≠ idx j1 f := fun h => hfk ((idx j1).injective h).symm
    have e2 : idx j1 kk ≠ idx j1 g := fun h => hgk ((idx j1).injective h).symm
    have e3 : idx j1 f ≠ idx j1 g := fun h => hgf ((idx j1).injective h).symm
    revert n1 e1 e2 e3 hg; generalize idx j1 kk = a; generalize idx j1 f = b; generalize idx j1 g = c
    revert a b c; decide
  have b2 : idx j2 kk2 = 1 := by
    have e1 : idx j2 f2 ≠ idx j2 kk2 := fun h => hfk2 ((idx j2).injective h)
    have e2 : idx j2 g2 ≠ idx j2 kk2 := fun h => hgk2 ((idx j2).injective h)
    have e3 : idx j2 g2 ≠ idx j2 f2 := fun h => hgf2 ((idx j2).injective h)
    revert n2 e1 e2 e3 hg2; generalize idx j2 kk2 = a; generalize idx j2 f2 = b; generalize idx j2 g2 = c
    revert a b c; decide
  have hjj : j1 = j2 := corner_eq_of_cnt_le_one_h1 C idx hB hf b1 hk2 b2
  subst hjj
  have e1 : kk2 = f := (C.tile j1).indep.injective (hk2.trans hf.symm)
  have e2 : g2 = g := (idx j1).injective (hg2.trans hg.symm)
  have e3 : f2 = kk := fin3_last kk f g f2 hfk hgk hgf (by rw [← e1]; exact hfk2) (by rw [← e2]; exact Ne.symm hgf2)
  exact hne (by rw [← hk, ← hf2, e3])

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.corner_c_dichotomy
#print axioms Erdos634.Draft.LaczFormal.RG.walkT_head_unique
#print axioms Erdos634.Draft.LaczFormal.RG.legs_both_single
