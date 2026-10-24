-- Draft/LaczFormalREG8L1117K.lean -- BM-L1117 chunk K: the legs (printed paragraph 2: "Suppose T1 has its c edge on AB ...") and the polygon-level theorem.
--   `leg1_first_not_c`, `leg2_last_not_c`: the corner tile T1 at a base corner cannot have its c edge on a leg that carries exactly one c step.  Two sub-cases:
--      (A) T1's c edge is the WHOLE leg (PRINTED GAP g1: P = B): then the other leg, of the same length, is also a single c edge, `legs_both_single`;
--      (B) the leg has a second step: `first_flavor` / `last_flavor` give alpha at the junction P, while the gamma propagation along the rest of the leg
--          (`walk_gamma_tail` / `walk_gamma_head`; one c step only) gives gamma there.  (The print's invalid "a - b is composed of b edges" is replaced by `chord_both_single`.)
--   `l11_17_poly`: Beeson Lemma 11.17 for the polygon form of the isosceles triangle: legs with exactly one c step each, base with at most two: False.
-- NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.1974 v7, Lemma 11.17), Beeson-Rosu, Zhang, Laczkovich.
import Erdos634.Draft.LaczFormalREG8L1117J

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ} [NeZero M]

theorem fin3_add3 : ∀ k : Fin 3, k + 1 + 1 + 1 = k := by decide

theorem leg1_first_not_c {C : CongruentRegionDissection N} [HasFansC C.toRegionDissection] {P : ConvPoly 3} {idx : Fin N → Equiv.Perm (Fin 3)} (S : Ctx C P idx) (k : Fin 3)
    (hX0 : P.angle (k + 1) = C.model.angleAt 0) (hX1 : P.angle (k + 1 + 1) = C.model.angleAt 0)
    (hBang : P.angle (k + 1 + 1 + 1) = Real.pi - 2 * C.model.angleAt 0)
    {L0 L1 L2 : List (Fin N × Plane × Plane)}
    (W0 : WalkT C.toRegionDissection (toV2 (P.e (k + 1))) (P.v (k + 1)) (P.v (k + 1 + 1)) L0)
    (W1 : WalkT C.toRegionDissection (toV2 (P.e (k + 1 + 1))) (P.v (k + 1 + 1)) (P.v (k + 1 + 1 + 1)) L1)
    (W2 : WalkT C.toRegionDissection (toV2 (P.e k)) (P.v k) (P.v (k + 1)) L2)
    (hlegs : dist (P.v (k + 1 + 1)) (P.v (k + 1 + 1 + 1)) = dist (P.v k) (P.v (k + 1)))
    (h1 : ccs C L1 = 1)
    (hfirst : ∃ j B1 rest, L1 = (j, P.v (k + 1 + 1), B1) :: rest ∧ dist (P.v (k + 1 + 1)) B1 = slen C 2) : False := by
  obtain ⟨j, B1, rest, hL1, hc⟩ := hfirst
  subst hL1
  obtain ⟨-, hS1, W1'⟩ := walkT_cons_inv' W1
  rcases rest with _ | ⟨e4, rest'⟩
  · -- the c edge is the whole leg
    have hB1 : B1 = P.v (k + 1 + 1 + 1) := walkT_nil_inv' W1'
    subst hB1
    have hlen : dist (P.v k) (P.v (k + 1)) = slen C 2 := by rw [← hlegs]; exact hc
    have hmem : ∀ x ∈ L2.map (fun e => dist e.2.1 e.2.2), x = slen C 0 ∨ x = slen C 1 ∨ x = slen C 2 := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact side_len_mem C idx S.hidx (walkT_mem_step W2 e he)
    have hl1 := len_eq_one S hmem (walkT_dist_sum W2) (Or.inr (Or.inr hlen)) (walk_ne_nil C.toRegionDissection P k W2)
    obtain ⟨j2, hL2, hS2⟩ := walkT_single W2 hl1
    have hBeq : P.v (k + 1 + 1 + 1) = P.v k := by rw [fin3_add3]
    obtain ⟨-, hX0c1, -⟩ := corner_alpha_counts C P S.hreg idx S.hidxA S.hβ S.hγ S.hα k hX0
    obtain ⟨-, hX1c1, -⟩ := corner_alpha_counts C P S.hreg idx S.hidxA S.hβ S.hγ S.hα (k + 1) hX1
    obtain ⟨hBc1, -⟩ := corner_B_counts C P S.hreg idx S.hidxA S.hβ S.hγ S.hα (k + 1 + 1) hBang
    refine legs_both_single S (hBeq ▸ hS1) hS2 (by rw [← hBeq]; exact hc) hlen hX1c1 hX0c1 (by rw [← hBeq]; omega) ?_
    intro h
    exact P.e_ne_zero P.three_le (k + 1) (by unfold ConvPoly.e; rw [h]; simp)
  · -- a second step: alpha at the junction versus gamma
    obtain ⟨j4, Pt, X'⟩ := e4
    obtain ⟨hPt, hS4, -⟩ := walkT_cons_inv' W1'
    have hPt' : B1 = Pt := hPt.symm
    subst hPt'
    obtain ⟨kk, hkk, hl0⟩ := first_flavor S (k + 1) hX1 W1 W0 rfl hc
    have hcc : ccs C ((j4, B1, X') :: rest') = 0 := by
      have h1' := ccs_cons C (j, P.v (k + 1 + 1), B1) ((j4, B1, X') :: rest')
      have h2' : (if dist (j, P.v (k + 1 + 1), B1).2.1 (j, P.v (k + 1 + 1), B1).2.2 = slen C 2 then 1 else 0) = 1 := if_pos hc
      omega
    have hne := (ccs_zero_iff C _).mp hcc
    have hline : crs (toV2 (P.e (k + 1 + 1))) (toV2 (B1 - P.v (k + 1 + 1))) = 0 := by
      obtain ⟨-, -, -, -, -, -, -, -, hpar, -⟩ := id hS1
      exact crs_of_par hpar
    have hcz := cnt2_corner_zero C P S.hreg idx S.hidxA S.hβ S.hγ S.hα S.hPang (k + 1 + 1 + 1)
    obtain ⟨k', hk', hk2⟩ := walk_gamma_tail C idx (d := toV2 (P.e (k + 1 + 1))) (X0 := P.v (k + 1 + 1)) (S.hcap (k + 1 + 1)) W1' hline
      (fun e he => step_gamma_of_ne_c S (walkT_mem_step W1' e he) (hne e he))
      (by
        intro e he heY k'' hk'' h2
        have := cnt_pos_of_corner_h1 C idx hk'' h2
        omega)
      (j4, B1, X') (List.mem_cons_self ..)
    have : k' = kk := (C.tile j4).indep.injective (hk'.trans hkk.symm)
    subst this
    rw [hl0] at hk2
    exact absurd hk2 (by decide)

theorem leg2_last_not_c {C : CongruentRegionDissection N} [HasFansC C.toRegionDissection] {P : ConvPoly 3} {idx : Fin N → Equiv.Perm (Fin 3)} (S : Ctx C P idx) (k : Fin 3)
    (hX0 : P.angle (k + 1) = C.model.angleAt 0) (hX1 : P.angle (k + 1 + 1) = C.model.angleAt 0)
    (hBang : P.angle (k + 1 + 1 + 1) = Real.pi - 2 * C.model.angleAt 0)
    {L0 L1 L2 : List (Fin N × Plane × Plane)}
    (W0 : WalkT C.toRegionDissection (toV2 (P.e (k + 1))) (P.v (k + 1)) (P.v (k + 1 + 1)) L0)
    (W1 : WalkT C.toRegionDissection (toV2 (P.e (k + 1 + 1))) (P.v (k + 1 + 1)) (P.v (k + 1 + 1 + 1)) L1)
    (W2 : WalkT C.toRegionDissection (toV2 (P.e k)) (P.v k) (P.v (k + 1)) L2)
    (hlegs : dist (P.v (k + 1 + 1)) (P.v (k + 1 + 1 + 1)) = dist (P.v k) (P.v (k + 1)))
    (h2 : ccs C L2 = 1)
    (hlast : ∃ L' j Pt, L2 = L' ++ [(j, Pt, P.v (k + 1))] ∧ dist Pt (P.v (k + 1)) = slen C 2) : False := by
  obtain ⟨L', j, Pt, hL2, hc⟩ := hlast
  subst hL2
  obtain ⟨W2a, hS2, -⟩ := walkT_last_inv W2
  rcases List.eq_nil_or_concat' L' with h | ⟨Lpre, x, hx⟩
  · -- the c edge is the whole leg
    subst h
    have hPt : P.v k = Pt := walkT_nil_inv' W2a
    subst hPt
    have hlen : dist (P.v k) (P.v (k + 1)) = slen C 2 := hc
    have hlen1 : dist (P.v (k + 1 + 1)) (P.v (k + 1 + 1 + 1)) = slen C 2 := by rw [hlegs]; exact hlen
    have hmem : ∀ x ∈ L1.map (fun e => dist e.2.1 e.2.2), x = slen C 0 ∨ x = slen C 1 ∨ x = slen C 2 := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact side_len_mem C idx S.hidx (walkT_mem_step W1 e he)
    have hl1 := len_eq_one S hmem (walkT_dist_sum W1) (Or.inr (Or.inr hlen1)) (walk_ne_nil C.toRegionDissection P (k + 1 + 1) W1)
    obtain ⟨j1, hL1, hS1⟩ := walkT_single W1 hl1
    have hBeq : P.v (k + 1 + 1 + 1) = P.v k := by rw [fin3_add3]
    obtain ⟨-, hX0c1, -⟩ := corner_alpha_counts C P S.hreg idx S.hidxA S.hβ S.hγ S.hα k hX0
    obtain ⟨-, hX1c1, -⟩ := corner_alpha_counts C P S.hreg idx S.hidxA S.hβ S.hγ S.hα (k + 1) hX1
    obtain ⟨hBc1, -⟩ := corner_B_counts C P S.hreg idx S.hidxA S.hβ S.hγ S.hα (k + 1 + 1) hBang
    refine legs_both_single S (hBeq ▸ hS1) hS2 (by rw [← hBeq]; exact hlen1) hlen hX1c1 hX0c1 (by rw [← hBeq]; omega) ?_
    intro h
    exact P.e_ne_zero P.three_le (k + 1) (by unfold ConvPoly.e; rw [h]; simp)
  · subst hx
    obtain ⟨j3, X3, Pt3⟩ := x
    obtain ⟨W2b, hS3, hPt3⟩ := walkT_last_inv W2a
    have hPt3' : Pt = Pt3 := hPt3.symm
    subst hPt3'
    obtain ⟨kk, hkk, hl0⟩ := last_flavor S k hX0 W0 W2 (Li' := Lpre) (j1 := j) (j3 := j3) (X' := X3) (Pt := Pt) (by simp) hc
    have hcc : ccs C (Lpre ++ [(j3, X3, Pt)]) = 0 := by
      rw [ccs_append, ccs_single C (j, Pt, P.v (k + 1)) hc] at h2
      omega
    have hne := (ccs_zero_iff C _).mp hcc
    have hcz := cnt2_corner_zero C P S.hreg idx S.hidxA S.hβ S.hγ S.hα S.hPang k
    obtain ⟨k', hk', hk2⟩ := walk_gamma_head C idx (d := toV2 (P.e k)) (X0 := P.v k) (S.hcap k) W2a (by unfold crs toV2; simp)
      (fun e he => step_gamma_of_ne_c S (walkT_mem_step W2a e he) (hne e he))
      (by
        intro e he heY k'' hk'' h2
        have := cnt_pos_of_corner_h1 C idx hk'' h2
        omega)
      (j3, X3, Pt) (by simp)
    have : k' = kk := (C.tile j3).indep.injective (hk'.trans hkk.symm)
    subst this
    rw [hl0] at hk2
    exact absurd hk2 (by decide)

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.leg1_first_not_c
#print axioms Erdos634.Draft.LaczFormal.RG.leg2_last_not_c
