-- Draft/LaczFormalREG8L1117N.lean -- BM-L1117 chunk N: non-vacuity of `beeson_l11_17`.
--   (1) `l11_17_hyps_witness`: the structural hypotheses (D a CongruentDissection of an isosceles target with base angles alpha irrational, tile (alpha, beta, 2 alpha)) hold on the certified 1125-tiling
--       (`wit_1125_hyps`), and `beeson_l11_17` is instantiated there (`l11_17_on_1125`: the polygon form and the exclusion statement are obtained).
--   (2) `walks_ccs_pos`: for ANY such context the left walk along any side of the polygon EXISTS and has AT LEAST ONE c step (`side_walk_exists_poly`, `side_has_c_step`): so the counts
--       (<= 2, 1, 1) of `beeson_l11_17` are the MINIMAL possible counts; the hypothesis is not contradictory for a trivial reason (e.g. a count that no walk can have); what the lemma proves is that this
--       minimal profile is not realised by any tiling (Beeson: "no tiling whose boundary tilings correspond to those representations").
-- NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.1974 v7, Lemma 11.17), Beeson-Rosu, Zhang, Laczkovich.
import Erdos634.Draft.LaczFormalREG8L1117M

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ} [NeZero M]

theorem walks_ccs_pos {C : CongruentRegionDissection N} [HasFansC C.toRegionDissection] {P : ConvPoly M} {idx : Fin N → Equiv.Perm (Fin 3)} (S : Ctx C P idx) (i : Fin M) :
    ∃ L, WalkT C.toRegionDissection (toV2 (P.e i)) (P.v i) (P.v (i + 1)) L ∧ 1 ≤ ccs C L := by
  obtain ⟨L, W⟩ := side_walk_exists_poly C.toRegionDissection P S.hreg i
  obtain ⟨e, he, hno⟩ := side_has_c_step C P S.hreg idx S.hidxA S.hβ S.hγ S.hα S.hPang i W
  have hd : dist e.2.1 e.2.2 = slen C 2 := cstep_dist C idx S.hidx (walkT_mem_step W e he) hno
  refine ⟨L, W, ?_⟩
  unfold ccs
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨he, by simpa using hd⟩)

theorem l11_17_hyps_witness : ∃ (N : ℕ) (D : CongruentDissection N) (α a b c : ℝ), (¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) ∧
    D.model.TwoAlphaData α a b c ∧ D.target.angleAt 0 = α ∧ D.target.angleAt 1 = α := wit_1125_hyps

theorem l11_17_on_1125 : ∃ (N : ℕ) (D : CongruentDissection N) (α a b c : ℝ), D.model.TwoAlphaData α a b c ∧
    ∃ (P : ConvPoly 3) (k : Fin 3), P.carrier = D.target.carrier ∧
      ∀ L0 L1 L2 : List (Fin N × Plane × Plane),
        WalkT D.toRegion.toRegionDissection (toV2 (P.e (k + 1))) (P.v (k + 1)) (P.v (k + 1 + 1)) L0 →
        WalkT D.toRegion.toRegionDissection (toV2 (P.e (k + 1 + 1))) (P.v (k + 1 + 1)) (P.v (k + 1 + 1 + 1)) L1 →
        WalkT D.toRegion.toRegionDissection (toV2 (P.e k)) (P.v k) (P.v (k + 1)) L2 →
        cstepCount c L0 ≤ 2 → cstepCount c L1 = 1 → cstepCount c L2 = 1 → False := by
  obtain ⟨N, D, α, a, b, c, hα, hd, hA, hB⟩ := wit_1125_hyps
  obtain ⟨P, k, hP, -, hex⟩ := beeson_l11_17 D hα hd hA hB
  exact ⟨N, D, α, a, b, c, hd, P, k, hP, hex⟩

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.walks_ccs_pos
#print axioms Erdos634.Draft.LaczFormal.RG.l11_17_on_1125
