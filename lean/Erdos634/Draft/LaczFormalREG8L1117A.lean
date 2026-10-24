-- Draft/LaczFormalREG8L1117A.lean -- BM-L1117 (Beeson 1206.1974v7 Lemma 11.17), chunk A: the context bundle and the step/label dictionary.
--   `Ctx`: all hypotheses shared by the lemma's pieces (labels of the model angles, H1, side lengths pairwise distinct, the chord arithmetic "an edge is not a sum of >= 2 edges").
--   `Ctx.hcap`: at most one gamma corner at every tile vertex on the line of a side of the polygon.
--   `step_gamma_of_ne_c`, `step_label_of_len`: a step of length not c has a gamma corner at an end; a step of length a (b, c) has its third vertex of label 0 (1, 2).
-- NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.1974 v7, Lemma 11.17), Beeson-Rosu, Zhang, Laczkovich.
import Erdos634.Draft.LaczFormalREG5L1117A
import Erdos634.Draft.BeesonIso5f

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ} [NeZero M]

structure Ctx (C : CongruentRegionDissection N) (P : ConvPoly M) (idx : Fin N → Equiv.Perm (Fin 3)) : Prop where
  hreg : C.region = P.carrier
  hidx : ∀ i k k', dist ((C.tile i).pts k) ((C.tile i).pts k') = dist (C.model.pts (idx i k)) (C.model.pts (idx i k'))
  hidxA : ∀ i v, C.model.angleAt (idx i v) = (C.tile i).angleAt v
  hβ : C.model.angleAt 1 = Real.pi - 3 * C.model.angleAt 0
  hγ : C.model.angleAt 2 = 2 * C.model.angleAt 0
  hα : ¬ ∃ r : ℚ, C.model.angleAt 0 = (r : ℝ) * Real.pi
  hPang : ∀ k : Fin M, P.angle (k + 1) = C.model.angleAt 0 ∨ P.angle (k + 1) = Real.pi - 2 * C.model.angleAt 0
  hab : slen C 0 ≠ slen C 1
  hac : slen C 0 ≠ slen C 2
  hbc : slen C 1 ≠ slen C 2
  hchord : ∀ {l : ℝ} {na nb nc : ℕ}, (l = slen C 0 ∨ l = slen C 1 ∨ l = slen C 2) → 2 ≤ na + nb + nc →
    l = na * slen C 0 + nb * slen C 1 + nc * slen C 2 → False

theorem slen_inj {C : CongruentRegionDissection N} {P : ConvPoly M} {idx : Fin N → Equiv.Perm (Fin 3)} (S : Ctx C P idx) {x y : Fin 3}
    (h : slen C x = slen C y) : x = y := by
  fin_cases x <;> fin_cases y <;> first | rfl | exact absurd h S.hab | exact absurd h.symm S.hab | exact absurd h S.hac | exact absurd h.symm S.hac | exact absurd h S.hbc | exact absurd h.symm S.hbc

/-- At most one gamma corner at any tile vertex on the line of the side `i` of the polygon. -/
theorem Ctx.hcap {C : CongruentRegionDissection N} [HasFansC C.toRegionDissection] {P : ConvPoly M} {idx : Fin N → Equiv.Perm (Fin 3)} (S : Ctx C P idx) (i : Fin M) :
    ∀ U, (∃ j k, (C.tile j).pts k = U) → crs (toV2 (P.e i)) (toV2 (U - P.v i)) = 0 → cnt C idx U 2 ≤ 1 := by
  intro U hU hline
  obtain ⟨j, k, hjk⟩ := hU
  have hUP : U ∈ P.carrier := by
    rw [← S.hreg, ← C.covers]
    exact Set.mem_iUnion.mpr ⟨j, hjk ▸ subset_convexHull ℝ _ ⟨k, rfl⟩⟩
  have h0 : P.c i U = 0 := by
    have : P.c i U = crs (toV2 (P.e i)) (toV2 (U - P.v i)) := rfl
    rw [this]; exact hline
  refine cnt2_le_one_bdy C P S.hreg idx S.hidxA S.hβ S.hγ S.hα S.hPang ⟨j, k, hjk⟩ ?_
  rw [S.hreg]
  exact not_interior_of_c_zero P h0

/-- A step whose length is not `c` has a gamma corner at one of its ends. -/
theorem step_gamma_of_ne_c {C : CongruentRegionDissection N} {P : ConvPoly M} {idx : Fin N → Equiv.Perm (Fin 3)} (S : Ctx C P idx)
    {j : Fin N} {d : V2} {U U' : Plane} (hS : TriStep (C.tile j) d U U') (hne : dist U U' ≠ slen C 2) :
    ∃ k, ((C.tile j).pts k = U ∨ (C.tile j).pts k = U') ∧ idx j k = 2 := by
  by_contra hno
  push Not at hno
  exact hne (cstep_dist C idx S.hidx hS hno)

/-- The label of the third vertex of a step is determined by its length. -/
theorem step_label_of_len {C : CongruentRegionDissection N} {P : ConvPoly M} {idx : Fin N → Equiv.Perm (Fin 3)} (S : Ctx C P idx)
    {j : Fin N} {d : V2} {U U' : Plane} (hS : TriStep (C.tile j) d U U') {l : Fin 3} (hl : dist U U' = slen C l) :
    ∃ kk f g : Fin 3, (C.tile j).pts kk = U ∧ (C.tile j).pts f = U' ∧ f ≠ kk ∧ g ≠ kk ∧ g ≠ f ∧ idx j g = l := by
  obtain ⟨kk, f, g, hk, hf, hfk, hgk, hgf, hd⟩ := step_third C idx S.hidx hS
  exact ⟨kk, f, g, hk, hf, hfk, hgk, hgf, slen_inj S (hd.symm.trans hl)⟩

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.Ctx.hcap
#print axioms Erdos634.Draft.LaczFormal.RG.step_label_of_len
