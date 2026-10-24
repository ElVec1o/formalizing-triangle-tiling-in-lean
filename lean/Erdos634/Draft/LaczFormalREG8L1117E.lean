-- Draft/LaczFormalREG8L1117E.lean -- BM-L1117 chunk E: helpers for the two flavours (c edge of the corner tile on the outgoing / incoming side).
--   `cnt1_le_one_bdy`: at most one beta corner at a non-interior vertex.  `opp_ray`: points on a line, step directions.  `walk_ne_nil`.
--   `chord_other_tile`: a tile T1 with two vertices E, F on adjacent open sides has, across the chord EF, ANOTHER tile T2 holding the chord (single step of the far side).
-- NOTE, UNAUDITED.  Credit: Beeson (arXiv 1206.1974 v7, Lemma 11.17), Beeson-Rosu, Zhang, Laczkovich.
import Erdos634.Draft.LaczFormalREG8L1117D
import Erdos634.Draft.LaczFormalREG8L1117B
import Erdos634.Draft.BeesonIso2b
import Erdos634.Draft.LaczFormalBZL7h10

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement

namespace Erdos634.Draft.LaczFormal.RG

variable {N M : ℕ} [NeZero M]

/-- `cnt1` on the line of a side. -/
theorem Ctx.hcap1 {C : CongruentRegionDissection N} [HasFansC C.toRegionDissection] {P : ConvPoly M} {idx : Fin N → Equiv.Perm (Fin 3)} (S : Ctx C P idx) (i : Fin M) :
    ∀ U, (∃ j k, (C.tile j).pts k = U) → crs (toV2 (P.e i)) (toV2 (U - P.v i)) = 0 → cnt C idx U 1 ≤ 1 := by
  intro U hU hline
  obtain ⟨j, k, hjk⟩ := hU
  have h0 : P.c i U = 0 := by
    have : P.c i U = crs (toV2 (P.e i)) (toV2 (U - P.v i)) := rfl
    rw [this]; exact hline
  refine cnt1_le_one_bdy C P S.hreg idx S.hidxA S.hβ S.hγ S.hα S.hPang ⟨j, k, hjk⟩ ?_
  rw [S.hreg]
  exact not_interior_of_c_zero P h0

theorem opp_ray {A Pt X' : Plane} {d : V2} (h1 : Par (toV2 (Pt - A)) d) (h2 : Par (toV2 (X' - Pt)) d) :
    ∃ s : ℝ, 0 < s ∧ X' - Pt = (-s) • (A - Pt) := by
  obtain ⟨c1, hc1, e1⟩ := h1.smul
  obtain ⟨c2, hc2, e2⟩ := h2.smul
  refine ⟨c2 / c1, div_pos hc2 hc1, toV2_inj' ?_⟩
  have e3 : toV2 (A - Pt) = (-(c1 * d.1), -(c1 * d.2)) := by
    have : toV2 (A - Pt) = (-(toV2 (Pt - A)).1, -(toV2 (Pt - A)).2) := by unfold toV2; ext <;> simp
    rw [this, e1]
  have e4 : toV2 ((-(c2 / c1)) • (A - Pt)) = ((-(c2 / c1)) * (toV2 (A - Pt)).1, (-(c2 / c1)) * (toV2 (A - Pt)).2) := by
    unfold toV2; ext <;> simp
  rw [e4, e3, e2]
  have hc1' : c1 ≠ 0 := hc1.ne'
  ext <;> simp <;> field_simp

theorem crs_param_zero (P : ConvPoly M) (i : Fin M) {X : Plane} {t : ℝ} (hX : X = (1 - t) • P.v i + t • P.v (i + 1)) :
    crs (toV2 (P.e i)) (toV2 (X - P.v i)) = 0 := by
  have : X - P.v i = t • P.e i := by rw [hX]; unfold ConvPoly.e; module
  rw [this]; unfold crs toV2; simp; ring

theorem crs_of_par {A B : Plane} {d : V2} (h : Par (toV2 (B - A)) d) : crs d (toV2 (B - A)) = 0 := by
  have := h.1
  unfold crs at this ⊢
  linarith

/-- Across the chord `E F` (E on the open side `i`, F on the open side `i+1`) a tile `T1` holding E, F has a DIFFERENT tile `T2` holding the same two vertices. -/
theorem chord_other_tile {C : CongruentRegionDissection N} [HasFansC C.toRegionDissection] {P : ConvPoly M} {idx : Fin N → Equiv.Perm (Fin 3)} (S : Ctx C P idx)
    (i : Fin M) {t t' : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (ht0' : 0 < t') {E F : Plane} (hE : E = (1 - t) • P.v i + t • P.v (i + 1))
    (hF : F = (1 - t') • P.v (i + 1) + t' • P.v (i + 1 + 1)) {j1 : Fin N} {kE kF : Fin 3} (hkE : (C.tile j1).pts kE = E) (hkF : (C.tile j1).pts kF = F) (hEF : E ≠ F) :
    ∃ j2, j2 ≠ j1 ∧ ∃ m m' : Fin 3, m' ≠ m ∧ (C.tile j2).pts m = E ∧ (C.tile j2).pts m' = F := by
  obtain ⟨jL, jR, hL, hR⟩ := chord_both_single S i ht0 ht1 ht0' hE hF hkE hkF hEF
  rcases tile_step C.toRegionDissection hEF hkE hkF with hS | hS
  · refine ⟨jR, fun h => same_tile_both_sides (C.tile j1) hS (h ▸ hR), ?_⟩
    obtain ⟨kk, f, g, hk, hf, hfk, -⟩ := hR
    exact ⟨f, kk, hfk.symm, hf, hk⟩
  · refine ⟨jL, fun h => same_tile_both_sides (C.tile j1) (h ▸ hL) hS, ?_⟩
    obtain ⟨kk, f, g, hk, hf, hfk, -⟩ := hL
    exact ⟨kk, f, hfk, hk, hf⟩

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.chord_other_tile
#print axioms Erdos634.Draft.LaczFormal.RG.opp_ray
