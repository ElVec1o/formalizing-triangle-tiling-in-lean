import Mathlib
import Erdos634.Draft.BRPFW4S7Wit
import Erdos634.Draft.BRPFW4Sector3

/-!
# BRPF W4, S7 (module Ctl): negative control for Lemma 33, the empty window of Lemma 32, and a real `BEastG` witness

NOTE, UNAUDITED.  Credit: Beeson-Rosu (arXiv 2607.23453 v3, Section 11, Lemmas 32, 33), Beeson, Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

* NEGATIVE CONTROL (Lemma 33, stop removed): in the same real dissection `D99s` (`BRPFW4S7Wit`) take `U = (25, 0)` (tile 17).  Every hypothesis of `PrintedL33` holds (`L33_hyps_except_stop_25`) except possibly `StoppedAt`,
  and the CONCLUSION fails (`L33_conclusion_fails_at_25`: tile 18 has a vertex at `U`, a side of length `c = 4` on the ray `U + R j0`, third vertex on the other side).  Hence, by the theorem `printedL33`, the run is not stopped
  (`not_stopped_at_25`): the stop hypothesis cannot be dropped.  Other hypotheses (side of `T`, `n < k`, `Tile1`, tile data) are not given a failing configuration: they are either determined by the real data (tile sides, alpha, hnoG)
  or would need a second dissection violating exactly one of them; NOT done (named).
* LEMMA 32: `1 <= r < s <= n < k` forces `k >= 3` (`L32_needs_k3`); at `k = 2`, the only `k` of any real `(km, k^2-m^2, k^2)` tiling in the corpus (28, 44, 63, 77, 84, 99; tile `(2,3,4)`), the hypotheses of `PrintedL32`
  are contradictory (`L32_window_empty_k2`).  So `PrintedL32` has NO real witness in the corpus: this is a NAMED BLOCKER (a real tiling by a tile with `k >= 3`, e.g. `(3,8,9)` or `(6,5,9)`, is not in the corpus; a
  local model is not a `CongruentDissection` of a target).
* `BEastG`: `beastG_witness`: tile 3 of the scaled 99-tiling realises the `BEastG` alternative of `sector_dichotomyG` (alpha at `lpG 1 2 1 0 1 0 = (4,0)`, `b` edge east on the row to `(7,0)`).  The five-tile interior-vertex
  configuration of `sector_dichotomyG` with the BEastG conclusion is not exhibited (named open item).
-/

open scoped Classical
namespace Erdos634.Draft.BRPFW4S7
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Tiling99Bridge Erdos634.Z15Real Erdos634.Realizable
  Erdos634.Draft.FluxCWitness99 Erdos634.Draft.FluxGridWitness Erdos634.Draft.BRPFW4 Erdos634.Draft.SideRun Erdos634.Draft.SideRunG
set_option maxHeartbeats 800000

/-! ## Negative control 1: the stop hypothesis is essential (tiles 17, 18 of the 99-tiling, `U = (25, 0)`) -/

def i17 : Fin Tiling99.tiles.length := ⟨17, by decide⟩
def i18 : Fin Tiling99.tiles.length := ⟨18, by decide⟩

theorem t17_0 : (D99s.tile i17).pts 0 = mkPt 25 0 := by
  rw [tile_pt i17 0 400 0 0 0 (by decide)]; apply s7_ext <;> simp [mkPt] <;> norm_num
theorem t17_1 : (D99s.tile i17).pts 1 = mkPt (25 + 4) 0 := by
  rw [tile_pt i17 1 464 0 0 0 (by decide)]; apply s7_ext <;> simp [mkPt] <;> norm_num
theorem t17_2 : (D99s.tile i17).pts 2 = mkPt (25 + 21 / 8) (3 * s15 / 8) := by
  rw [tile_pt i17 2 442 0 0 6 (by decide)]; apply s7_ext <;> simp [mkPt] <;> ring

theorem t18_0 : (D99s.tile i18).pts 0 = mkPt 25 0 := by
  rw [tile_pt i18 0 400 0 0 0 (by decide)]; apply s7_ext <;> simp [mkPt] <;> norm_num
theorem t18_1 : (D99s.tile i18).pts 1 = mkPt 25 0 + (4 : ℝ) • jU := by
  rw [tile_pt i18 1 456 0 0 8 (by decide)]; apply s7_ext <;> simp [mkPt, jU] <;> ring
theorem t18_2 : (D99s.tile i18).pts 2 = mkPt (51 / 2) (s15 / 2) := by
  rw [tile_pt i18 2 408 0 0 8 (by decide)]; apply s7_ext <;> simp [mkPt] <;> ring

/-- the conclusion of Lemma 33 FAILS at `U = (25, 0)`: tile 18 has a vertex at `U`, its side `UX` (length `c = 4`) on the ray `U + R_{>0} j0`, and its third vertex on the other side of `UW` from `T_1` -/
theorem L33_conclusion_fails_at_25 : ∃ (t0 : Fin Tiling99.tiles.length) (X Y : Plane) (d : ℝ), 0 < d ∧
    HasV D99s t0 (mkPt 25 0) X Y ∧ X = mkPt 25 0 + d • jU ∧ 0 < cross jU (Y - mkPt 25 0) ∧
    (dist X (mkPt 25 0) = ((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ∨ dist X (mkPt 25 0) = ((2 : ℕ) : ℝ) ^ 2) := by
  refine ⟨i18, (D99s.tile i18).pts 1, (D99s.tile i18).pts 2, 4, by norm_num, ⟨0, 1, 2, by decide, by decide, by decide, t18_0, rfl, rfl⟩, t18_1, ?_, Or.inr ?_⟩
  · rw [t18_2]; have := s15_pos; unfold cross jU; simp [mkPt]; nlinarith
  · rw [t18_1, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_jU]; norm_num

/-- all hypotheses of `PrintedL33` hold at `U = (25, 0)` except possibly `StoppedAt` -/
theorem L33_hyps_except_stop_25 :
    Erdos634.Draft.FDBBaseBetaE1.HasSides D99s.model (((1:ℕ):ℝ) * ((2:ℕ):ℝ)) (((2:ℕ):ℝ) ^ 2 - ((1:ℕ):ℝ) ^ 2) (((2:ℕ):ℝ) ^ 2) ∧
    (¬ ∃ q : ℚ, alphaT 1 2 = (q : ℝ) * Real.pi) ∧ ‖eU‖ = 1 ∧ ‖jU‖ = 1 ∧
    (∀ y ∈ D99s.target.carrier, 0 ≤ cross eU (y - mkPt 25 0)) ∧ CRun D99s (((2 : ℕ) : ℝ) ^ 2) (mkPt 25 0) eU 1 ∧
    Tile1 D99s (alphaT 1 2) (((2 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) (mkPt 25 0) eU jU :=
  ⟨hasSides_model, hirr, norm_eU, norm_jU, hside 25, gen_crun t17_0 t17_1 t17_2, gen_tile1 t17_0 t17_1 t17_2⟩

/-- **Negative control (stop removed).** At `U = (25, 0)` the run of one `c` edge is NOT stopped: if it were, `printedL33` (proved) would contradict `L33_conclusion_fails_at_25`.
So the hypothesis `StoppedAt` of Lemma 33 cannot be dropped: all other hypotheses hold here and the conclusion fails. -/
theorem not_stopped_at_25 :
    ¬ StoppedAt D99s (gammaT 1 2) (mkPt 25 0 + (((1 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) ^ 2)) • eU) eU := by
  intro hst
  obtain ⟨t0, X, Y, d, hd, hV, hX, hY, hdist⟩ := L33_conclusion_fails_at_25
  exact printedL33 _ D99s 2 1 (mkPt 25 0) eU jU 1 (by norm_num) (by norm_num) (by norm_num) hasSides_model hirr hnoG
    norm_eU norm_jU (hside 25) (le_refl 1) (gen_crun t17_0 t17_1 t17_2) (by norm_num) hst
    (gen_tile1 t17_0 t17_1 t17_2) t0 X Y d hd hV hX hY hdist

/-! ## Printed Lemma 32: the hypothesis window is empty at `k = 2`, the only `k` with a real tiling in the corpus -/

/-- `1 <= r < s <= n < k` forces `k >= 3`; at `k = 2` the hypotheses of `PrintedL32` are contradictory for EVERY dissection, so no real witness of Lemma 32 exists for `k = 2`
(the corpus's real `(km, k^2-m^2, k^2)` tilings 28, 44, 63, 77, 84, 99 all have `k = 2`, tile `(2,3,4)`). -/
theorem L32_window_empty_k2 (r s n k : ℕ) (hk : k = 2) (h1 : 1 ≤ r) (h2 : r < s) (h3 : s ≤ n) (h4 : n < k) : False := by omega

theorem L32_needs_k3 (r s n k : ℕ) (h1 : 1 ≤ r) (h2 : r < s) (h3 : s ≤ n) (h4 : n < k) : 3 ≤ k := by omega

/-! ## `BEastG` (the mirror-tile alternative of `sector_dichotomyG`) is realised: tile 3 of the 99-tiling -/

def i3 : Fin Tiling99.tiles.length := ⟨3, by decide⟩

theorem t3_0 : (D99s.tile i3).pts 0 = mkPt 4 0 := by
  rw [tile_pt i3 0 64 0 0 0 (by decide)]; apply s7_ext <;> simp [mkPt] <;> norm_num
theorem t3_1 : (D99s.tile i3).pts 1 = mkPt 7 0 := by
  rw [tile_pt i3 1 112 0 0 0 (by decide)]; apply s7_ext <;> simp [mkPt] <;> norm_num
theorem t3_2 : (D99s.tile i3).pts 2 = mkPt (15 / 2) (s15 / 2) := by
  rw [tile_pt i3 2 120 0 0 8 (by decide)]; apply s7_ext <;> simp [mkPt] <;> ring

theorem angle_t3 : (D99s.tile i3).localAngle (mkPt 4 0) = alphaT 1 2 := by
  rw [← t3_0, Tri.localAngle_vertex]
  show cornerAngle ((D99s.tile i3).pts (0 + 1)) ((D99s.tile i3).pts 0) ((D99s.tile i3).pts (0 + 2)) = _
  have e1 : (0 : Fin 3) + 1 = 1 := rfl
  have e2 : (0 : Fin 3) + 2 = 2 := rfl
  rw [e1, e2]
  have h := EuclideanGeometry.law_cos ((D99s.tile i3).pts 1) ((D99s.tile i3).pts 0) ((D99s.tile i3).pts 2)
  have d12 : dist ((D99s.tile i3).pts 1) ((D99s.tile i3).pts 2) = 2 := by
    rw [t3_1, t3_2, dist_mk, show ((7 : ℝ) - 15 / 2) ^ 2 + (0 - s15 / 2) ^ 2 = 2 ^ 2 by
      have := s15_sq; nlinarith]
    exact Real.sqrt_sq (by norm_num)
  have d10 : dist ((D99s.tile i3).pts 1) ((D99s.tile i3).pts 0) = 3 := by
    rw [t3_1, t3_0, dist_mk, show ((7 : ℝ) - 4) ^ 2 + (0 - 0) ^ 2 = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have d20 : dist ((D99s.tile i3).pts 2) ((D99s.tile i3).pts 0) = 4 := by
    rw [t3_2, t3_0, dist_mk, show ((15 : ℝ) / 2 - 4) ^ 2 + (s15 / 2 - 0) ^ 2 = 4 ^ 2 by
      have := s15_sq; nlinarith]
    exact Real.sqrt_sq (by norm_num)
  rw [d12, d10, d20] at h
  have hc : Real.cos (cornerAngle ((D99s.tile i3).pts 1) ((D99s.tile i3).pts 0) ((D99s.tile i3).pts 2)) = 7 / 8 := by
    unfold cornerAngle; nlinarith
  exact Real.injOn_cos (cornerAngle_mem _ _ _) alphaT_mem (hc.trans cos_alphaT.symm)

theorem lp_P : lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 1 0 = mkPt 4 0 := by
  unfold lpG; apply s7_ext <;> simp [mkPt] <;> norm_num

theorem lp_Q : lpG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 (1 + nuG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ)) 0 = mkPt 7 0 := by
  unfold lpG nuG; apply s7_ext <;> simp [mkPt] <;> norm_num

/-- **`BEastG` holds in a real dissection**: tile 3 of the (scaled) 99-tiling has `alpha` at the lattice point `lpG 1 2 1 0 1 0 = (4, 0)` and its `b` edge on the row `l_0` running east to `lpG .. (1 + nu) 0 = (7, 0)`,
all tile vertices north of the row. This is the mirror-tile alternative of `sector_dichotomyG` (`BRPFW4Sector3`) realised by an actual tile; the full five-tile hypothesis of `sector_dichotomyG` at an interior vertex with the BEastG
alternative is NOT exhibited here (named open item). -/
theorem beastG_witness : BEastG D99s ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) 1 0 (alphaT 1 2) 1 0 := by
  refine ⟨i3, 0, 1, by decide, ?_, ?_, ?_, ?_⟩
  · rw [lp_P, t3_0]
  · rw [lp_Q, t3_1]
  · intro i
    have h0 : GHG ((2 : ℕ) : ℝ) = lin 0 (-(((2 : ℕ) : ℝ) ^ 2)) := rfl
    have hs := s15_pos
    rw [show -(((2 : ℕ) : ℝ) ^ 2 * hhG ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) * 0) = 0 by ring]
    fin_cases i
    · show GHG ((2 : ℕ) : ℝ) ((D99s.tile i3).pts 0) ≤ 0
      rw [t3_0, h0, lin_apply]; simp [mkPt]
    · show GHG ((2 : ℕ) : ℝ) ((D99s.tile i3).pts 1) ≤ 0
      rw [t3_1, h0, lin_apply]; simp [mkPt]
    · show GHG ((2 : ℕ) : ℝ) ((D99s.tile i3).pts 2) ≤ 0
      rw [t3_2, h0, lin_apply]; simp [mkPt]; positivity
  · rw [lp_P]; exact angle_t3

end Erdos634.Draft.BRPFW4S7

#print axioms Erdos634.Draft.BRPFW4S7.not_stopped_at_25
#print axioms Erdos634.Draft.BRPFW4S7.L33_conclusion_fails_at_25
#print axioms Erdos634.Draft.BRPFW4S7.beastG_witness
