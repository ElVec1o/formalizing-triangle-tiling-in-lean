import Mathlib
import Erdos634.Draft.L1990LocE
import Erdos634.Draft.L1990LocG
import Erdos634.Draft.L1990LocH
import Erdos634.Draft.L1990NC3K

/-!
# Laczkovich, Combinatorica 10 (1990), Lemma 3 for non-convex P -- leaf LocI: the printed non-convex Lemma 3

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3 and Theorem 1), Beeson-Zhang.

`lemma3_nc_print`: Lemma 3 for a region dissection `R` of a polygon with edge data `EdgeData R.region P Q`
(the edge fields of `PolyHyp`; `PolyHyp.toEdgeData`), with the printed local hypotheses at every vertex on the line `x = x1` (`VertOK`):
(CV) the region is convex near the vertex (the angle at the vertex is convex) and (VS) every open vertical segment containing the vertex meets the interior.
Conclusion `Balance F (absc R) x1`, exactly (1), (2) of the print.  Wrappers for `PolyHyp` and for `SimpleLoop` with proper corners.
Formalization choice (to be flagged in PAPER_MAP): "P has a convex angle at V" is formalized as "`R.region ∩ ball V ε` is convex for some `ε > 0`".
Non-example: `hex_not_vertOK` -- the L-hexagon at its reflex vertex `(1,1)` violates (CV) (so the hypotheses exclude exactly the case where `GeomNC` fails).
-/

namespace Erdos634.Laczkovich.L1990Loc

open Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection Erdos634.Laczkovich.L1990F6b
open Erdos634.Laczkovich.L1990F3
open Erdos634.Laczkovich.L1990A (Balance)
open Erdos634.Laczkovich.L1990F5 (SlopeIn)

theorem PolyHyp.toEdgeData {N : ℕ} {R : RegionDissection N} {ι : Type} [Fintype ι] {P Q : ι → Plane}
    (h : Erdos634.Laczkovich.L1990NC2.PolyHyp R P Q) : EdgeData R.region P Q :=
  ⟨h.nd, h.seg_front, h.front, h.meet⟩

/-- **Lemma 3 (Laczkovich 1990), printed non-convex form.** -/
theorem lemma3_nc_print {N : ℕ} (R : RegionDissection N) {ι : Type} [Finite ι] {P Q : ι → Plane}
    (ed : EdgeData R.region P Q) (F : Subfield ℝ) (hF : ∀ i, SlopeIn F (R.tile i)) {x1 : ℝ}
    (hV : ∀ i, VertOK R.region x1 (P i) ∧ VertOK R.region x1 (Q i))
    (hx1 : x1 ∈ absc R) (hlo : ∃ y ∈ absc R, y < x1) (hhi : ∃ z ∈ absc R, x1 < z) :
    Balance F (absc R) x1 := by
  have hZc := isCompact_region R
  have hgeom : GeomLoc R x1 :=
    geomLoc_abstract hZc x1 (frontier_line_finite hZc.isClosed ed (fun i => (hV i).1))
      (fun y hy => local_convex_frontier hZc.isClosed ed hV hy)
      (fun y hy η hη => persist_frontier hZc.isClosed ed hV hy hη)
  exact lemma3_geometry_loc R F hF hgeom hx1 hlo hhi

/-- the same, from `PolyHyp`. -/
theorem lemma3_nc_print_polyHyp {N : ℕ} (R : RegionDissection N) {ι : Type} [Fintype ι] {P Q : ι → Plane}
    (h : Erdos634.Laczkovich.L1990NC2.PolyHyp R P Q) (F : Subfield ℝ) (hF : ∀ i, SlopeIn F (R.tile i)) {x1 : ℝ}
    (hV : ∀ i, VertOK R.region x1 (P i) ∧ VertOK R.region x1 (Q i))
    (hx1 : x1 ∈ absc R) (hlo : ∃ y ∈ absc R, y < x1) (hhi : ∃ z ∈ absc R, x1 < z) :
    Balance F (absc R) x1 :=
  lemma3_nc_print R (PolyHyp.toEdgeData h) F hF hV hx1 hlo hhi

/-- the same, for a simple polygon with proper corners (the printed class: simple, all angles different from `π`). -/
theorem lemma3_nc_print_simpleLoop {N : ℕ} (R : RegionDissection N) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (P : Erdos634.Draft.LaczFormal4E.SimpleLoop n) (hinj : Function.Injective P.v)
    (hreg : R.region = Erdos634.Draft.LaczFormal4E.loopRegion P)
    (hcorner : ∀ i : Fin n, Erdos634.Draft.LaczFormal4E.oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (F : Subfield ℝ) (hF : ∀ i, SlopeIn F (R.tile i)) {x1 : ℝ}
    (hV : ∀ j : Fin n, VertOK R.region x1 (P.v j))
    (hx1 : x1 ∈ absc R) (hlo : ∃ y ∈ absc R, y < x1) (hhi : ∃ z ∈ absc R, x1 < z) :
    Balance F (absc R) x1 :=
  lemma3_nc_print_polyHyp R (Erdos634.Laczkovich.L1990NC3.polyHyp_of_simpleLoop R hn P hinj hreg hcorner) F hF
    (fun i => ⟨hV i, hV (i + 1)⟩) hx1 hlo hhi

/-- **Non-example.** The L-hexagon violates (CV) at its reflex vertex `(1,1)` (on the line `x = 1`). -/
theorem hex_not_vertOK :
    ¬ VertOK Erdos634.Draft.LaczFormal4.DL.toRegionDissection.region 1 (mkPt 1 1) := by
  intro hok
  obtain ⟨⟨ε, hε, hc⟩, _⟩ := hok (by simp)
  rw [Erdos634.Draft.LaczFormal4E.DL_region_eq_hexSet] at hc
  set δ : ℝ := min (ε / 2) (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδe : δ ≤ ε / 2 := min_le_left _ _
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have h1 : mkPt (1 + δ) 1 ∈ Erdos634.Draft.LaczFormal4E.hexSet ∩ Metric.ball (mkPt 1 1) ε := by
    refine ⟨?_, ?_⟩
    · left; simp only [mkPt_zero, mkPt_one]; refine ⟨by linarith, by linarith, by norm_num, by norm_num⟩
    · rw [Metric.mem_ball]
      have := Erdos634.Laczkovich.L1990Loc.dist_mkPt_le (1 + δ) 1 1 1
      simp only [sub_self, abs_zero, add_zero, add_sub_cancel_left] at this
      rw [abs_of_pos hδ0] at this; linarith
  have h2 : mkPt 1 (1 + δ) ∈ Erdos634.Draft.LaczFormal4E.hexSet ∩ Metric.ball (mkPt 1 1) ε := by
    refine ⟨?_, ?_⟩
    · right; simp only [mkPt_zero, mkPt_one]; refine ⟨by norm_num, by norm_num, by linarith, by linarith⟩
    · rw [Metric.mem_ball]
      have := Erdos634.Laczkovich.L1990Loc.dist_mkPt_le 1 (1 + δ) 1 1
      simp only [sub_self, abs_zero, zero_add, add_sub_cancel_left] at this
      rw [abs_of_pos hδ0] at this; linarith
  have hm := hc h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmem := hm.1
  simp only [Erdos634.Draft.LaczFormal4E.hexSet, Set.mem_setOf_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    mkPt_zero, mkPt_one] at hmem
  rcases hmem with ⟨_, _, _, h4⟩ | ⟨_, h3, _, _⟩ <;> nlinarith

end Erdos634.Laczkovich.L1990Loc

#print axioms Erdos634.Laczkovich.L1990Loc.lemma3_nc_print
#print axioms Erdos634.Laczkovich.L1990Loc.lemma3_nc_print_polyHyp
#print axioms Erdos634.Laczkovich.L1990Loc.lemma3_nc_print_simpleLoop
#print axioms Erdos634.Laczkovich.L1990Loc.hex_not_vertOK
