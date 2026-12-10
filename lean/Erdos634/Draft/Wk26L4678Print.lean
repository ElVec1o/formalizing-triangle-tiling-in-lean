import Mathlib
import Erdos634.Draft.FBGP48Ang
import Erdos634.Draft.LaczFormalRG10Lemma48Wit
import Erdos634.Draft.LaczFormalRG8Final
import Erdos634.Draft.LaczFormalRG5GammaC

/-!
# Wk26L4678Print: Laczkovich, DCG 48 (2012), Lemmas 4.6, 4.7 and 4.8 (pairing AND classification) in one printed form each, with witnesses (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (DCG 48 (2012), Lemmas 4.5-4.8), Beeson, Beeson-Zhang.

Context of Section 4 (Lean): a `PolyTiling N M` (a tiling of a convex polygon `A` by `N` congruent triangles with sides `a = slen 0`, `b = slen 1`, `c = slen 2`, angles `alpha, beta, gamma`),
`RegularPQ` (the regularity of Section 2), `Comm a b`, `not Comm a c`.

* `lemma46_print` (printed 4.6: "If a and b are commensurable and c is not a rational multiple of a, then the graph Gamma_c is empty") is `RG.polytiling_gc_empty` (already the printed statement
  in the polygon setting; no new content, restated for the witness).  `lemma47_print` (printed 4.7: "the sides of A are pairwise commensurable") is `RG.polytiling_rational` unfolded
  (`RationalPoly` is by definition pairwise commensurability of the sides).  Witnesses on the two-tile parallelogram of the 30-60-90 tile (`vTiling`): hypotheses hold, conclusions obtained
  (4.6's conclusion is the emptiness of the graph there).
* `lemma48_print` (printed 4.8: "the triangles that have their side of length c in the interior of A come in pairs.  The triangles of each pair have a common side of length c, and thus they form a
  quadrilateral which is either a parallelogram of sides a, b and of angles gamma, alpha + beta, or a kite of sides a, b and of angles 2 beta, gamma, 2 alpha, gamma") in ONE theorem: the pairing half
  (`polytiling_lemma48`) together with the classification half (`FBGP48.pair_shape_angles`), plus the side lengths.  Convention (stated, not an author's choice but an explicit reading): the
  "angle of the quadrilateral at `U`" is the sum of the angles of the two tiles at `U` (the two tiles lie on opposite sides of `UV`, so these angles are adjacent); a kite is the pair `(W, W')` with `W'`
  the mirror image of `W` in the line `UV`, a parallelogram the pair with `W' = U + V - W` (both in coordinates, as in `pair_shape_tiles`).  Which of `U`, `V` carries `2 alpha` is not fixed by the print and is a disjunction.
  Witness: the same two-tile parallelogram.

NAMED BLOCKERS for the other rows of the Section 4 list (no Lean theorem written; each stops on a statement choice or an unsatisfiable-so-far hypothesis set, recorded in internal notes):
* Lemma 4.2 (printed: `a` not a nonnegative rational combination of `b`, `c`; `V` normal endpoint of a `Gamma_a` edge => an edge of `Gamma_a` starts at `V`): the Lean forms are `RG.gc_head_out`/`ga_head_out_half` (head configuration `HeadCfg`, conclusion `Gamma_a` OR `Gamma_k`)
  and `Graph.Four.head_out_edge`; the `Gamma_a`-only conclusion of the print is not what is proved, and the hypothesis set has no known instance in a real tiling (PAPER_MAP recorded blocker for `head_out_edge`/`GE_indegree`), so a witness cannot be given.
* Lemma 4.3 / 4.4 (a side `XY` of `A`, interior vertices normal with no `Gamma` edge starting): Lean has (ii) along a side of the TARGET triangle (`Graph.lemma43_ii`, hypothesis `SideNormal`, not the printed "no edge of Gamma_a starts") and the polygon
  forms `RG4Walk.walk_rules`/`edge_multiple`, `RG11IIa`/`RG11Corner` (part (iii)), whose hypotheses are not witnessed in the corpus (audit note G-NOV11-1).  Part (i) of 4.3/4.4 and the printed "equation at X is of the form p(alpha+beta) = delta" have no counterpart as one statement.
* Lemma 4.5 (`T`, `T'` on the same side of `XY` with common vertex `V`...): Lean `RG7Trans` (transition lemma, parity form) and `gc_head_out` are the `Gamma_c` consequences; the print's T/T' configuration is not a Lean hypothesis block.
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.CertCoord
  Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.Wk26L4678Print

/-! ## Lemmas 4.6 and 4.7 -/

/-- **Printed Lemma 4.6** (polygon version). -/
theorem lemma46_print {N M : ℕ} [NeZero M] (T : PolyTiling N M) (hreg : RegularPQ T.C) (hab : Comm (slen T.C 0) (slen T.C 1))
    (hac : ¬ Comm (slen T.C 0) (slen T.C 2)) : ∀ X H : Plane, ¬ GcEdge T.C X H :=
  polytiling_gc_empty T hreg hab hac

/-- **Printed Lemma 4.7** (polygon version): the sides of `A` are pairwise commensurable. -/
theorem lemma47_print {N M : ℕ} [NeZero M] (T : PolyTiling N M) (hreg : RegularPQ T.C) (hab : Comm (slen T.C 0) (slen T.C 1))
    (hac : ¬ Comm (slen T.C 0) (slen T.C 2)) : ∀ i j : Fin M, Comm (T.P.side i) (T.P.side j) :=
  polytiling_rational T hreg hab hac

theorem lemma46_witness : ∀ X H : Plane, ¬ GcEdge vTiling.C X H :=
  lemma46_print vTiling (pDiss_regular one_pos vT_pos) vTiling_comm vTiling_notComm

theorem lemma47_witness : ∀ i j : Fin 4, Comm (vTiling.P.side i) (vTiling.P.side j) :=
  lemma47_print vTiling (pDiss_regular one_pos vT_pos) vTiling_comm vTiling_notComm

/-! ## Lemma 4.8 -/

/-- the pair `(W, W')` is a kite: `W'` is the mirror image of `W` in the line `UV` (coordinate form of `pair_shape_tiles`). -/
def KiteShape (U V W W' : Plane) : Prop :=
  ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2) * (W' 0 - U 0)
      = 2 * ((V 0 - U 0) * (W 0 - U 0) + (V 1 - U 1) * (W 1 - U 1)) * (V 0 - U 0) - ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2) * (W 0 - U 0) ∧
  ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2) * (W' 1 - U 1)
      = 2 * ((V 0 - U 0) * (W 0 - U 0) + (V 1 - U 1) * (W 1 - U 1)) * (V 1 - U 1) - ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2) * (W 1 - U 1)

/-- the pair `(W, W')` is a parallelogram pair: `W' = U + V - W` (the diagonals `UV` and `WW'` bisect each other). -/
def ParaShape (U V W W' : Plane) : Prop := W' 0 = U 0 + V 0 - W 0 ∧ W' 1 = U 1 + V 1 - W 1

theorem tile_third {N : ℕ} (D : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i k k', dist ((D.tile i).pts k) ((D.tile i).pts k') = dist (D.model.pts (idx i k)) (D.model.pts (idx i k')))
    (t : Fin N) {p q r : Fin 3} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hr : idx t r = 2) :
    dist ((D.tile t).pts p) ((D.tile t).pts r) = slen D (idx t q) ∧
    dist ((D.tile t).pts q) ((D.tile t).pts r) = slen D (idx t p) ∧
    ((idx t p = 0 ∧ idx t q = 1) ∨ (idx t p = 1 ∧ idx t q = 0)) := by
  have ip := (idx t).injective
  have hpq' : idx t p ≠ idx t q := fun h => hpq (ip h)
  have hp2 : idx t p ≠ 2 := fun h => hpr (ip (h.trans hr.symm))
  have hq2 : idx t q ≠ 2 := fun h => hqr (ip (h.trans hr.symm))
  refine ⟨?_, ?_, ?_⟩
  · rw [hidx t p r, hr]
    exact dist_model_opp D (idx t p) 2 (idx t q) hp2 (Ne.symm hq2) hpq'
  · rw [hidx t q r, hr]
    exact dist_model_opp D (idx t q) 2 (idx t p) hq2 (Ne.symm hp2) hpq'.symm
  · have key : ∀ x y : Fin 3, x ≠ y → x ≠ 2 → y ≠ 2 → ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) := by decide
    exact key _ _ hpq' hp2 hq2

/-- the conclusion of the printed Lemma 4.8 for the tile `i` with side `UV` along `d`. -/
def Lem48Concl {N : ℕ} (D : CongruentRegionDissection N) (i : Fin N) (d : V2) (U V : Plane) : Prop :=
  ∃ j : Fin N, j ≠ i ∧ TriStep (D.tile j) (neg2 d) V U ∧
    ∃ kk f g kk' f' g' : Fin 3, (D.tile i).pts kk = U ∧ (D.tile i).pts f = V ∧ (D.tile j).pts kk' = V ∧ (D.tile j).pts f' = U ∧
      (f ≠ kk ∧ g ≠ kk ∧ g ≠ f) ∧ (f' ≠ kk' ∧ g' ≠ kk' ∧ g' ≠ f') ∧
      -- the two tiles have `gamma` at the third vertices `W = (tile i).pts g`, `W' = (tile j).pts g'`
      (D.tile i).angleAt g = D.model.angleAt 2 ∧ (D.tile j).angleAt g' = D.model.angleAt 2 ∧
      -- the four sides of the quadrilateral `U W V W'` are `a` and `b`
      ((dist U ((D.tile i).pts g) = slen D 0 ∧ dist V ((D.tile i).pts g) = slen D 1) ∨
        (dist U ((D.tile i).pts g) = slen D 1 ∧ dist V ((D.tile i).pts g) = slen D 0)) ∧
      ((dist U ((D.tile j).pts g') = slen D 0 ∧ dist V ((D.tile j).pts g') = slen D 1) ∨
        (dist U ((D.tile j).pts g') = slen D 1 ∧ dist V ((D.tile j).pts g') = slen D 0)) ∧
      -- KITE with angles `2 alpha`, `2 beta` at `U`, `V` (in either order), or PARALLELOGRAM with `alpha + beta` at `U` and `V`
      ((KiteShape U V ((D.tile i).pts g) ((D.tile j).pts g') ∧
          (((D.tile i).angleAt kk + (D.tile j).angleAt f' = 2 * D.model.angleAt 0 ∧
              (D.tile i).angleAt f + (D.tile j).angleAt kk' = 2 * D.model.angleAt 1) ∨
            ((D.tile i).angleAt kk + (D.tile j).angleAt f' = 2 * D.model.angleAt 1 ∧
              (D.tile i).angleAt f + (D.tile j).angleAt kk' = 2 * D.model.angleAt 0))) ∨
        (ParaShape U V ((D.tile i).pts g) ((D.tile j).pts g') ∧
          (D.tile i).angleAt kk + (D.tile j).angleAt f' = D.model.angleAt 0 + D.model.angleAt 1 ∧
          (D.tile i).angleAt f + (D.tile j).angleAt kk' = D.model.angleAt 0 + D.model.angleAt 1))

/-- **Printed Laczkovich Lemma 4.8**, polygon version, pairing and classification in one statement. -/
theorem lemma48_print {N M : ℕ} [NeZero M] (T : PolyTiling N M) (hreg : RegularPQ T.C) (hab : Comm (slen T.C 0) (slen T.C 1))
    (hac : ¬ Comm (slen T.C 0) (slen T.C 2)) {i : Fin N} {d : V2} {U V : Plane} (hS : TriStep (T.C.tile i) d U V)
    (hc : dist U V = slen T.C 2) {m : Plane} (hm : m ∈ openSegment ℝ U V) (hmi : m ∈ interior T.C.region) :
    Lem48Concl T.C i d U V := by
  classical
  obtain ⟨j, hji, hSj⟩ := polytiling_lemma48 T hreg hab hac hS hc hm hmi
  obtain ⟨idx, hA, hcnt⟩ := hreg
  have hidx := idx_dist_of_angle T.C idx hA
  have h0 : slen T.C 0 ≠ slen T.C 2 := fun h => hac (by rw [← h]; exact comm_refl' _)
  have h1 : slen T.C 1 ≠ slen T.C 2 := fun h => hac (comm_trans' hab (by rw [h]; exact comm_refl' _))
  obtain ⟨kk, f, g, kk', f', g', e1, e2, e3, e4, ig, ig', hg, hg', hcase⟩ :=
    FBGP48.pair_shape_angles T.C idx hidx hA h0 h1 hS hSj hc
  have hS2 := hS
  have hSj2 := hSj
  obtain ⟨k0, f0, g0, hk0, hf0, hfk, hgk, hgf, -, -⟩ := hS2
  obtain ⟨k1, f1, g1, hk1, hf1, hfk', hgk', hgf', -, -⟩ := hSj2
  have ekk : k0 = kk := (T.C.tile i).indep.injective (hk0.trans e1.symm)
  have eff : f0 = f := (T.C.tile i).indep.injective (hf0.trans e2.symm)
  have ekk' : k1 = kk' := (T.C.tile j).indep.injective (hk1.trans e3.symm)
  have eff' : f1 = f' := (T.C.tile j).indep.injective (hf1.trans e4.symm)
  rw [ekk, eff] at hfk
  rw [ekk] at hgk
  rw [eff] at hgf
  rw [ekk', eff'] at hfk'
  rw [ekk'] at hgk'
  rw [eff'] at hgf'
  -- the third vertex `g0` of the TriStep carries the label 2, hence it is `g`
  have iA := (idx i).injective
  have iB := (idx j).injective
  have hg2 : idx i g0 = 2 := by
    have hAB : idx i kk ≠ idx i f := fun h => hfk (iA h).symm
    have hBC : idx i f ≠ idx i g0 := fun h => hgf (iA h).symm
    have hAC : idx i kk ≠ idx i g0 := fun h => hgk (iA h).symm
    have dUV : dist U V = slen T.C (idx i g0) := by
      rw [← e1, ← e2, hidx]; exact dist_model_opp T.C _ _ _ hAB hBC hAC
    exact opp_eq_two T.C h0 h1 _ (dUV.symm.trans hc)
  have hg2' : idx j g1 = 2 := by
    have hAB : idx j kk' ≠ idx j f' := fun h => hfk' (iB h).symm
    have hBC : idx j f' ≠ idx j g1 := fun h => hgf' (iB h).symm
    have hAC : idx j kk' ≠ idx j g1 := fun h => hgk' (iB h).symm
    have dVU : dist V U = slen T.C (idx j g1) := by
      rw [← e3, ← e4, hidx]; exact dist_model_opp T.C _ _ _ hAB hBC hAC
    exact opp_eq_two T.C h0 h1 _ (dVU.symm.trans ((dist_comm V U).trans hc))
  have hgg : g = g0 := iA (ig.trans hg2.symm)
  have hgg' : g' = g1 := iB (ig'.trans hg2'.symm)
  subst hgg
  subst hgg'
  -- sides
  obtain ⟨s1, s2, lab⟩ := tile_third T.C idx hidx i (p := kk) (q := f) (r := g) (fun h => hfk h.symm) (fun h => hgk h.symm)
    (fun h => hgf h.symm) ig
  obtain ⟨t1, t2, lab'⟩ := tile_third T.C idx hidx j (p := kk') (q := f') (r := g') (fun h => hfk' h.symm) (fun h => hgk' h.symm)
    (fun h => hgf' h.symm) ig'
  rw [e1] at s1
  rw [e2] at s2
  rw [e3] at t1
  rw [e4] at t2
  refine ⟨j, hji, hSj, kk, f, g, kk', f', g', e1, e2, e3, e4, ⟨hfk, hgk, hgf⟩, ⟨hfk', hgk', hgf'⟩, hg, hg', ?_, ?_, ?_⟩
  · rcases lab with ⟨l1, l2⟩ | ⟨l1, l2⟩
    · right; rw [l2] at s1; rw [l1] at s2; exact ⟨s1, s2⟩
    · left; rw [l2] at s1; rw [l1] at s2; exact ⟨s1, s2⟩
  · rcases lab' with ⟨l1, l2⟩ | ⟨l1, l2⟩
    · left; rw [l1] at t2; rw [l2] at t1; exact ⟨t2, t1⟩
    · right; rw [l1] at t2; rw [l2] at t1; exact ⟨t2, t1⟩
  · rcases hcase with ⟨hco, k1', k2'⟩ | ⟨hco, k1', k2'⟩
    · left
      refine ⟨hco, ?_⟩
      rcases lab with ⟨l1, l2⟩ | ⟨l1, l2⟩
      · left; rw [l1] at k1'; rw [l2] at k2'; exact ⟨k1', k2'⟩
      · right; rw [l1] at k1'; rw [l2] at k2'; exact ⟨k1', k2'⟩
    · exact Or.inr ⟨hco, k1', k2'⟩

/-! ## Witness: the two-tile parallelogram of the 30-60-90 tile -/

theorem lemma48_witness_print : ∃ (i : Fin 2) (d : V2) (U V : Plane) (m : Plane),
    TriStep (vTiling.C.tile i) d U V ∧ dist U V = slen vTiling.C 2 ∧ m ∈ openSegment ℝ U V ∧ m ∈ interior vTiling.C.region ∧
    Lem48Concl vTiling.C i d U V := by
  have hv := vT_pos
  have hS : TriStep (vTiling.C.tile 0) (0, vT) (mkPt 1 0) (mkPt 1 vT) := by
    refine ⟨0, 1, 2, rfl, rfl, by decide, by decide, by decide, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · simp [crs, toV2, mkPt]
      · simp [dt, toV2, mkPt]; positivity
    · show 0 < crs (0, vT) (toV2 (mkPt 0 0 - mkPt 1 0))
      simp [crs, toV2, mkPt]; exact hv
  have hc : dist (mkPt 1 0) (mkPt 1 vT) = slen vTiling.C 2 := by
    rw [vDiss_slen2]
    rw [EuclideanSpace.dist_eq]
    simp [Fin.sum_univ_two, mkPt, vT]
  have hm : mkPt 1 (vT / 2) ∈ openSegment ℝ (mkPt 1 0) (mkPt 1 vT) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext j; fin_cases j <;> simp [mkPt] <;> ring
  exact ⟨0, (0, vT), mkPt 1 0, mkPt 1 vT, mkPt 1 (vT / 2), hS, hc, hm, vTiling_mid_interior,
    lemma48_print vTiling (pDiss_regular one_pos vT_pos) vTiling_comm vTiling_notComm hS hc hm vTiling_mid_interior⟩

end Erdos634.Draft.Wk26L4678Print

#print axioms Erdos634.Draft.Wk26L4678Print.lemma46_print
#print axioms Erdos634.Draft.Wk26L4678Print.lemma47_print
#print axioms Erdos634.Draft.Wk26L4678Print.lemma48_print
#print axioms Erdos634.Draft.Wk26L4678Print.lemma46_witness
#print axioms Erdos634.Draft.Wk26L4678Print.lemma47_witness
#print axioms Erdos634.Draft.Wk26L4678Print.lemma48_witness_print
