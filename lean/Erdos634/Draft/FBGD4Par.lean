-- PROMOTED 2026-11-19 (internal notes) from FBG_D4Par_Scratch20261116.lean by plain copy: statements and proofs unchanged; the 'scratch, never imported' wording below is the original header. NOTE/UNAUDITED (internal, one reader). Credit: Beeson, Beeson-Rosu, Laczkovich, Zhang, Paliy as in the original header.
import Erdos634.Draft.LaczFormalRG4Side
import Erdos634.Draft.LaczFormalBZBridge
import Erdos634.Draft.LaczFormalRG4Wit
import Erdos634.Draft.LaczFormalHexCell
import Erdos634.Draft.LaczFormalIVcHexWit
import Erdos634.Draft.LaczFormalRGCaseVWit

/-!
# FBG_D4Par_Scratch20261116 (scratch, never imported; internal notes AI reader 2026-11-16, the build)
Part 1 of the 2 x 1 parallelogram tiling `D4` (4 tiles) used for G-NOV11-1 / G-NOV15-1: two translated copies of the two-tile parallelogram `pDiss`.
UNAUDITED.
-/
open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.CertCoord

namespace Erdos634.Draft.LaczFormal.RG
namespace FBGD4

variable {b s t : ℝ}

noncomputable def tau (b : ℝ) : Plane ≃ᵃⁱ[ℝ] Plane := AffineIsometryEquiv.constVAdd ℝ Plane (mkPt b 0)

theorem tau_apply (b : ℝ) (x : Plane) : tau b x = mkPt b 0 + x := by
  simp [tau]

theorem tau_0 (b : ℝ) (x : Plane) : (tau b x) 0 = b + x 0 := by rw [tau_apply]; simp [mkPt]
theorem tau_1 (b : ℝ) (x : Plane) : (tau b x) 1 = x 1 := by rw [tau_apply]; simp [mkPt]

noncomputable def C2 (b s t : ℝ) (hb : 0 < b) (ht : 0 < t) : CongruentRegionDissection 2 :=
  mapCongruentRegionDissection (tau b) (pDiss b s t hb ht)

theorem C2_region_iff (hb : 0 < b) (ht : 0 < t) (x : Plane) :
    x ∈ (C2 b s t hb ht).region ↔
      0 ≤ x 1 ∧ x 1 ≤ t ∧ b * t ≤ t * x 0 - s * x 1 ∧ 0 ≤ t * (2 * b - x 0) + s * x 1 := by
  show x ∈ (tau b).toAffineEquiv '' (parPoly b s t hb ht).carrier ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    have h := (parPoly_carrier hb ht y).mp hy
    have e0 : ((tau b).toAffineEquiv y) 0 = b + y 0 := tau_0 b y
    have e1 : ((tau b).toAffineEquiv y) 1 = y 1 := tau_1 b y
    rw [e0, e1]
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨h1, h2, by nlinarith, by nlinarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨x - mkPt b 0, ?_, ?_⟩
    · rw [parPoly_carrier hb ht]
      simp only [PiLp.sub_apply, mkPt_zero, mkPt_one]
      refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩
    · show tau b (x - mkPt b 0) = x
      rw [tau_apply]; abel

theorem C1_region_iff (hb : 0 < b) (ht : 0 < t) (x : Plane) :
    x ∈ (pDiss b s t hb ht).region ↔
      0 ≤ x 1 ∧ x 1 ≤ t ∧ 0 ≤ t * x 0 - s * x 1 ∧ t * x 0 - s * x 1 ≤ b * t := by
  show x ∈ (parPoly b s t hb ht).carrier ↔ _
  rw [parPoly_carrier hb ht]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, by nlinarith⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, by nlinarith⟩

theorem D4_disj (hb : 0 < b) (ht : 0 < t) :
    Disjoint (interior (pDiss b s t hb ht).region) (interior (C2 b s t hb ht).region) := by
  refine disj_int (disj_aff (linF t (-s)) (linF_ne (c := 1) (d := 0) (by simp; exact ht.ne')) (b * t) ?_ ?_)
  · intro x hx
    rw [linF_apply]
    have := (C1_region_iff hb ht x).mp hx
    linarith [this.2.2.2]
  · intro x hx
    rw [linF_apply]
    have := (C2_region_iff hb ht x).mp hx
    linarith [this.2.2.1]


/-! ### Part 2: regularity of a translate, the union D4, the big parallelogram -/

theorem map_regular {N : ℕ} (e : Plane ≃ᵃⁱ[ℝ] Plane) (C : CongruentRegionDissection N) (h : RegularPQ C) :
    RegularPQ (mapCongruentRegionDissection e C) := by
  obtain ⟨idx, hA, hc⟩ := h
  refine ⟨idx, fun i v => ?_, fun X => ?_⟩
  · show angleAt C.model (idx i v) = angleAt (Erdos634.DissectionMap.mapTri e.toAffineEquiv (C.tile i)) v
    rw [angleAt_of_iso' e.toIsometryEquiv (T := C.tile i) (fun k => rfl) v]
    exact hA i v
  · have key : ∀ l, cntR (mapCongruentRegionDissection e C) idx X l = cntR C idx (e.symm X) l := by
      intro l
      unfold cntR
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      show (e ((C.tile p.1).pts p.2) = X ∧ idx p.1 p.2 = l) ↔ ((C.tile p.1).pts p.2 = e.symm X ∧ idx p.1 p.2 = l)
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by rw [← h1]; simp, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; simp, h2⟩
    rw [key, key]
    exact hc _

noncomputable def D4 (b s t : ℝ) (hb : 0 < b) (ht : 0 < t) : CongruentRegionDissection (2 + 2) :=
  unionCongruentRegion (pDiss b s t hb ht) (C2 b s t hb ht) rfl (D4_disj hb ht)

theorem D4_region (hb : 0 < b) (ht : 0 < t) :
    (D4 b s t hb ht).region = (parPoly (2 * b) s t (by positivity) ht).carrier := by
  show (pDiss b s t hb ht).region ∪ (C2 b s t hb ht).region = _
  ext x
  rw [parPoly_carrier (by positivity) ht, Set.mem_union, C1_region_iff hb ht, C2_region_iff hb ht]
  constructor
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨h1, h2, h3, by nlinarith⟩
    · exact ⟨h1, h2, by nlinarith, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    by_cases hc : t * x 0 - s * x 1 ≤ b * t
    · exact Or.inl ⟨h1, h2, h3, hc⟩
    · exact Or.inr ⟨h1, h2, (not_le.mp hc).le, h4⟩

theorem D4_regular (hb : 0 < b) (ht : 0 < t) : RegularPQ (D4 b s t hb ht) :=
  regular_union (pDiss b s t hb ht) (C2 b s t hb ht) rfl (D4_disj hb ht) (pDiss_regular hb ht)
    (map_regular (tau b) (pDiss b s t hb ht) (pDiss_regular hb ht))

noncomputable def D4Tiling (b s t : ℝ) (hb : 0 < b) (ht : 0 < t) : PolyTiling (2 + 2) 4 where
  C := D4 b s t hb ht
  P := parPoly (2 * b) s t (by positivity) ht
  region_eq := D4_region hb ht


/-! ### Part 3: the T-vertex V = (b,0) on the base of D4 and `edge_consec` -/

theorem tile_l (hb : 0 < b) (ht : 0 < t) (i : Fin 2) (k : Fin 3) :
    ((D4 b s t hb ht).tile (Fin.castAdd 2 i)).pts k = ((pDiss b s t hb ht).tile i).pts k := by
  unfold D4; rw [union_tile_left]

theorem tile_r (hb : 0 < b) (ht : 0 < t) (i : Fin 2) (k : Fin 3) :
    ((D4 b s t hb ht).tile (Fin.natAdd 2 i)).pts k = tau b (((pDiss b s t hb ht).tile i).pts k) := by
  unfold D4; rw [union_tile_right]; rfl

theorem tau_mkPt (b x y : ℝ) : tau b (mkPt x y) = mkPt (b + x) y := by
  rw [tau_apply]; ext i; fin_cases i <;> simp [mkPt]

theorem step1 (hb : 0 < b) (ht : 0 < t) :
    TriStep ((D4 b s t hb ht).tile (Fin.castAdd 2 0)) (toV2 ((parPoly (2 * b) s t (by positivity) ht).e 0))
      (mkPt 0 0) (mkPt b 0) := by
  refine ⟨2, 0, 1, ?_, ?_, by decide, by decide, by decide, ?_, ?_⟩
  · rw [tile_l]; rfl
  · rw [tile_l]; rfl
  · unfold Erdos634.Draft.LaczFormal.Graph.Par
    simp [crs, dt, toV2, ConvPoly.e, parPoly, mkPt]
    first | (constructor <;> nlinarith [hb]) | nlinarith [hb]
  · rw [tile_l]
    show 0 < crs _ (toV2 (mkPt s t - mkPt 0 0))
    simp [crs, toV2, ConvPoly.e, parPoly, mkPt]
    nlinarith [mul_pos hb ht]

theorem step2 (hb : 0 < b) (ht : 0 < t) :
    TriStep ((D4 b s t hb ht).tile (Fin.natAdd 2 0)) (toV2 ((parPoly (2 * b) s t (by positivity) ht).e 0))
      (mkPt b 0) (mkPt (2 * b) 0) := by
  refine ⟨2, 0, 1, ?_, ?_, by decide, by decide, by decide, ?_, ?_⟩
  · rw [tile_r]; show tau b (mkPt 0 0) = _; rw [tau_mkPt]; simp
  · rw [tile_r]; show tau b (mkPt b 0) = _; rw [tau_mkPt]; congr 1; ring
  · unfold Erdos634.Draft.LaczFormal.Graph.Par
    simp [crs, dt, toV2, ConvPoly.e, parPoly, mkPt]
    first | (constructor <;> nlinarith [hb]) | nlinarith [hb]
  · rw [tile_r]
    show 0 < crs _ (toV2 (tau b (mkPt s t) - mkPt b 0))
    rw [tau_mkPt]
    simp [crs, toV2, ConvPoly.e, parPoly, mkPt]
    nlinarith [mul_pos hb ht]

noncomputable def Dw : CongruentRegionDissection (2 + 2) := D4 1 wS wT one_pos wT_pos
noncomputable def Pw : ConvPoly 4 := parPoly (2 * 1) wS wT (by positivity) wT_pos

theorem Dw_region : Dw.region = Pw.carrier := D4_region one_pos wT_pos

theorem edge_consec_instance :
    ∃ idx : Fin (2 + 2) → Equiv.Perm (Fin 3), CaseIV Dw idx ∧
      (((idx (Fin.castAdd 2 0) 2 = 1 ∧ idx (Fin.castAdd 2 0) 0 = 2) ∨ (idx (Fin.castAdd 2 0) 2 = 2 ∧ idx (Fin.castAdd 2 0) 0 = 1)) →
          idx (Fin.natAdd 2 0) 2 = idx (Fin.castAdd 2 0) 2 ∧ idx (Fin.natAdd 2 0) 0 = idx (Fin.castAdd 2 0) 0) ∧
      (idx (Fin.castAdd 2 0) 2 = 0 → idx (Fin.natAdd 2 0) 2 = 0) ∧
      (idx (Fin.natAdd 2 0) 0 = 0 → idx (Fin.castAdd 2 0) 0 = 0) ∧
      (((idx (Fin.natAdd 2 0) 2 = 1 ∧ idx (Fin.natAdd 2 0) 0 = 2) ∨ (idx (Fin.natAdd 2 0) 2 = 2 ∧ idx (Fin.natAdd 2 0) 0 = 1)) →
          idx (Fin.natAdd 2 0) 2 = idx (Fin.castAdd 2 0) 2 ∧ idx (Fin.natAdd 2 0) 0 = idx (Fin.castAdd 2 0) 0) := by
  obtain ⟨idx, hA, hcnt⟩ := D4_regular (s := wS) one_pos wT_pos
  have hC : CaseIV Dw idx := ⟨idx_dist_of_angle Dw idx hA, hA, wTiling_notComb, wTiling_gamma, fun X => hcnt X⟩
  haveI : HasFansC Dw.toRegionDissection := hasFansC_poly _ Pw Dw_region
  have hV : mkPt 1 0 = (1 - (1 / 2 : ℝ)) • Pw.v 0 + (1 / 2 : ℝ) • Pw.v (0 + 1) := by
    show mkPt 1 0 = (1 - (1 / 2 : ℝ)) • mkPt 0 0 + (1 / 2 : ℝ) • mkPt (2 * 1) 0
    ext i; fin_cases i <;> simp [mkPt] <;> norm_num
  have h := edge_consec Dw Pw Dw_region idx hC (i := 0) (t := 1 / 2) (by norm_num) (by norm_num) (V := mkPt 1 0) hV
    (U := mkPt 0 0) (U'' := mkPt (2 * 1) 0) (j1 := Fin.castAdd 2 0) (j2 := Fin.natAdd 2 0)
    (step1 one_pos wT_pos) (step2 one_pos wT_pos) 2 0 0 2
    (by show ((D4 1 wS wT one_pos wT_pos).tile (Fin.natAdd 2 0)).pts 2 = _; rw [tile_r]; show tau 1 (mkPt 0 0) = _; rw [tau_mkPt]; simp)
    (by show ((D4 1 wS wT one_pos wT_pos).tile (Fin.natAdd 2 0)).pts 0 = _; rw [tile_r]; show tau 1 (mkPt 1 0) = _; rw [tau_mkPt]; norm_num)
    (by show ((D4 1 wS wT one_pos wT_pos).tile (Fin.castAdd 2 0)).pts 0 = _; rw [tile_l]; rfl)
    (by show ((D4 1 wS wT one_pos wT_pos).tile (Fin.castAdd 2 0)).pts 2 = _; rw [tile_l]; rfl)
  exact ⟨idx, hC, h⟩


/-! ### Part 4: `walk_rules` along the base and `edge_multiple` along the right side -/

theorem step3 (hb : 0 < b) (ht : 0 < t) :
    TriStep ((D4 b s t hb ht).tile (Fin.natAdd 2 1)) (toV2 ((parPoly (2 * b) s t (by positivity) ht).e 1))
      (mkPt (2 * b) 0) (mkPt (2 * b + s) t) := by
  refine ⟨1, 2, 0, ?_, ?_, by decide, by decide, by decide, ?_, ?_⟩
  · rw [tile_r]; show tau b (mkPt b 0) = _; rw [tau_mkPt]; congr 1; ring
  · rw [tile_r]; show tau b (mkPt (b + s) t) = _; rw [tau_mkPt]; congr 1; ring
  · unfold Erdos634.Draft.LaczFormal.Graph.Par
    simp [crs, dt, toV2, ConvPoly.e, parPoly, mkPt]
    first | (constructor <;> nlinarith [hb, ht, sq_nonneg s, mul_pos ht ht]) | nlinarith [hb, ht, sq_nonneg s, mul_pos ht ht]
  · rw [tile_r]
    show 0 < crs _ (toV2 (tau b (mkPt s t) - mkPt (2 * b) 0))
    rw [tau_mkPt]
    simp [crs, toV2, ConvPoly.e, parPoly, mkPt]
    nlinarith [mul_pos hb ht]

theorem pt_ne (x y x' y' : ℝ) (h : y ≠ y') : mkPt x y ≠ mkPt x' y' := fun e =>
  h (by have := congrArg (fun p : Plane => p 1) e; simpa [mkPt] using this)

theorem pt_ne' (x y x' y' : ℝ) (h : x ≠ x') : mkPt x y ≠ mkPt x' y' := fun e =>
  h (by have := congrArg (fun p : Plane => p 0) e; simpa [mkPt] using this)

theorem walk_rules_instance :
    ∃ idx : Fin (2 + 2) → Equiv.Perm (Fin 3), CaseIV Dw idx ∧
      ((∀ a b : Fin 3, ((a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) →
        ((TyAt Dw idx (Fin.castAdd 2 0) (mkPt 0 0) a ∧ TyAt Dw idx (Fin.castAdd 2 0) (mkPt 1 0) b) ↔
          (TyAt Dw idx (Fin.natAdd 2 0) (mkPt 1 0) a ∧ TyAt Dw idx (Fin.natAdd 2 0) (mkPt (2 * 1) 0) b))) ∧
      (TyAt Dw idx (Fin.castAdd 2 0) (mkPt 0 0) 0 → TyAt Dw idx (Fin.natAdd 2 0) (mkPt 1 0) 0) ∧
      (TyAt Dw idx (Fin.natAdd 2 0) (mkPt (2 * 1) 0) 0 → TyAt Dw idx (Fin.castAdd 2 0) (mkPt 1 0) 0)) := by
  obtain ⟨idx, hA, hcnt⟩ := D4_regular (s := wS) one_pos wT_pos
  have hC : CaseIV Dw idx := ⟨idx_dist_of_angle Dw idx hA, hA, wTiling_notComb, wTiling_gamma, fun X => hcnt X⟩
  haveI : HasFansC Dw.toRegionDissection := hasFansC_poly _ Pw Dw_region
  have W : WalkT Dw.toRegionDissection (toV2 (Pw.e 0)) (Pw.v 0) (Pw.v (0 + 1))
      [(Fin.castAdd 2 0, mkPt 0 0, mkPt 1 0), (Fin.natAdd 2 0, mkPt 1 0, mkPt (2 * 1) 0)] :=
    WalkT.cons (step1 one_pos wT_pos) (WalkT.cons (step2 one_pos wT_pos) (WalkT.nil _))
  exact ⟨idx, hC, walk_rules Dw Pw Dw_region idx hC 0 W (e0 := (Fin.castAdd 2 0, mkPt 0 0, mkPt 1 0)) rfl
    (el := (Fin.natAdd 2 0, mkPt 1 0, mkPt (2 * 1) 0)) rfl⟩

theorem edge_multiple_instance :
    ∃ idx : Fin (2 + 2) → Equiv.Perm (Fin 3), CaseIV Dw idx ∧ ∃ m : ℕ, 0 < m ∧ Pw.side 1 = m * slen Dw 0 := by
  obtain ⟨idx, hA, hcnt⟩ := D4_regular (s := wS) one_pos wT_pos
  have hC : CaseIV Dw idx := ⟨idx_dist_of_angle Dw idx hA, hA, wTiling_notComb, wTiling_gamma, fun X => hcnt X⟩
  haveI : HasFansC Dw.toRegionDissection := hasFansC_poly _ Pw Dw_region
  have W : WalkT Dw.toRegionDissection (toV2 (Pw.e 1)) (Pw.v 1) (Pw.v (1 + 1))
      [(Fin.natAdd 2 1, mkPt (2 * 1) 0, mkPt (2 * 1 + wS) wT)] :=
    WalkT.cons (step3 one_pos wT_pos) (WalkT.nil _)
  -- type facts for the tile j = natAdd 2 1 : (alpha at vertex 0 is the model alpha, so sigma 0 = 0)
  have hk : (Dw.tile (Fin.natAdd 2 1)).pts 1 = mkPt (2 * 1) 0 := by
    show ((D4 1 wS wT one_pos wT_pos).tile (Fin.natAdd 2 1)).pts 1 = _
    rw [tile_r]; show tau 1 (mkPt 1 0) = _; rw [tau_mkPt]; congr 1; ring
  have h2 : (Dw.tile (Fin.natAdd 2 1)).pts 2 = mkPt (2 * 1 + wS) wT := by
    show ((D4 1 wS wT one_pos wT_pos).tile (Fin.natAdd 2 1)).pts 2 = _
    rw [tile_r]; show tau 1 (mkPt (1 + wS) wT) = _; rw [tau_mkPt]; congr 1; ring
  have h0' : (Dw.tile (Fin.natAdd 2 1)).pts 0 = mkPt (1 + wS) wT := by
    show ((D4 1 wS wT one_pos wT_pos).tile (Fin.natAdd 2 1)).pts 0 = _
    rw [tile_r]; show tau 1 (mkPt wS wT) = _; rw [tau_mkPt]
  have hs : slen Dw 0 = wA := wDiss_slen0
  have key := Erdos634.Draft.LaczFormal.RG.nsq_p_iff Dw idx hC.hidx hC.hab hC.hac (H := mkPt (2 * 1) 0)
    (i := Fin.natAdd 2 1) (kk := 1) false hk (p := toV2 (mkPt (2 * 1 + wS) wT - mkPt (2 * 1) 0))
    (by rw [← h2]; rfl)
  have hn : nsq (toV2 (mkPt (2 * 1 + wS) wT - mkPt (2 * 1) 0)) = slen Dw 0 ^ 2 := by
    rw [hs, ← wS_sq_add]; simp [nsq, toV2, mkPt]
  have hs0 : idx (Fin.natAdd 2 1) 0 = 0 := key.mp hn
  have hne1 : idx (Fin.natAdd 2 1) 1 ≠ 0 := fun h => by
    have := (idx (Fin.natAdd 2 1)).injective (h.trans hs0.symm); exact absurd this (by decide)
  have hne2 : idx (Fin.natAdd 2 1) 2 ≠ 0 := fun h => by
    have := (idx (Fin.natAdd 2 1)).injective (h.trans hs0.symm); exact absurd this (by decide)
  have hne12 : idx (Fin.natAdd 2 1) 1 ≠ idx (Fin.natAdd 2 1) 2 := fun h => by
    have := (idx (Fin.natAdd 2 1)).injective h; exact absurd this (by decide)
  have hab : (idx (Fin.natAdd 2 1) 1 = 1 ∧ idx (Fin.natAdd 2 1) 2 = 2) ∨
      (idx (Fin.natAdd 2 1) 1 = 2 ∧ idx (Fin.natAdd 2 1) 2 = 1) := by
    generalize idx (Fin.natAdd 2 1) 1 = x at *
    generalize idx (Fin.natAdd 2 1) 2 = y at *
    revert x y; decide
  have hwT : (0:ℝ) < wT := wT_pos
  have T1 : Erdos634.Draft.LaczFormal.RG.TyAt Dw idx (Fin.natAdd 2 1) (mkPt (2 * 1) 0) (idx (Fin.natAdd 2 1) 1) := by
    intro k hk'
    fin_cases k
    · exfalso
      have hk0 : (Dw.tile (Fin.natAdd 2 1)).pts 0 = mkPt (2 * 1) 0 := hk'
      rw [h0'] at hk0; exact pt_ne _ _ _ _ hwT.ne' hk0
    · rfl
    · exfalso
      have hk0 : (Dw.tile (Fin.natAdd 2 1)).pts 2 = mkPt (2 * 1) 0 := hk'
      rw [h2] at hk0; exact pt_ne _ _ _ _ hwT.ne' hk0
  have T2 : Erdos634.Draft.LaczFormal.RG.TyAt Dw idx (Fin.natAdd 2 1) (mkPt (2 * 1 + wS) wT) (idx (Fin.natAdd 2 1) 2) := by
    intro k hk'
    fin_cases k
    · exfalso
      have hk0 : (Dw.tile (Fin.natAdd 2 1)).pts 0 = mkPt (2 * 1 + wS) wT := hk'
      rw [h0'] at hk0; exact pt_ne' _ _ _ _ (by intro h; linarith) hk0
    · exfalso
      have hk0 : (Dw.tile (Fin.natAdd 2 1)).pts 1 = mkPt (2 * 1 + wS) wT := hk'
      rw [hk] at hk0; exact pt_ne _ _ _ _ hwT.ne hk0
    · rfl
  exact ⟨idx, hC, edge_multiple Dw Pw Dw_region idx hC 1 W (e0 := (Fin.natAdd 2 1, mkPt (2 * 1) 0, mkPt (2 * 1 + wS) wT)) rfl
    (a := idx (Fin.natAdd 2 1) 1) (b := idx (Fin.natAdd 2 1) 2) hab ⟨T1, T2⟩⟩

end FBGD4
end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.FBGD4.edge_consec_instance
#print axioms Erdos634.Draft.LaczFormal.RG.FBGD4.walk_rules_instance
#print axioms Erdos634.Draft.LaczFormal.RG.FBGD4.edge_multiple_instance
