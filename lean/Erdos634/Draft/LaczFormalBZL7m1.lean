-- Draft/LaczFormalBZL7m1.lean -- COUNTEREXAMPLE to commensurability of c in the M = 6 branch (Concl6) of `bz_L7_polygon_sharp` (BZL7k2).
-- The regular hexagon of side 2 (the hexagon of IVcRatWit2) is cut into six cells Par g u w (|u| = 2, |w| = 1, u.w = -1, angle 2pi/3), each along its
-- LONG diagonal (|u - w|^2 = 7) into two point-reflected copies of the tile (a, b, c) = (1, 2, sqrt 7), gamma = 2pi/3, alpha = arccos(5/(2 sqrt 7)) not in Q pi (Niven).
-- 12 tiles, RegularPQ, M = 6: a ~ b but c NOT ~ a.  So `Comm a c` is NOT forced in the hexagon branch: 1 + rho + rho^2 = 7/4 (rho = 1/2) is not a square.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Thm 2.1 (vi)), Beeson-Zhang (arXiv 2604.01314).
import Erdos634.Draft.LaczFormalIVcRatWit3
import Erdos634.Draft.LaczFormalBZL7k2

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.CertCoord

namespace Erdos634.Draft.LaczFormal.RG

/-- the tile (1, 2, sqrt 3) carried by a 2-triangle parallelogram. -/
noncomputable def sT : PolyTiling 2 4 := pTiling 2 (-1 / 2) iT (by norm_num) iT_pos

/-- Any triangle `ct g u w` with `|u|^2 = 4`, `|w|^2 = 1`, `u.w = 1` is isometric to the model vertex for vertex. -/
theorem ct_isoS {g0 g1 u0 u1 w0 w1 : ℝ} (hD : u0 * w1 - u1 * w0 ≠ 0)
    (hu : u0 ^ 2 + u1 ^ 2 = 4) (hw : w0 ^ 2 + w1 ^ 2 = 1) (huw : u0 * w0 + u1 * w1 = -1) :
    ∃ f : Plane ≃ᵢ Plane, ∀ k, f ((ct g0 g1 u0 u1 w0 w1 hD).pts k) = sT.C.model.pts k := by
  have hh := iT_sq
  refine iso_of_dist3 ?_ ?_ ?_
  · show dist (mkPt (g0 + u0) (g1 + u1)) (mkPt (g0 + w0) (g1 + w1)) = dist (mkPt 2 0) (mkPt (-1 / 2) iT)
    refine Erdos634.SssCongruent.dist_of_sq ?_
    rw [sqd_mk, sqd_mk]; nlinarith
  · show dist (mkPt (g0 + w0) (g1 + w1)) (mkPt g0 g1) = dist (mkPt (-1 / 2) iT) (mkPt 0 0)
    refine Erdos634.SssCongruent.dist_of_sq ?_
    rw [sqd_mk, sqd_mk]; nlinarith
  · show dist (mkPt g0 g1) (mkPt (g0 + u0) (g1 + u1)) = dist (mkPt 0 0) (mkPt 2 0)
    refine Erdos634.SssCongruent.dist_of_sq ?_
    rw [sqd_mk, sqd_mk]; nlinarith


/-- **A cell**: the parallelogram `Par g u w` cut into two congruent triangles (point reflections of each other), both congruent to the model `sT.C.model`. -/
noncomputable def cellS (g0 g1 u0 u1 w0 w1 : ℝ) (hD : u0 * w1 - u1 * w0 ≠ 0)
    (hu : u0 ^ 2 + u1 ^ 2 = 4) (hw : w0 ^ 2 + w1 ^ 2 = 1) (huw : u0 * w0 + u1 * w1 = -1) : CongruentRegionDissection 2 where
  region := Par g0 g1 u0 u1 w0 w1
  tile := ![ct g0 g1 u0 u1 w0 w1 hD, ct (g0 + u0 + w0) (g1 + u1 + w1) (-u0) (-u1) (-w0) (-w1) (hD2 hD)]
  covers := by
    rw [← cell_cover hD]
    ext x
    simp only [Set.mem_iUnion, Fin.exists_fin_two, Set.mem_union]
    rfl
  interiors_disjoint := by
    intro i j hij
    obtain ⟨f, c, hf, h1, h2⟩ := cell_sep (g0 := g0) (g1 := g1) hD
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Erdos634.CertGeom.interiors_disjoint_of_separating f hf c h1 h2
    · exact (Erdos634.CertGeom.interiors_disjoint_of_separating f hf c h1 h2).symm
    · exact absurd rfl hij
  model := sT.C.model
  tiles_congruent := by
    intro i
    fin_cases i
    · obtain ⟨f, hf⟩ := ct_isoS (g0 := g0) (g1 := g1) hD hu hw huw
      exact ⟨f, Equiv.refl _, hf⟩
    · have hu' : (-u0) ^ 2 + (-u1) ^ 2 = 4 := by nlinarith
      have hw' : (-w0) ^ 2 + (-w1) ^ 2 = 1 := by nlinarith
      have huw' : (-u0) * (-w0) + (-u1) * (-w1) = -1 := by nlinarith
      obtain ⟨f, hf⟩ := ct_isoS (g0 := g0 + u0 + w0) (g1 := g1 + u1 + w1) (hD2 hD) hu' hw' huw'
      exact ⟨f, Equiv.refl _, hf⟩

theorem cell_swapS0 {g0 g1 u0 u1 w0 w1 : ℝ} (hD : u0 * w1 - u1 * w0 ≠ 0)
    (hu : u0 ^ 2 + u1 ^ 2 = 4) (hw : w0 ^ 2 + w1 ^ 2 = 1) (huw : u0 * w0 + u1 * w1 = -1) (i : Fin 2) :
    ((cellS g0 g1 u0 u1 w0 w1 hD hu hw huw).tile (i + 1)).pts 1 = ((cellS g0 g1 u0 u1 w0 w1 hD hu hw huw).tile i).pts 0 := by
  fin_cases i
  · exact mkPt_congr (by ring) (by ring)
  · exact mkPt_congr (by ring) (by ring)

theorem cell_swapS1 {g0 g1 u0 u1 w0 w1 : ℝ} (hD : u0 * w1 - u1 * w0 ≠ 0)
    (hu : u0 ^ 2 + u1 ^ 2 = 4) (hw : w0 ^ 2 + w1 ^ 2 = 1) (huw : u0 * w0 + u1 * w1 = -1) (i : Fin 2) :
    ((cellS g0 g1 u0 u1 w0 w1 hD hu hw huw).tile (i + 1)).pts 0 = ((cellS g0 g1 u0 u1 w0 w1 hD hu hw huw).tile i).pts 1 := by
  fin_cases i
  · exact mkPt_congr (by ring) (by ring)
  · exact mkPt_congr (by ring) (by ring)

theorem cellS_regular {g0 g1 u0 u1 w0 w1 : ℝ} (hD : u0 * w1 - u1 * w0 ≠ 0)
    (hu : u0 ^ 2 + u1 ^ 2 = 4) (hw : w0 ^ 2 + w1 ^ 2 = 1) (huw : u0 * w0 + u1 * w1 = -1) :
    RegularPQ (cellS g0 g1 u0 u1 w0 w1 hD hu hw huw) := by
  refine ⟨fun _ => 1, fun i v => ?_, fun X => ?_⟩
  · fin_cases i
    · obtain ⟨f, hf⟩ := ct_isoS (g0 := g0) (g1 := g1) hD hu hw huw
      exact angleAt_of_iso' f hf v
    · have hu' : (-u0) ^ 2 + (-u1) ^ 2 = 4 := by nlinarith
      have hw' : (-w0) ^ 2 + (-w1) ^ 2 = 1 := by nlinarith
      have huw' : (-u0) * (-w0) + (-u1) * (-w1) = -1 := by nlinarith
      obtain ⟨f, hf⟩ := ct_isoS (g0 := g0 + u0 + w0) (g1 := g1 + u1 + w1) (hD2 hD) hu' hw' huw'
      exact angleAt_of_iso' f hf v
  · unfold cntR
    refine Finset.card_nbij' (fun x => (x.1 + 1, (1 : Fin 3))) (fun x => (x.1 + 1, (0 : Fin 3))) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx ⊢
      obtain ⟨h1, h2⟩ := hx
      rw [h2] at h1
      exact ⟨by rw [cell_swapS0 hD hu hw huw]; exact h1, trivial⟩
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx ⊢
      obtain ⟨h1, h2⟩ := hx
      rw [h2] at h1
      exact ⟨by rw [cell_swapS1 hD hu hw huw]; exact h1, trivial⟩
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx
      obtain ⟨i, k⟩ := x
      simp only at hx ⊢
      obtain ⟨h1, h2⟩ := hx
      subst h2
      ext
      · simp only; fin_cases i <;> rfl
      · rfl
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Equiv.Perm.coe_one, id_eq] at hx
      obtain ⟨i, k⟩ := x
      simp only at hx ⊢
      obtain ⟨h1, h2⟩ := hx
      subst h2
      ext
      · simp only; fin_cases i <;> rfl
      · rfl




noncomputable def lcellS (Gp Gq ua ub wa wb : ℝ) (hD : ua * wb - ub * wa ≠ 0) (hu : ua ^ 2 + ua * ub + ub ^ 2 = 4)
    (hw : wa ^ 2 + wa * wb + wb ^ 2 = 1) (huw : ua * wa + (ua * wb + ub * wa) / 2 + ub * wb = -1) : CongruentRegionDissection 2 :=
  cellS (Gp + Gq / 2) (Gq * iT) (ua + ub / 2) (ub * iT) (wa + wb / 2) (wb * iT) (hDlat hD)
    (by linear_combination hu + ub ^ 2 * iT_sq) (by linear_combination hw + wb ^ 2 * iT_sq)
    (by linear_combination huw + (ub * wb) * iT_sq)

theorem lcellS_regular {Gp Gq ua ub wa wb : ℝ} (hD : ua * wb - ub * wa ≠ 0) (hu : ua ^ 2 + ua * ub + ub ^ 2 = 4)
    (hw : wa ^ 2 + wa * wb + wb ^ 2 = 1) (huw : ua * wa + (ua * wb + ub * wa) / 2 + ub * wb = -1) :
    RegularPQ (lcellS Gp Gq ua ub wa wb hD hu hw huw) := cellS_regular _ _ _ _

theorem lcellS_region {Gp Gq ua ub wa wb : ℝ} (hD : ua * wb - ub * wa ≠ 0) (hu : ua ^ 2 + ua * ub + ub ^ 2 = 4)
    (hw : wa ^ 2 + wa * wb + wb ^ 2 = 1) (huw : ua * wa + (ua * wb + ub * wa) / 2 + ub * wb = -1) :
    (lcellS Gp Gq ua ub wa wb hD hu hw huw).region = Par (Gp + Gq / 2) (Gq * iT) (ua + ub / 2) (ub * iT) (wa + wb / 2) (wb * iT) := rfl

theorem lcellS_model {Gp Gq ua ub wa wb : ℝ} (hD : ua * wb - ub * wa ≠ 0) (hu : ua ^ 2 + ua * ub + ub ^ 2 = 4)
    (hw : wa ^ 2 + wa * wb + wb ^ 2 = 1) (huw : ua * wa + (ua * wb + ub * wa) / 2 + ub * wb = -1) :
    (lcellS Gp Gq ua ub wa wb hD hu hw huw).model = sT.C.model := rfl

noncomputable def sC1 := lcellS (-1) 3 0 (-2) (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
noncomputable def sC2 := lcellS 0 2 0 (-2) (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
noncomputable def sA1 := lcellS 0 1 2 0 0 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
noncomputable def sA2 := lcellS 0 2 2 0 0 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
noncomputable def sB1 := lcellS 1 3 (-2) 0 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
noncomputable def sB2 := lcellS 0 4 (-2) 0 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem sC1_iff (p q : ℝ) : Phi p q ∈ sC1.region ↔ -2 ≤ p ∧ p ≤ -1 ∧ 0 ≤ p + q ∧ p + q ≤ 2 := by
  show Phi p q ∈ Par _ _ _ _ _ _ ↔ _
  rw [par_lat]
  constructor
  · rintro ⟨l, m, hl, hl1, hm, hm1, h0, h1⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨a, b, c, d⟩
    exact ⟨(2 - p - q) / 2, 1 - (p + 2), by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem sC2_iff (p q : ℝ) : Phi p q ∈ sC2.region ↔ -1 ≤ p ∧ p ≤ 0 ∧ 0 ≤ p + q ∧ p + q ≤ 2 := by
  show Phi p q ∈ Par _ _ _ _ _ _ ↔ _
  rw [par_lat]
  constructor
  · rintro ⟨l, m, hl, hl1, hm, hm1, h0, h1⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨a, b, c, d⟩
    exact ⟨(2 - p - q) / 2, 1 - (p + 1), by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem sA1_iff (p q : ℝ) : Phi p q ∈ sA1.region ↔ 0 ≤ p ∧ p ≤ 2 ∧ 0 ≤ q ∧ q ≤ 1 := by
  show Phi p q ∈ Par _ _ _ _ _ _ ↔ _
  rw [par_lat]
  constructor
  · rintro ⟨l, m, hl, hl1, hm, hm1, h0, h1⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨a, b, c, d⟩
    exact ⟨p / 2, 1 - q, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem sA2_iff (p q : ℝ) : Phi p q ∈ sA2.region ↔ 0 ≤ p ∧ p ≤ 2 ∧ 1 ≤ q ∧ q ≤ 2 := by
  show Phi p q ∈ Par _ _ _ _ _ _ ↔ _
  rw [par_lat]
  constructor
  · rintro ⟨l, m, hl, hl1, hm, hm1, h0, h1⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨a, b, c, d⟩
    exact ⟨p / 2, 1 - (q - 1), by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem sB1_iff (p q : ℝ) : Phi p q ∈ sB1.region ↔ 2 ≤ q ∧ q ≤ 3 ∧ 2 ≤ p + q ∧ p + q ≤ 4 := by
  show Phi p q ∈ Par _ _ _ _ _ _ ↔ _
  rw [par_lat]
  constructor
  · rintro ⟨l, m, hl, hl1, hm, hm1, h0, h1⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨a, b, c, d⟩
    exact ⟨(4 - p - q) / 2, 1 - (q - 2), by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem sB2_iff (p q : ℝ) : Phi p q ∈ sB2.region ↔ 3 ≤ q ∧ q ≤ 4 ∧ 2 ≤ p + q ∧ p + q ≤ 4 := by
  show Phi p q ∈ Par _ _ _ _ _ _ ↔ _
  rw [par_lat]
  constructor
  · rintro ⟨l, m, hl, hl1, hm, hm1, h0, h1⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨a, b, c, d⟩
    exact ⟨(4 - p - q) / 2, 1 - (q - 3), by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem sC1C2 : Disjoint sC1.region (interior sC2.region) :=
  disj_p (-1) (fun p q h => by have := ((sC1_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2]) (fun p q h => by have := ((sC2_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2])
theorem sC1A1 : Disjoint sC1.region (interior sA1.region) :=
  disj_p 0 (fun p q h => by have := ((sC1_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2]) (fun p q h => by have := ((sA1_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2])
theorem sC1A2 : Disjoint sC1.region (interior sA2.region) :=
  disj_p 0 (fun p q h => by have := ((sC1_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2]) (fun p q h => by have := ((sA2_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2])
theorem sC1B1 : Disjoint sC1.region (interior sB1.region) :=
  disj_pq 2 (fun p q h => by have := ((sC1_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2]) (fun p q h => by have := ((sB1_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2])
theorem sC1B2 : Disjoint sC1.region (interior sB2.region) :=
  disj_pq 2 (fun p q h => by have := ((sC1_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2]) (fun p q h => by have := ((sB2_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2])
theorem sC2A1 : Disjoint sC2.region (interior sA1.region) :=
  disj_p 0 (fun p q h => by have := ((sC2_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2]) (fun p q h => by have := ((sA1_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2])
theorem sC2A2 : Disjoint sC2.region (interior sA2.region) :=
  disj_p 0 (fun p q h => by have := ((sC2_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2]) (fun p q h => by have := ((sA2_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2])
theorem sC2B1 : Disjoint sC2.region (interior sB1.region) :=
  disj_pq 2 (fun p q h => by have := ((sC2_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2]) (fun p q h => by have := ((sB1_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2])
theorem sC2B2 : Disjoint sC2.region (interior sB2.region) :=
  disj_pq 2 (fun p q h => by have := ((sC2_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2]) (fun p q h => by have := ((sB2_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2])
theorem sA1A2 : Disjoint sA1.region (interior sA2.region) :=
  disj_q 1 (fun p q h => by have := ((sA1_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2]) (fun p q h => by have := ((sA2_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2])
theorem sA1B1 : Disjoint sA1.region (interior sB1.region) :=
  disj_q 2 (fun p q h => by have := ((sA1_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2]) (fun p q h => by have := ((sB1_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2])
theorem sA1B2 : Disjoint sA1.region (interior sB2.region) :=
  disj_q 2 (fun p q h => by have := ((sA1_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2]) (fun p q h => by have := ((sB2_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2])
theorem sA2B1 : Disjoint sA2.region (interior sB1.region) :=
  disj_q 2 (fun p q h => by have := ((sA2_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2]) (fun p q h => by have := ((sB1_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2])
theorem sA2B2 : Disjoint sA2.region (interior sB2.region) :=
  disj_q 2 (fun p q h => by have := ((sA2_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2]) (fun p q h => by have := ((sB2_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2])
theorem sB1B2 : Disjoint sB1.region (interior sB2.region) :=
  disj_q 3 (fun p q h => by have := ((sB1_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2]) (fun p q h => by have := ((sB2_iff p q).mp h); linarith [this.1, this.2.1, this.2.2.1, this.2.2.2])

noncomputable def sU1 : CongruentRegionDissection (2 + 2) :=
  unionCongruentRegion sC1 sC2 rfl (disj_int sC1C2)
noncomputable def sU2 : CongruentRegionDissection (2 + 2 + 2) :=
  unionCongruentRegion sU1 sA1 rfl (disj_int (disj_union sC1A1 sC2A1))
noncomputable def sU3 : CongruentRegionDissection (2 + 2 + 2 + 2) :=
  unionCongruentRegion sU2 sA2 rfl (disj_int (disj_union (disj_union sC1A2 sC2A2) sA1A2))
noncomputable def sU4 : CongruentRegionDissection (2 + 2 + 2 + 2 + 2) :=
  unionCongruentRegion sU3 sB1 rfl (disj_int (disj_union (disj_union (disj_union sC1B1 sC2B1) sA1B1) sA2B1))
noncomputable def shexC : CongruentRegionDissection (2 + 2 + 2 + 2 + 2 + 2) :=
  unionCongruentRegion sU4 sB2 rfl (disj_int (disj_union (disj_union (disj_union (disj_union sC1B2 sC2B2) sA1B2) sA2B2) sB1B2))

theorem shexC_region : shexC.region = sC1.region ∪ sC2.region ∪ sA1.region ∪ sA2.region ∪ sB1.region ∪ sB2.region := rfl

theorem shexC_regular : RegularPQ shexC :=
  regular_union _ _ _ _ (regular_union _ _ _ _ (regular_union _ _ _ _ (regular_union _ _ _ _ (regular_union _ _ _ _ (lcellS_regular _ _ _ _) (lcellS_regular _ _ _ _)) (lcellS_regular _ _ _ _)) (lcellS_regular _ _ _ _)) (lcellS_regular _ _ _ _)) (lcellS_regular _ _ _ _)

theorem shexC_model : shexC.model = sT.C.model := rfl

theorem shexC_region_eq : shexC.region = rhexPoly.carrier := by
  rw [shexC_region]
  ext x
  obtain ⟨p, q, rfl⟩ := exists_lat x
  simp only [Set.mem_union]
  rw [sC1_iff, sC2_iff, sA1_iff, sA2_iff, sB1_iff, sB2_iff, rhex_iff]
  constructor
  · rintro (((((h | h) | h) | h) | h) | h) <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [h.1, h.2.1, h.2.2.1, h.2.2.2]
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    by_cases hB : 2 ≤ q ∧ 2 ≤ p + q
    · obtain ⟨hq2, hs2⟩ := hB
      by_cases hp : p ≤ 0
      · by_cases hs : p + q ≤ 2
        · have hp2 : p ≤ 0 := hp
          by_cases hp1 : p ≤ -1
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨h5, hp1, h6, hs⟩))))
          · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, hp, h6, hs⟩))))
        · by_cases hq3 : q ≤ 3
          · exact Or.inl (Or.inr ⟨hq2, hq3, hs2, h3⟩)
          · exact Or.inr ⟨by linarith, h4, hs2, h3⟩
      · by_cases hq3 : q ≤ 3
        · exact Or.inl (Or.inr ⟨hq2, hq3, hs2, h3⟩)
        · exact Or.inr ⟨by linarith, h4, hs2, h3⟩
    · by_cases hp : p ≤ 0
      · by_cases hp1 : p ≤ -1
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨h5, hp1, h6, by by_contra hc; exact hB ⟨by linarith, by linarith⟩⟩))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, hp, h6, by by_contra hc; exact hB ⟨by linarith, by linarith⟩⟩))))
      · have hq2 : q ≤ 2 := by by_contra hc; exact hB ⟨by linarith, by linarith⟩
        by_cases hq1 : q ≤ 1
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, h2, h1, hq1⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨by linarith, h2, by linarith, hq2⟩))


noncomputable def sT7 : PolyTiling (2 + 2 + 2 + 2 + 2 + 2) 6 where
  C := shexC
  P := rhexPoly
  region_eq := shexC_region_eq

theorem sT_slen0 : slen sT.C 0 = 1 := by
  show dist (mkPt (-1 / 2) iT) (mkPt 0 0) = 1
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, mkPt, iT]
  rw [abs_of_nonneg (Real.sqrt_nonneg 3), div_pow, sqrt3_sq']; norm_num

theorem sT_slen1 : slen sT.C 1 = 2 := by
  show dist (mkPt 0 0) (mkPt 2 0) = 2
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, mkPt]

theorem sT_slen2 : slen sT.C 2 = Real.sqrt 7 := by
  show dist (mkPt 2 0) (mkPt (-1 / 2) iT) = Real.sqrt 7
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, mkPt, iT]
  congr 1
  rw [Real.dist_eq, sq_abs, abs_of_nonneg (Real.sqrt_nonneg 3), div_pow, sqrt3_sq']
  norm_num

theorem sT_comm : Comm (slen sT.C 0) (slen sT.C 1) := by
  rw [sT_slen0, sT_slen1]
  exact ⟨2, 1, by norm_num, one_pos, by norm_num⟩

theorem sT_notComm : ¬ Comm (slen sT.C 0) (slen sT.C 2) := by
  rw [sT_slen0, sT_slen2]
  rintro ⟨p, q, hp, hq, e⟩
  have h7 : Irrational (Real.sqrt 7) := by exact_mod_cast Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 7)
  apply h7
  refine ⟨(p : ℚ) / q, ?_⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  push_cast
  field_simp
  linarith

theorem sT_gamma : angleAt sT.C.model 2 = 2 * Real.pi / 3 := by
  show EuclideanGeometry.angle (mkPt 2 0) (mkPt 0 0) (mkPt (-1 / 2) iT) = 2 * Real.pi / 3
  unfold EuclideanGeometry.angle
  simp only [vsub_eq_sub]
  have hn : ‖mkPt (-1 / 2) iT - mkPt 0 0‖ = 1 := by
    rw [← dist_eq_norm]
    have := sT_slen0
    unfold slen at this
    exact this
  have hn1 : ‖mkPt 2 0 - mkPt 0 0‖ = 2 := by
    rw [← dist_eq_norm]
    have := sT_slen1
    unfold slen at this
    rw [dist_comm]; exact this
  have hin : inner ℝ (mkPt 2 0 - mkPt 0 0) (mkPt (-1 / 2) iT - mkPt 0 0) = -1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mkPt]
  unfold InnerProductGeometry.angle
  rw [hin, hn, hn1]
  have : (-1 : ℝ) / (2 * 1) = Real.cos (2 * Real.pi / 3) := by
    have e : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [e, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  rw [this, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

theorem sT_cos_alpha_sq : Real.cos (angleAt sT.C.model 0) ^ 2 = 25 / 28 := by
  have hh := iT_sq
  show Real.cos (EuclideanGeometry.angle (mkPt (-1 / 2) iT) (mkPt 2 0) (mkPt 0 0)) ^ 2 = 25 / 28
  unfold EuclideanGeometry.angle
  simp only [vsub_eq_sub]
  have e1 : ‖mkPt (-1 / 2) iT - mkPt 2 0‖ ^ 2 = 7 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two, mkPt]
    nlinarith
  have e2 : ‖mkPt 0 0 - mkPt 2 0‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two, mkPt]
    norm_num
  have hin : inner ℝ (mkPt (-1 / 2) iT - mkPt 2 0) (mkPt 0 0 - mkPt 2 0) = 5 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mkPt]
    norm_num
  rw [InnerProductGeometry.cos_angle, div_pow, mul_pow, e1, e2, hin]
  norm_num

theorem sT_alpha_irr : ¬ ∃ r : ℚ, angleAt sT.C.model 0 = (r : ℝ) * Real.pi := by
  rintro ⟨r, hr⟩
  have h2 := niven (θ := 2 * angleAt sT.C.model 0) ⟨2 * r, by rw [hr]; push_cast; ring⟩
    ⟨11 / 14, by rw [Real.cos_two_mul, sT_cos_alpha_sq]; norm_num⟩
  rw [Real.cos_two_mul, sT_cos_alpha_sq] at h2
  norm_num at h2

/-- **The 12-tile tiling of the regular hexagon of side 2 by the tile (1, 2, sqrt 7), gamma = 2pi/3, alpha irrational: a ~ b, c NOT ~ a, M = 6.** -/
theorem hex_L7_counterexample :
    ∃ (N : ℕ) (T : PolyTiling N 6), RegularPQ T.C ∧ angleAt T.C.model 2 = 2 * Real.pi / 3 ∧
      (¬ ∃ r : ℚ, angleAt T.C.model 0 = (r : ℝ) * Real.pi) ∧
      Comm (slen T.C 0) (slen T.C 1) ∧ ¬ Comm (slen T.C 0) (slen T.C 2) ∧ Concl6 T.C T.P :=
  ⟨_, sT7, shexC_regular, sT_gamma, sT_alpha_irr, sT_comm, sT_notComm, by
    rcases bz_L7_polygon_sides sT7 shexC_regular sT_gamma sT_alpha_irr with h | h | h
    · exact absurd h.1.1 (by norm_num)
    · exact absurd h.2 sT_notComm
    · exact h⟩

end Erdos634.Draft.LaczFormal.RG

#print axioms Erdos634.Draft.LaczFormal.RG.hex_L7_counterexample
