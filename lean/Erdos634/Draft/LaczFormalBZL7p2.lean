-- Draft/LaczFormalBZL7p2.lean -- Case O of the Beeson-Zhang L7 polygon problem, UNCONDITIONAL: the named input `hshoe` of
-- `caseO_impossible` is discharged.  `shoelace_of_polyTiling`: for a `PolyTiling T` whose model tile is `TwoPiThreeData alpha a b c`,
-- sum_{j<k} cross2 (e_j) (e_k) = N a b sqrt 3 / 2  (shoelace/fan area of the polygon = N * tile area a b sin(2 pi/3) / 2).
-- `caseO_impossible_unc` is `caseO_impossible` with no `hshoe`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Thm 2.1), Beeson-Zhang (arXiv 2604.01314).
import Erdos634.Draft.LaczFormalBZL7o12
import Erdos634.Draft.LaczFormalBZL7p1

set_option maxHeartbeats 800000

open scoped Classical Fin.NatCast
open MeasureTheory Erdos634.Geometry Erdos634.AreaDet Erdos634.RegionDissection Erdos634.TilePlacement Erdos634.CongruentArea
open Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21
open Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal.CaseO

/-- `|det T| = (opposite of g+1) (opposite of g+2) sin (angle at g)`, any vertex `g`. -/
theorem abs_detTri_vertex_g (T : Tri) (g : Fin 3) :
    |detTri T| = sideOpp T (g + 1) * sideOpp T (g + 2) * Real.sin (angleAt T g) := by
  have hab := abs_detTri_ab T
  have l1 := Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 1
  have l2 := Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 2
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (2 : Fin 3) + 1 = 0 := rfl
  rw [e1] at l1
  rw [e2] at l2
  fin_cases g
  · show |detTri T| = sideOpp T 1 * sideOpp T 2 * Real.sin (angleAt T 0)
    rw [hab]
    calc sideOpp T 0 * sideOpp T 1 * Real.sin (angleAt T 2)
        = sideOpp T 1 * (Real.sin (angleAt T 2) * sideOpp T 0) := by ring
      _ = sideOpp T 1 * (Real.sin (angleAt T 0) * sideOpp T 2) := by rw [l2]
      _ = _ := by ring
  · show |detTri T| = sideOpp T 2 * sideOpp T 0 * Real.sin (angleAt T 1)
    rw [hab]
    calc sideOpp T 0 * sideOpp T 1 * Real.sin (angleAt T 2)
        = sideOpp T 0 * (Real.sin (angleAt T 2) * sideOpp T 1) := by ring
      _ = sideOpp T 0 * (Real.sin (angleAt T 1) * sideOpp T 2) := by rw [l1]
      _ = _ := by ring
  · show |detTri T| = sideOpp T 0 * sideOpp T 1 * Real.sin (angleAt T 2)
    exact hab

theorem perm3_cases : ∀ σ : Equiv.Perm (Fin 3),
    (σ 2 + 1 = σ 0 ∧ σ 2 + 2 = σ 1) ∨ (σ 2 + 1 = σ 1 ∧ σ 2 + 2 = σ 0) := by decide

theorem model_area_twoPiThree (T : Tri) {α a b c : ℝ} (h : T.TwoPiThreeData α a b c) :
    volume T.carrier = ENNReal.ofReal (a * b * Real.sqrt 3 / 4) := by
  obtain ⟨σ, h0, ha, h1, hb, h2, hc⟩ := h
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
  have hang : angleAt T (σ 2) = 2 * Real.pi / 3 := h2
  rw [volume_tri_eq, abs_detTri_vertex_g T (σ 2), hang, hs]
  have ha' : sideOpp T (σ 0) = a := ha
  have hb' : sideOpp T (σ 1) = b := hb
  rcases perm3_cases σ with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [e1, e2, ha', hb']; congr 1; ring
  · rw [e1, e2, ha', hb']; congr 1; ring

variable {N M : ℕ} [NeZero M]

theorem shoelace_of_polyTiling (T : PolyTiling N M) {α a b c : ℝ} (h : T.C.model.TwoPiThreeData α a b c) :
    ∑ j : Fin M, ∑ k : Fin M, (if j < k then cross2 (T.P.e j) (T.P.e k) else 0)
      = (N : ℝ) * a * b * Real.sqrt 3 / 2 := by
  have hM := T.P.three_le
  have h1 := volume_carrier_shoelace T.P hM
  rw [← T.region_eq] at h1
  have h2 : volume T.C.region = (N : ENNReal) * ENNReal.ofReal (a * b * Real.sqrt 3 / 4) := by
    rw [volume_region_eq T.C.toRegionDissection]
    have : ∀ i : Fin N, volume (T.C.tile i).carrier = ENNReal.ofReal (a * b * Real.sqrt 3 / 4) := fun i => by
      rw [volume_congruent (T.C.tiles_congruent i)]; exact model_area_twoPiThree _ h
    rw [Finset.sum_congr rfl (fun i _ => this i)]
    simp
  rw [h2] at h1
  have hnn : 0 ≤ (∑ j : Fin M, ∑ k : Fin M, (if j < k then cross2 (T.P.e j) (T.P.e k) else 0)) / 2 := by
    rw [shoelace_eq_fan T.P hM]
    refine div_nonneg (Finset.sum_nonneg fun i hi => ?_) (by norm_num)
    have := Finset.mem_range.1 hi
    exact (fan_cross_succ T.P (k := i + 1) (by omega) (by omega)).le
  have habn : 0 ≤ a * b * Real.sqrt 3 / 4 := by
    obtain ⟨-, -, -, ha, -, hb⟩ : True ∧ True ∧ True ∧ 0 ≤ a ∧ True ∧ 0 ≤ b := by
      obtain ⟨σ, h0, ha, h1, hb, h2, hc⟩ := h
      exact ⟨trivial, trivial, trivial, ha ▸ (T.C.model.oppLen_pos (σ 0)).le, trivial, hb ▸ (T.C.model.oppLen_pos (σ 1)).le⟩
    positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (Nat.cast_nonneg _) habn) hnn] at h1
  linarith

/-- NAMING NOTE: despite the name this does NOT prove `False`; it proves the dichotomy "angles are d*alpha+e*pi/3 with ALL d even" (Case E), i.e. Case O (some d odd) is excluded. Non-vacuity of the Case O hypotheses is open (it is the same question as Case E). -/
theorem caseO_impossible_unc (T : PolyTiling N M) {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.C.model.TwoPiThreeData α a b c) (hn : NoGammaCorner T.C T.P) (hac : ¬ Comm a c) :
    ∃ dF eF : Fin M → ℤ, (∀ i, T.P.angle i = dF i * α + eF i * (Real.pi / 3)) ∧ ∀ i, Even (dF i) :=
  caseO_impossible T hα h hn hac (shoelace_of_polyTiling T h)

#print axioms Erdos634.Draft.LaczFormal.CaseO.caseO_impossible_unc

end Erdos634.Draft.LaczFormal.CaseO
