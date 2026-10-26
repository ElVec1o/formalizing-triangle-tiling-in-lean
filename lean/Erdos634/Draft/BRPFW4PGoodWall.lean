import Mathlib
import Erdos634.Draft.BRPFW4PGoodCorner
import Erdos634.Draft.BRPFW4Wall
import Erdos634.Draft.BRPFW4Vertex
import Erdos634.Draft.ThmDWallFan
import Erdos634.Draft.ThmDWallEdge

/-!
# BRPF W4, session S3: PGood at a wall point (PGood_of_west)

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (Lemmas 32, 33), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt.
Script port of `_tmp.lean` (gamma = 2alpha tile) to the paper's tile (lattice `lpG`, frame `CtxBase`, fan layer `BRPFW4Fan`).
-/

open scoped Classical
open Metric
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MarchKillsFan Erdos634.MarchSlots
  Erdos634.MarchInduction Erdos634.RunPartition Erdos634.TilePlacement Erdos634.Draft.SideRun Set
  Erdos634.Draft.ThmDHalf Erdos634.Draft.SideRunG Erdos634.Draft.APrimeSeat1 Erdos634.Draft.ThmDRowFar

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay ε x : ℝ}

theorem cross_rayG {e f ε x : ℝ} (hε : ε ^ 2 = 1) (ξ η : ℝ) (y : Plane) :
    cross (lpG e f ε x ξ (η + 1) - lpG e f ε x ξ η) y = (-ε) * FXG e f ε y := by
  unfold FXG lpG
  rw [lin_apply]
  simp only [cross, PiLp.sub_apply, mkPt_zero, mkPt_one]
  linear_combination (hhG e f * y 0) * hε

theorem PGood_of_westG (C : CtxBase D e f α β γ L ax ay ε x) {η : ℝ} (hη : 0 < η)
    (hPint : lpG (e : ℝ) (f : ℝ) ε x 0 η ∈ interior D.target.carrier)
    (hW : Erdos634.Draft.ThmDRun.WestCover D.toDissection (FXG (e : ℝ) (f : ℝ) ε) (lpG (e : ℝ) (f : ℝ) ε x 0 η)) :
    PGood D (e : ℝ) (f : ℝ) ε x α β η := by
  have S := C.S
  have hε := C.e2
  have hu := S.e0
  have huv := S.hef'
  have hβpos : 0 < β := by
    have h := Erdos634.MarchFlank.cornerAngle_pos D.model 1
    have ed : cornerAngle (D.model.pts (1 + 1)) (D.model.pts 1) (D.model.pts (1 + 2)) = β := S.hM.hβ'
    rw [ed] at h; exact h
  set P := lpG (e : ℝ) (f : ℝ) ε x 0 η with hPdef
  set Q := lpG (e : ℝ) (f : ℝ) ε x η 0 with hQdef
  -- the cross vector
  set uvec : Plane := (-ε) • (lpG (e : ℝ) (f : ℝ) ε x 0 (0 + 1) - lpG (e : ℝ) (f : ℝ) ε x 0 0) with huvec
  have hcross : ∀ y, cross uvec y = 1 * FXG (e : ℝ) (f : ℝ) ε y := by
    intro y
    rw [huvec, cross_smul_left', cross_rayG hε, one_mul]
    linear_combination (FXG (e : ℝ) (f : ℝ) ε y) * hε
  have hu0 : uvec ≠ 0 := by
    intro h0
    refine FXG_ne hu huv hε (LinearMap.ext fun y => ?_)
    have := hcross y
    rw [h0] at this
    have h1 : cross (0 : Plane) y = 0 := by simp [cross]
    rw [h1] at this
    simpa using this.symm
  have hκ : (0 : ℝ) < 1 := one_pos
  have hFP : ∀ y, FXG (e : ℝ) (f : ℝ) ε y = FXG (e : ℝ) (f : ℝ) ε y := fun _ => rfl
  have hPQ : P ≠ Q := lpG_ne_eta hu huv hη.ne'
  have hGP : GSG (e : ℝ) (f : ℝ) ε P = GSG (e : ℝ) (f : ℝ) ε Q := by
    rw [hPdef, hQdef, GSG_lp hε, GSG_lp hε]; congr 1; congr 1; ring
  have hFXP : FXG (e : ℝ) (f : ℝ) ε P = lvG (e : ℝ) (f : ℝ) ε x 0 := by rw [hPdef, FXG_lp hε]
  have hFXQ : FXG (e : ℝ) (f : ℝ) ε Q = lvG (e : ℝ) (f : ℝ) ε x η := by rw [hQdef, FXG_lp hε]
  have hlv : lvG (e : ℝ) (f : ℝ) ε x 0 < lvG (e : ℝ) (f : ℝ) ε x η := lvG_lt hu huv hη
  obtain ⟨δ, hδ, hcl⟩ := hW.no_straddle
  have hPmem : P ∈ D.target.carrier := interior_subset hPint
  have hc : 0 < (f : ℝ) ^ 2 := pow_pos (hu.trans huv) 2
  have hu' : (e : ℝ) ≠ 0 := hu.ne'
  have hv0 : (f : ℝ) ≠ 0 := (hu.trans huv).ne'
  refine ⟨hPmem, ?_, ?_, ?_, ?_⟩
  · intro tW tE hne hvW hvE a a' hWa hEa
    obtain ⟨kW, hkW⟩ := hvW
    obtain ⟨kE, hkE⟩ := hvE
    exact pinfan_wallB D S.hA.hrel S.hA.hirr S.hA.hα S.hA.hβ S.hM.hα' S.hM.hβ' (S.hM.hγ'.trans S.hA.hγdef) hκ hu0 hcross
      hPint hW tW tE hne (fun i => hW.east_vertex hkW i) (fun i => hW.east_vertex hkE i) a a' hWa hEa
  · obtain ⟨S', hsum, hmem⟩ := Erdos634.Draft.ThmDRun.wall_east_sum D hκ hu0 hcross hPint hW
    exact ⟨S', hsum, fun τ k hk => hmem τ (fun i => hW.east_vertex hk i)⟩
  · set s0 : ℝ := min 1 (δ / (2 * ((f : ℝ) ^ 2))) with hs0
    have hs0pos : 0 < s0 := lt_min one_pos (div_pos hδ (by have := hu.trans huv; positivity))
    have hs0le : s0 ≤ δ / (2 * ((f : ℝ) ^ 2)) := min_le_right _ _
    refine ⟨s0, hs0pos, fun Q' i k => hcl _ Q' ?_ ?_ i k⟩
    · rw [hPdef, dist_rowG (a := -s0) (b := 0) hu huv hε (by linarith)]
      have h1 : s0 * ((f : ℝ) ^ 2) ≤ δ / 2 := by
        have := mul_le_mul_of_nonneg_right hs0le hc.le
        have ed : δ / (2 * ((f : ℝ) ^ 2)) * ((f : ℝ) ^ 2) = δ / 2 := by field_simp
        linarith
      linarith
    · rw [hPdef, FXG_lp hε, FXG_lp hε]
      exact lvG_lt hu huv (by linarith)
  · have hd0pos : 0 < dist P Q := dist_pos.mpr hPQ
    set s : ℝ := min 1 (δ / (2 * dist P Q)) with hs
    have hspos : 0 < s := lt_min one_pos (div_pos hδ (by have := hu.trans huv; positivity))
    have hsle : s ≤ δ / (2 * dist P Q) := min_le_right _ _
    refine ⟨AffineMap.lineMap P Q (-s), ?_, ?_, fun i k => hcl _ Q ?_ ?_ i k⟩
    · rw [Erdos634.Draft.ThmDRun.lineMap_lin, ← hGP]; ring
    · rw [openSegment_eq_image_lineMap]
      refine ⟨s / (1 + s), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_lt_one (by positivity)]; linarith
      · ext i
        simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
          PiLp.sub_apply, smul_eq_mul]
        field_simp
        ring
    · rw [dist_lineMap_left, Real.norm_eq_abs, abs_neg, abs_of_pos hspos]
      have := mul_le_mul_of_nonneg_right hsle hd0pos.le
      have ed : δ / (2 * dist P Q) * dist P Q = δ / 2 := by field_simp
      linarith
    · rw [Erdos634.Draft.ThmDRun.lineMap_lin, hFXP, hFXQ]
      nlinarith


end Erdos634.Draft.BRPFW4
