import Mathlib
import Erdos634.Draft.BRPFW4PGoodRow
import Erdos634.Draft.BRPFW4Sector4
import Erdos634.Draft.BRPFW4Vertex
import Erdos634.Draft.ThmDWall

/-!
# BRPF W4, session S3: PGood at a frontier non-vertex P (corner start)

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

theorem PGood_of_frontierG (C : CtxBase D e f α β γ L ax ay ε x) {η : ℝ} (hη : 0 < η)
    (hPf : lpG (e : ℝ) (f : ℝ) ε x 0 η ∈ frontier D.target.carrier)
    (hPnv : lpG (e : ℝ) (f : ℝ) ε x 0 η ∉ Set.range D.target.pts)
    (hside : (ε = 1 ∧ gA ax ay (lpG (e : ℝ) (f : ℝ) ε x 0 η) = 0) ∨
      (ε = -1 ∧ gB L ax ay (lpG (e : ℝ) (f : ℝ) ε x 0 η) = 0))
    (hint : openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 η) (lpG (e : ℝ) (f : ℝ) ε x η 0) ⊆
      interior D.target.carrier) :
    PGood D (e : ℝ) (f : ℝ) ε x α β η := by
  have S := C.S
  have hε := C.e2
  have hu := S.e0
  have huv := S.hef'
  have hβpos : 0 < β := by
    have h := Erdos634.MarchFlank.cornerAngle_pos D.model 1
    have ed : cornerAngle (D.model.pts (1 + 1)) (D.model.pts 1) (D.model.pts (1 + 2)) = β := S.hM.hβ'
    rw [ed] at h; exact h
  refine ⟨D.target.isCompact.isClosed.frontier_subset hPf, ?_, ?_, ?_, ?_⟩
  · intro tW tE hne _ _ a a' hW hE
    exact pinfanB_ang D S.hA.hrel S.hA.hirr S.hA.hα S.hA.hβ S.hM.hα' S.hM.hβ' (S.hM.hγ'.trans S.hA.hγdef) hPf hPnv
      tW tE hne a a' hW hE
  · exact ⟨Finset.univ, Erdos634.PinPlumbing.pin_angle_sum D.toDissection hPf hPnv, fun τ _ _ => Finset.mem_univ τ⟩
  · refine ⟨1, one_pos, fun Q i k => ?_⟩
    have hout : ∀ y ∈ openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x (-1) η) (lpG (e : ℝ) (f : ℝ) ε x 0 η),
        y ∉ D.target.carrier := by
      intro y hy
      rw [openSegment_eq_image_lineMap] at hy
      obtain ⟨τ, ⟨h0, h1⟩, rfl⟩ := hy
      rw [lineMap_lpG]
      have := west_outsideG S C.hε hside (δ := 1 - τ) (by linarith)
      rwa [show lpG (e : ℝ) (f : ℝ) ε x (-1 + τ * (0 - -1)) (η + τ * (η - η))
        = lpG (e : ℝ) (f : ℝ) ε x (0 - (1 - τ)) η from lpG_congr (by ring) (by ring)]
    exact not_straddles_of_outside D.toDissection hout i k
  · have hηR : η ≠ 0 := hη.ne'
    have hPQ : lpG (e : ℝ) (f : ℝ) ε x η 0 ≠ lpG (e : ℝ) (f : ℝ) ε x 0 η :=
      (lpG_ne_eta hu huv hηR).symm
    set P := lpG (e : ℝ) (f : ℝ) ε x 0 η with hPdef
    set Q := lpG (e : ℝ) (f : ℝ) ε x η 0 with hQdef
    have hGP : GSG (e : ℝ) (f : ℝ) ε P = GSG (e : ℝ) (f : ℝ) ε Q := by
      rw [hPdef, hQdef, GSG_lp hε, GSG_lp hε]; congr 1; congr 1; ring
    refine ⟨AffineMap.lineMap Q P (2 : ℝ), ?_, ?_, ?_⟩
    · rw [Erdos634.Draft.ThmDRun.lineMap_lin, hGP]; ring
    · rw [openSegment_eq_image_lineMap]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
      module
    · intro i k
      have hout := out_beyond_frontier D.target.convex hPQ (by rw [openSegment_symm]; exact hint) hPf.2
      exact not_straddles_of_outside D.toDissection
        (fun y hy => hout y (by rw [openSegment_symm]; exact hy)) i k


end Erdos634.Draft.BRPFW4
