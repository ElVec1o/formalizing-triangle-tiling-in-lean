import Mathlib
import Erdos634.Draft.BRPFW4Sector3
import Erdos634.Draft.BRPFW4Trap
import Erdos634.Draft.BRPFW4Vertex
import Erdos634.Draft.BRPFW4Sector1

/-!
# BRPF W4, session S3: the alpha tile at a point P of a side line: Delta or a b edge east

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
  Erdos634.Draft.ThmDHalf Erdos634.Draft.SideRunG Erdos634.Draft.APrimeSeat1

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay ε x : ℝ}

/-- **From an `α`-tile with an edge on the row to `Δ` or a `b`-edge east.** -/
theorem row_alpha_tileG (C : CtxBase D e f α β γ L ax ay ε x) {ξ η t0 : ℝ} {ed1 : Fin N} {k m : Fin 3}
    (hkm : k ≠ m) (hk : (D.tile ed1).pts k = lpG (e : ℝ) (f : ℝ) ε x ξ η) (ht0 : 0 < t0)
    (hm : (D.tile ed1).pts m = lpG (e : ℝ) (f : ℝ) ε x (ξ + t0) η)
    (hle : ∀ i, GHG (f : ℝ) ((D.tile ed1).pts i) ≤ -((f : ℝ) ^ 2 * hhG (e : ℝ) (f : ℝ) * η))
    (hαk : (D.tile ed1).localAngle (lpG (e : ℝ) (f : ℝ) ε x ξ η) = α) :
    UTG D (e : ℝ) (f : ℝ) ε x ξ η ∨ BEastG D (e : ℝ) (f : ℝ) ε x α ξ η := by
  have S := C.S
  have hε := C.e2
  have hu := S.e0
  have huv := S.hef'
  obtain ⟨j₃, hjk, hjm⟩ := fin3_third k m hkm
  have hkj : k ≠ j₃ := Ne.symm hjk
  have hmj : m ≠ j₃ := Ne.symm hjm
  have hang := angle_at_vertexG D S.tile S.hM ed1 hkm hkj hmj
  have hαk' : (D.tile ed1).localAngle ((D.tile ed1).pts k) = α := by rw [hk]; exact hαk
  have hdd : dist ((D.tile ed1).pts k) ((D.tile ed1).pts m) = t0 * ((f : ℝ) ^ 2) := by
    rw [hk, hm, dist_rowG (a := ξ) (b := ξ + t0) hu huv hε (by linarith)]
    ring
  have hαβ := alpha_ne_beta S
  have hαγ := alpha_ne_gamma S
  have hc' : (0 : ℝ) < (f : ℝ) ^ 2 := pow_pos (hu.trans huv) 2
  rcases vertex_dist_casesG D S.hM ed1 hkm with hl | hl | hl
  · exfalso
    rcases sides_of_a_edgeG D S.tile S.hM ed1 hkm hkj hmj hl with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · have := hang.2.1 (by rw [dist_comm]; exact s2)
      rw [hαk'] at this; exact hαβ this
    · have := hang.2.2 (by rw [dist_comm]; exact s2)
      rw [hαk'] at this; exact hαγ this
  · right
    have ht : t0 = nuG (e : ℝ) (f : ℝ) := by
      have h1' : t0 * ((f : ℝ) ^ 2) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by rw [← hdd]; exact hl
      have h2' := nuG_spec hu huv
      apply mul_right_cancel₀ hc'.ne'
      rw [h1']; linarith [h2']
    refine ⟨ed1, k, m, hkm, hk, ?_, hle, hαk⟩
    rw [hm, ht]
  · left
    have ht1 : t0 = 1 := by
      have : t0 * ((f : ℝ) ^ 2) = 1 * ((f : ℝ) ^ 2) := by rw [← hdd, hl, one_mul]
      exact mul_right_cancel₀ hc'.ne' this
    have hm1 : (D.tile ed1).pts m = lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η := by rw [hm, ht1]
    rcases sides_of_c_edgeG D S.tile S.hM ed1 hkm hkj hmj hl with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · exfalso
      have := hang.2.1 (by rw [dist_comm]; exact s2)
      rw [hαk'] at this; exact hαβ this
    · exact ⟨ed1, row_edge_UG S hε hkm hkj hmj hk hm1 hle s1 s2⟩

theorem sector_dichotomy_PG (C : CtxBase D e f α β γ L ax ay ε x) {η : ℝ} (hη : 0 < η)
    (hPf : lpG (e : ℝ) (f : ℝ) ε x 0 η ∈ frontier D.target.carrier)
    (hPnv : lpG (e : ℝ) (f : ℝ) ε x 0 η ∉ Set.range D.target.pts)
    (hside : (ε = 1 ∧ gA ax ay (lpG (e : ℝ) (f : ℝ) ε x 0 η) = 0) ∨
      (ε = -1 ∧ gB L ax ay (lpG (e : ℝ) (f : ℝ) ε x 0 η) = 0))
    {tD tN : Fin N}
    (hD : HasV D tD (lpG (e : ℝ) (f : ℝ) ε x 0 (η - 1)) (lpG (e : ℝ) (f : ℝ) ε x 1 (η - 1))
      (lpG (e : ℝ) (f : ℝ) ε x 0 η))
    (hN : HasV D tN (lpG (e : ℝ) (f : ℝ) ε x 1 (η - 1)) (lpG (e : ℝ) (f : ℝ) ε x 0 η)
      (lpG (e : ℝ) (f : ℝ) ε x 1 η)) :
    UTG D (e : ℝ) (f : ℝ) ε x 0 η ∨ BEastG D (e : ℝ) (f : ℝ) ε x α 0 η := by
  have S := C.S
  have hε := C.e2
  have hu := S.e0
  have huv := S.hef'
  have hF : GHG (f : ℝ) ≠ 0 := GHG_ne hu huv
  set c0 : ℝ := -((f : ℝ) ^ 2 * hhG (e : ℝ) (f : ℝ) * η) with hc0
  have hnh := nhG_pos hu huv
  have hfP : GHG (f : ℝ) (lpG (e : ℝ) (f : ℝ) ε x 0 η) = c0 := GHG_lp _ _ _ _ _ _
  have hfQ : GHG (f : ℝ) (lpG (e : ℝ) (f : ℝ) ε x 1 η) = c0 := GHG_lp _ _ _ _ _ _
  have hfP' : GHG (f : ℝ) (lpG (e : ℝ) (f : ℝ) ε x (-1) η) = c0 := GHG_lp _ _ _ _ _ _
  have hPQ : lpG (e : ℝ) (f : ℝ) ε x 0 η ≠ lpG (e : ℝ) (f : ℝ) ε x 1 η :=
    lpG_ne_xi hu huv hε (by norm_num)
  have hP' : lpG (e : ℝ) (f : ℝ) ε x 0 η ∈ openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x (-1) η)
      (lpG (e : ℝ) (f : ℝ) ε x 1 η) := by
    rw [openSegment_eq_image_lineMap]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [lineMap_lpG]
    exact lpG_congr (by ring) (by ring)
  have hPmem : lpG (e : ℝ) (f : ℝ) ε x 0 η ∈ D.target.carrier := hN.mem₂
  have hQmem : lpG (e : ℝ) (f : ℝ) ε x 1 η ∈ D.target.carrier := hN.mem₃
  have hint : openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 η) (lpG (e : ℝ) (f : ℝ) ε x 1 η) ⊆
      interior D.target.carrier := by
    have h0 := hhG_pos hu huv
    refine C.seg_intG (ξ := 0) (η := η) (ξ' := 1) (η' := η) hPmem hQmem ?_ ?_ ?_
    · exact Or.inl hη
    · exact Or.inl ⟨1, one_pos, by rw [show (0 : ℝ) + 1 = 1 by norm_num]; exact hQmem⟩
    · exact Or.inr ⟨1, one_pos, by rw [show (1 : ℝ) - 1 = 0 by norm_num]; exact hPmem⟩
  have hwall : ∀ y ∈ openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x 0 η) (lpG (e : ℝ) (f : ℝ) ε x 1 η),
      ∀ i, y ∉ interior (D.tile i).carrier := by
    intro y hy
    obtain ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩ := hN
    refine seg_wall D.toDissection (t := tN) hmj ?_
    rw [hm, hj]; exact openSegment_subset_segment ℝ _ _ hy
  have hout : ∀ y ∈ openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x (-1) η) (lpG (e : ℝ) (f : ℝ) ε x 0 η),
      y ∉ D.target.carrier := by
    intro y hy
    rw [openSegment_eq_image_lineMap] at hy
    obtain ⟨τ, ⟨h0, h1⟩, rfl⟩ := hy
    rw [lineMap_lpG]
    have := west_outsideG S C.hε hside (δ := 1 - τ) (by linarith)
    rwa [show lpG (e : ℝ) (f : ℝ) ε x (-1 + τ * (0 - -1)) (η + τ * (η - η))
      = lpG (e : ℝ) (f : ℝ) ε x (0 - (1 - τ)) η from lpG_congr (by ring) (by ring)]
  obtain ⟨ed, he, k, m, t0, hkm, hk, ht0, hm, hle, hedge, hdist⟩ :=
    next_tile D.toDissection (GHG (f : ℝ)) hF c0 hPQ hfP hfQ hfP' hP' hint hwall
      (fun ed _ => not_straddles_of_outside D.toDissection hout ed.1 ed.2)
  have hm' : (D.tile ed.1).pts m = lpG (e : ℝ) (f : ℝ) ε x (0 + t0) η := by
    rw [hm, lineMap_lpG]; exact lpG_congr (by ring) (by ring)
  have hβpos : 0 < β := by
    have h := Erdos634.MarchFlank.cornerAngle_pos D.model 1
    have e' : cornerAngle (D.model.pts (1 + 1)) (D.model.pts 1) (D.model.pts (1 + 2)) = β := S.hM.hβ'
    rw [e'] at h; exact h
  have hγpos : 0 < γ := by rw [S.hA.hγdef]; linarith [S.hA.hα]
  -- both known tiles lie south of the row
  have n1 : ed.1 ≠ tD := by
    obtain ⟨k2, -, -, -, -, -, hk2, -, -⟩ := hD
    exact ne_of_F (D := D) (GHG (f : ℝ)) hle (i := k2)
      (by rw [hk2]; exact GHG_gt hu huv (by linarith))
  have n2 : ed.1 ≠ tN := by
    obtain ⟨k2, -, -, -, -, -, hk2, -, -⟩ := hN
    exact ne_of_F (D := D) (GHG (f : ℝ)) hle (i := k2)
      (by rw [hk2]; exact GHG_gt hu huv (by linarith))
  obtain ⟨j₃, hjk, hjm⟩ := fin3_third k m hkm
  have hkj : k ≠ j₃ := Ne.symm hjk
  have hmj : m ≠ j₃ := Ne.symm hjm
  have hang := angle_at_vertexG D S.tile S.hM ed.1 hkm hkj hmj
  have hop := vertex_dist_casesG D S.hM ed.1 hmj
  have hk0 : (D.tile ed.1).pts k = lpG (e : ℝ) (f : ℝ) ε x 0 η := hk
  have hnz : (D.tile ed.1).localAngle (lpG (e : ℝ) (f : ℝ) ε x 0 η) ≠ 0 := by
    rw [← hk0]
    rcases hop with h | h | h
    · rw [hang.1 h]; exact S.hA.hα.ne'
    · rw [hang.2.1 h]; exact hβpos.ne'
    · rw [hang.2.2 h]; exact hγpos.ne'
  -- the angles of the known tiles at P
  have hD' : HasV D tD (lpG (e : ℝ) (f : ℝ) ε x 0 (η - 1)) (lpG (e : ℝ) (f : ℝ) ε x (0 + 1) (η - 1))
      (lpG (e : ℝ) (f : ℝ) ε x 0 ((η - 1) + 1)) :=
    hasV_congr hD rfl (lpG_congr (by ring) rfl) (lpG_congr rfl (by ring))
  have aD : (D.tile tD).localAngle (lpG (e : ℝ) (f : ℝ) ε x 0 η) = γ := by
    have := (U_anglesG S hε hD').2.2
    rwa [show lpG (e : ℝ) (f : ℝ) ε x 0 ((η - 1) + 1) = lpG (e : ℝ) (f : ℝ) ε x 0 η from lpG_congr rfl (by ring)] at this
  have hN' : HasV D tN (lpG (e : ℝ) (f : ℝ) ε x (0 + 1) (η - 1)) (lpG (e : ℝ) (f : ℝ) ε x 0 ((η - 1) + 1))
      (lpG (e : ℝ) (f : ℝ) ε x (0 + 1) ((η - 1) + 1)) :=
    hasV_congr hN (lpG_congr (by ring) rfl) (lpG_congr rfl (by ring)) (lpG_congr (by ring) (by ring))
  have aN : (D.tile tN).localAngle (lpG (e : ℝ) (f : ℝ) ε x 0 η) = β := by
    have := (D_anglesG S hε hN').2.1
    rwa [show lpG (e : ℝ) (f : ℝ) ε x 0 ((η - 1) + 1) = lpG (e : ℝ) (f : ℝ) ε x 0 η from lpG_congr rfl (by ring)] at this
  have hβγ := beta_ne_gamma S
  have hDN : tD ≠ tN := ne_of_angle (by rw [aD, aN]; exact hβγ.symm)
  have hsum : ∑ i ∈ ({tD, tN} : Finset (Fin N)), (D.tile i).localAngle (lpG (e : ℝ) (f : ℝ) ε x 0 η)
      = Real.pi - α := by
    rw [Finset.sum_insert (by simp [hDN]), Finset.sum_singleton, aD, aN, S.hA.hγdef]
    have := S.hA.hrel
    linarith
  have htot := Erdos634.PinPlumbing.pin_angle_sum D.toDissection hPf hPnv
  have hα' := residue_alphaB_total D.toDissection D.model (fun i => (D.tiles_congruent i).symm) S.hA.hrel S.hA.hγdef S.hA.hirr
    S.hA.hα S.hA.hβ S.hM.hα' S.hM.hβ' S.hM.hγ' htot {tD, tN} hsum ed.1 (by simp [n1, n2]) hnz
  exact row_alpha_tileG C hkm hk ht0 hm' hle hα'


end Erdos634.Draft.BRPFW4
