import Mathlib
import Erdos634.Draft.BRPFW4Sector2
import Erdos634.Draft.SideRunGRow

/-!
# BRPF W4, session S2 (module C3, part 3): the `alpha`-tile at an interior lattice vertex is `Delta` or has a `b`-edge running east (Beeson-Rosu Lemmas 32/33: `G_j`)

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemmas 32, 33), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt.
Port of `ThmDSector3.sector_dichotomy` to the paper's tile (lattice `lpG`, level `GHG`, frame `CtxBase`).  `BEastG`: a tile north of the row `l_eta` has `alpha` at `x(xi, eta)` and its
`b` edge on `l_eta` running east from it (end `lpG (xi + nuG) eta`, `nuG = b/c`).
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MarchKillsFan Erdos634.MarchSlots
  Erdos634.MarchInduction Erdos634.RunPartition Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay ε x : ℝ}

/-- a tile north of the row `l_eta` with `alpha` at `lpG xi eta` and a `b`-edge on `l_eta` running east from it -/
def BEastG (D : CongruentDissection N) (e f ε x α ξ η : ℝ) : Prop :=
  ∃ (t : Fin N) (k m : Fin 3), k ≠ m ∧ (D.tile t).pts k = lpG e f ε x ξ η ∧
    (D.tile t).pts m = lpG e f ε x (ξ + nuG e f) η ∧
    (∀ i, GHG f ((D.tile t).pts i) ≤ -(f ^ 2 * hhG e f * η)) ∧
    (D.tile t).localAngle (lpG e f ε x ξ η) = α

set_option maxHeartbeats 1600000 in
theorem sector_dichotomyG (C : CtxBase D e f α β γ L ax ay ε x) {ξ η : ℝ}
    (hx : lpG (e : ℝ) (f : ℝ) ε x ξ η ∈ interior D.target.carrier)
    {t1 t2 t3 t4 t5 : Fin N}
    (h1 : HasV D t1 (lpG (e : ℝ) (f : ℝ) ε x (ξ - 1) η) (lpG (e : ℝ) (f : ℝ) ε x ξ η)
      (lpG (e : ℝ) (f : ℝ) ε x (ξ - 1) (η + 1)))
    (h2 : HasV D t2 (lpG (e : ℝ) (f : ℝ) ε x ξ (η - 1)) (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) (η - 1))
      (lpG (e : ℝ) (f : ℝ) ε x ξ η))
    (h3 : HasV D t3 (lpG (e : ℝ) (f : ℝ) ε x ξ (η - 1)) (lpG (e : ℝ) (f : ℝ) ε x (ξ - 1) η)
      (lpG (e : ℝ) (f : ℝ) ε x ξ η))
    (h4 : HasV D t4 (lpG (e : ℝ) (f : ℝ) ε x ξ η) (lpG (e : ℝ) (f : ℝ) ε x (ξ - 1) (η + 1))
      (lpG (e : ℝ) (f : ℝ) ε x ξ (η + 1)))
    (h5 : HasV D t5 (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) (η - 1)) (lpG (e : ℝ) (f : ℝ) ε x ξ η)
      (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η)) :
    UTG D (e : ℝ) (f : ℝ) ε x ξ η ∨ BEastG D (e : ℝ) (f : ℝ) ε x α ξ η := by
  have S := C.S
  have hε := C.e2
  have hu := S.e0
  have huv := S.hef'
  have hnh := nhG_pos hu huv
  have hF : GHG (f : ℝ) ≠ 0 := GHG_ne hu huv
  set c0 : ℝ := -((f : ℝ) ^ 2 * hhG (e : ℝ) (f : ℝ) * η) with hc0
  have hfP : GHG (f : ℝ) (lpG (e : ℝ) (f : ℝ) ε x ξ η) = c0 := GHG_lp _ _ _ _ _ _
  have hfQ : GHG (f : ℝ) (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η) = c0 := GHG_lp _ _ _ _ _ _
  have hfP' : GHG (f : ℝ) (lpG (e : ℝ) (f : ℝ) ε x (ξ - 1) η) = c0 := GHG_lp _ _ _ _ _ _
  have hPQ : lpG (e : ℝ) (f : ℝ) ε x ξ η ≠ lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η :=
    lpG_ne_xi hu huv hε (by linarith)
  have hP' : lpG (e : ℝ) (f : ℝ) ε x ξ η ∈ openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x (ξ - 1) η)
      (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η) := by
    rw [openSegment_eq_image_lineMap]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    rw [lineMap_lpG]
    exact lpG_congr (by ring) (by ring)
  have hQmem : lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η ∈ D.target.carrier := h5.mem₃
  have hint : openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x ξ η) (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η) ⊆
      interior D.target.carrier :=
    D.target.convex.openSegment_interior_closure_subset_interior hx (subset_closure hQmem)
  have hwall : ∀ y ∈ openSegment ℝ (lpG (e : ℝ) (f : ℝ) ε x ξ η) (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η),
      ∀ i, y ∉ interior (D.tile i).carrier := by
    intro y hy
    obtain ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩ := h5
    refine seg_wall D.toDissection (t := t5) hmj ?_
    rw [hm, hj]; exact openSegment_subset_segment ℝ _ _ hy
  -- clamp: t1 has the row edge [P', P]
  have hclamp : ∀ ed ∈ D.toDissection.lineChain (GHG (f : ℝ)) c0,
      ¬ Straddles ((D.tile ed.1).edge ed.2) (lpG (e : ℝ) (f : ℝ) ε x (ξ - 1) η) (lpG (e : ℝ) (f : ℝ) ε x ξ η)
        (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η) := by
    obtain ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩ := h1
    refine clamp_b D.toDissection (GHG (f : ℝ)) hF c0 hPQ hfP hfQ hfP' hP' hkm hk hm ?_
    refine HasV.all ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩ (P := fun p => GHG (f : ℝ) p ≤ c0) ?_ ?_ ?_
    · exact hfP'.le
    · exact hfP.le
    · exact GHG_le hu huv (by linarith)
  obtain ⟨ed, he, k, m, t0, hkm, hk, ht0, hm, hle, hedge, hdist⟩ :=
    next_tile D.toDissection (GHG (f : ℝ)) hF c0 hPQ hfP hfQ hfP' hP' hint hwall hclamp
  -- the tile found
  have hm' : (D.tile ed.1).pts m = lpG (e : ℝ) (f : ℝ) ε x (ξ + t0) η := by
    rw [hm, lineMap_lpG]; exact lpG_congr (by ring) (by ring)
  have hβpos : 0 < β := by
    have h := Erdos634.MarchFlank.cornerAngle_pos D.model 1
    have e' : cornerAngle (D.model.pts (1 + 1)) (D.model.pts 1) (D.model.pts (1 + 2)) = β := S.hM.hβ'
    rw [e'] at h; exact h
  have hγpos : 0 < γ := by rw [S.hA.hγdef]; linarith [S.hA.hα]
  -- distinct from the five
  have n2 : ed.1 ≠ t2 := by
    obtain ⟨k2, -, -, -, -, -, hk2, -, -⟩ := h2
    exact ne_of_F (D := D) (GHG (f : ℝ)) hle (i := k2)
      (by rw [hk2]; exact GHG_gt hu huv (by linarith))
  have n3 : ed.1 ≠ t3 := by
    obtain ⟨k2, -, -, -, -, -, hk2, -, -⟩ := h3
    exact ne_of_F (D := D) (GHG (f : ℝ)) hle (i := k2)
      (by rw [hk2]; exact GHG_gt hu huv (by linarith))
  have n5 : ed.1 ≠ t5 := by
    obtain ⟨k2, -, -, -, -, -, hk2, -, -⟩ := h5
    exact ne_of_F (D := D) (GHG (f : ℝ)) hle (i := k2)
      (by rw [hk2]; exact GHG_gt hu huv (by linarith))
  have n1 : ed.1 ≠ t1 := by
    refine h1.ne_of_vertex hm' ?_ ?_ ?_
    · exact lpG_ne_xi hu huv hε (by linarith)
    · exact lpG_ne_xi hu huv hε (by linarith)
    · exact lpG_ne_eta hu huv (by linarith)
  have n4 : ed.1 ≠ t4 := by
    refine h4.ne_of_vertex hm' ?_ ?_ ?_
    · exact lpG_ne_xi hu huv hε (by linarith)
    · exact lpG_ne_eta hu huv (by linarith)
    · exact lpG_ne_eta hu huv (by linarith)
  obtain ⟨j₃, hjk, hjm⟩ := fin3_third k m hkm
  have hkj : k ≠ j₃ := Ne.symm hjk
  have hmj : m ≠ j₃ := Ne.symm hjm
  have hang := angle_at_vertexG D S.tile S.hM ed.1 hkm hkj hmj
  have hop := vertex_dist_casesG D S.hM ed.1 hmj
  have hnz : (D.tile ed.1).localAngle (lpG (e : ℝ) (f : ℝ) ε x ξ η) ≠ 0 := by
    rw [← hk]
    rcases hop with h | h | h
    · rw [hang.1 h]; exact S.hA.hα.ne'
    · rw [hang.2.1 h]; exact hβpos.ne'
    · rw [hang.2.2 h]; exact hγpos.ne'
  have hα' := sector_five_uniqueG C hx h1 h2 h3 h4 h5 ed.1 n1 n2 n3 n4 n5 hnz
  have hαk : (D.tile ed.1).localAngle ((D.tile ed.1).pts k) = α := by rw [hk]; exact hα'
  have hdd : dist ((D.tile ed.1).pts k) ((D.tile ed.1).pts m) = t0 * (f : ℝ) ^ 2 := by
    rw [hk, hm', dist_rowG (a := ξ) (b := ξ + t0) hu huv hε (by linarith)]
    ring
  have hαβ := alpha_ne_beta S
  have hαγ := alpha_ne_gamma S
  rcases vertex_dist_casesG D S.hM ed.1 hkm with hl | hl | hl
  · -- an a-edge cannot start at an alpha vertex
    exfalso
    rcases sides_of_a_edgeG D S.tile S.hM ed.1 hkm hkj hmj hl with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · have := hang.2.1 (by rw [dist_comm]; exact s2)
      rw [hαk] at this; exact hαβ this
    · have := hang.2.2 (by rw [dist_comm]; exact s2)
      rw [hαk] at this; exact hαγ this
  · -- a b-edge east
    right
    have hc' : (0 : ℝ) < (f : ℝ) ^ 2 := pow_pos (hu.trans huv) 2
    have ht : t0 = nuG (e : ℝ) (f : ℝ) := by
      have h1' : t0 * (f : ℝ) ^ 2 = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by rw [← hdd]; exact hl
      have h2' := nuG_spec hu huv
      apply mul_right_cancel₀ hc'.ne'
      rw [h1']; linarith [h2']
    refine ⟨ed.1, k, m, hkm, hk, ?_, ?_, ?_⟩
    · rw [hm', ht]
    · intro i; have := hle i; rw [hc0] at *; exact this
    · rw [← hk]; exact hαk
  · -- a c-edge: the tile above the row is Delta
    left
    have ht1 : t0 = 1 := by
      have : t0 * (f : ℝ) ^ 2 = 1 * ((f : ℝ) ^ 2) := by rw [← hdd, hl, one_mul]
      exact mul_right_cancel₀ (pow_pos (hu.trans huv) 2).ne' this
    have hm1 : (D.tile ed.1).pts m = lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) η := by rw [hm', ht1]
    rcases sides_of_c_edgeG D S.tile S.hM ed.1 hkm hkj hmj hl with ⟨s1, s2⟩ | ⟨s1, s2⟩
    · exfalso
      have := hang.2.1 (by rw [dist_comm]; exact s2)
      rw [hαk] at this; exact hαβ this
    · exact ⟨ed.1, row_edge_UG S hε hkm hkj hmj hk hm1 hle s1 s2⟩


end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.sector_dichotomyG
