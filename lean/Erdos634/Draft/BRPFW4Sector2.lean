import Mathlib
import Erdos634.Draft.BRPFW4Sector1
import Erdos634.Draft.SideRunGChord

/-!
# BRPF W4, session S2 (module C3, part 2): the five tiles at an interior lattice vertex leave exactly one `alpha`-tile (Beeson-Rosu Lemmas 32/33: `G_j`)

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemmas 32, 33), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt.
Port of `ThmDSector2.sector_five_unique` to the paper's tile: lattice `lpG`, frame `SetupG`/`CtxBase`, angle atoms `BRPFW4.residue_alphaB`.
`sector_five_uniqueG`: at `x = lpG xi eta` interior to the target, with the five tiles `Delta_{xi-1,eta}` (beta), `Delta_{xi,eta-1}` (gamma), `nabla_{xi-1,eta-1}` (alpha), `nabla_{xi-1,eta}` (gamma),
`nabla_{xi,eta-1}` (beta) present, every other tile with a nonzero angle at `x` has the angle `alpha`.
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MarchKillsFan Erdos634.MarchSlots
  Erdos634.MarchInduction Erdos634.RunPartition Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay ε x : ℝ}

theorem hasV_congr {t : Fin N} {A B C A' B' C' : Plane} (h : HasV D t A B C) (hA : A = A') (hB : B = B')
    (hC : C = C') : HasV D t A' B' C' := by subst hA hB hC; exact h

/-- the vertices of a named triple of one tile are among those of another named triple of the same tile -/
theorem hasV_vertices {t : Fin N} {A B C A' B' C' : Plane} (h : HasV D t A B C) (h' : HasV D t A' B' C') :
    (A = A' ∨ A = B' ∨ A = C') ∧ (B = A' ∨ B = B' ∨ B = C') ∧ (C = A' ∨ C = B' ∨ C = C') := by
  obtain ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩ := h
  obtain ⟨k', m', j', hkm', hkj', hmj', hk', hm', hj'⟩ := h'
  have cov : ∀ i : Fin 3, (D.tile t).pts i = A' ∨ (D.tile t).pts i = B' ∨ (D.tile t).pts i = C' := by
    intro i
    rcases Erdos634.MarchInduction.fin3_cover k' m' j' hkm' hkj' hmj' i with h | h | h
    · left; rw [h, hk']
    · right; left; rw [h, hm']
    · right; right; rw [h, hj']
  refine ⟨?_, ?_, ?_⟩
  · rw [← hk]; exact cov k
  · rw [← hm]; exact cov m
  · rw [← hj]; exact cov j

theorem alpha_ne_beta (S : SetupG D e f α β γ L ax ay) : α ≠ β := S.hA.hαβ

theorem alpha_ne_gamma (S : SetupG D e f α β γ L ax ay) : α ≠ γ := by
  intro h
  have := S.hA.hγdef; have := S.hA.hα; have := S.hA.hβ
  linarith

theorem beta_ne_gamma (S : SetupG D e f α β γ L ax ay) : β ≠ γ := by
  intro h
  have := S.hA.hγdef; have := S.hA.hα
  linarith

theorem lp_ne_of_eta {ε x ξ η ξ' η' : ℝ} (S : SetupG D e f α β γ L ax ay) (h : η ≠ η') :
    lpG (e : ℝ) (f : ℝ) ε x ξ η ≠ lpG (e : ℝ) (f : ℝ) ε x ξ' η' := lpG_ne_eta S.e0 S.hef' h

theorem lp_ne_of_xi {ε x ξ η ξ' : ℝ} (S : SetupG D e f α β γ L ax ay) (hε : ε ^ 2 = 1) (h : ξ ≠ ξ') :
    lpG (e : ℝ) (f : ℝ) ε x ξ η ≠ lpG (e : ℝ) (f : ℝ) ε x ξ' η := lpG_ne_xi S.e0 S.hef' hε h

set_option maxHeartbeats 800000 in
/-- **The five tiles at an interior lattice vertex leave one `α`-tile**: any tile different from the five with a nonzero angle at
`x = lp ξ η` has the angle `α` there. -/
theorem sector_five_uniqueG (C : CtxBase D e f α β γ L ax ay ε x) {ξ η : ℝ}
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
    ∀ G : Fin N, G ≠ t1 → G ≠ t2 → G ≠ t3 → G ≠ t4 → G ≠ t5 →
      (D.tile G).localAngle (lpG (e : ℝ) (f : ℝ) ε x ξ η) ≠ 0 →
      (D.tile G).localAngle (lpG (e : ℝ) (f : ℝ) ε x ξ η) = α := by
  have S := C.S
  have hε := C.e2
  -- the angles at x
  have h1' : HasV D t1 (lpG (e : ℝ) (f : ℝ) ε x (ξ - 1) η) (lpG (e : ℝ) (f : ℝ) ε x ((ξ - 1) + 1) η)
      (lpG (e : ℝ) (f : ℝ) ε x (ξ - 1) (η + 1)) := hasV_congr h1 rfl (lpG_congr (by ring) rfl) rfl
  have a1 : (D.tile t1).localAngle (lpG (e : ℝ) (f : ℝ) ε x ξ η) = β := by
    have := (U_anglesG S hε h1').2.1
    rwa [show lpG (e : ℝ) (f : ℝ) ε x ((ξ - 1) + 1) η = lpG (e : ℝ) (f : ℝ) ε x ξ η from lpG_congr (by ring) rfl] at this
  have h2' : HasV D t2 (lpG (e : ℝ) (f : ℝ) ε x ξ (η - 1)) (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) (η - 1))
      (lpG (e : ℝ) (f : ℝ) ε x ξ ((η - 1) + 1)) := hasV_congr h2 rfl rfl (lpG_congr rfl (by ring))
  have a2 : (D.tile t2).localAngle (lpG (e : ℝ) (f : ℝ) ε x ξ η) = γ := by
    have := (U_anglesG S hε h2').2.2
    rwa [show lpG (e : ℝ) (f : ℝ) ε x ξ ((η - 1) + 1) = lpG (e : ℝ) (f : ℝ) ε x ξ η from lpG_congr rfl (by ring)] at this
  have h3' : HasV D t3 (lpG (e : ℝ) (f : ℝ) ε x ((ξ - 1) + 1) (η - 1)) (lpG (e : ℝ) (f : ℝ) ε x (ξ - 1) ((η - 1) + 1))
      (lpG (e : ℝ) (f : ℝ) ε x ((ξ - 1) + 1) ((η - 1) + 1)) :=
    hasV_congr h3 (lpG_congr (by ring) rfl) (lpG_congr rfl (by ring)) (lpG_congr (by ring) (by ring))
  have a3 : (D.tile t3).localAngle (lpG (e : ℝ) (f : ℝ) ε x ξ η) = α := by
    have := (D_anglesG S hε h3').2.2
    rwa [show lpG (e : ℝ) (f : ℝ) ε x ((ξ - 1) + 1) ((η - 1) + 1) = lpG (e : ℝ) (f : ℝ) ε x ξ η from
      lpG_congr (by ring) (by ring)] at this
  have h4' : HasV D t4 (lpG (e : ℝ) (f : ℝ) ε x ((ξ - 1) + 1) η) (lpG (e : ℝ) (f : ℝ) ε x (ξ - 1) (η + 1))
      (lpG (e : ℝ) (f : ℝ) ε x ((ξ - 1) + 1) (η + 1)) :=
    hasV_congr h4 (lpG_congr (by ring) rfl) rfl (lpG_congr (by ring) rfl)
  have a4 : (D.tile t4).localAngle (lpG (e : ℝ) (f : ℝ) ε x ξ η) = γ := by
    have := (D_anglesG S hε h4').1
    rwa [show lpG (e : ℝ) (f : ℝ) ε x ((ξ - 1) + 1) η = lpG (e : ℝ) (f : ℝ) ε x ξ η from lpG_congr (by ring) rfl] at this
  have h5' : HasV D t5 (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) (η - 1)) (lpG (e : ℝ) (f : ℝ) ε x ξ ((η - 1) + 1))
      (lpG (e : ℝ) (f : ℝ) ε x (ξ + 1) ((η - 1) + 1)) :=
    hasV_congr h5 rfl (lpG_congr rfl (by ring)) (lpG_congr rfl (by ring))
  have a5 : (D.tile t5).localAngle (lpG (e : ℝ) (f : ℝ) ε x ξ η) = β := by
    have := (D_anglesG S hε h5').2.1
    rwa [show lpG (e : ℝ) (f : ℝ) ε x ξ ((η - 1) + 1) = lpG (e : ℝ) (f : ℝ) ε x ξ η from lpG_congr rfl (by ring)] at this
  have hαβ := alpha_ne_beta S
  have hαγ := alpha_ne_gamma S
  have hβγ := beta_ne_gamma S
  -- the five tiles are pairwise distinct
  have n12 : t1 ≠ t2 := ne_of_angle (by rw [a1, a2]; exact hβγ)
  have n13 : t1 ≠ t3 := ne_of_angle (by rw [a1, a3]; exact hαβ.symm)
  have n14 : t1 ≠ t4 := ne_of_angle (by rw [a1, a4]; exact hβγ)
  have n23 : t2 ≠ t3 := ne_of_angle (by rw [a2, a3]; exact hαγ.symm)
  have n24 : t2 ≠ t4 := by
    intro h
    subst h
    have hm := hasV_vertices h2 h4
    -- the vertex `lp ξ (η-1)` of `t2` is not a vertex of `t4`
    rcases hm.1 with e | e | e
    · exact lp_ne_of_eta S (by linarith : η - 1 ≠ η) e
    · exact lp_ne_of_eta S (by linarith : η - 1 ≠ η + 1) e
    · exact lp_ne_of_eta S (by linarith : η - 1 ≠ η + 1) e
  have n25 : t2 ≠ t5 := ne_of_angle (by rw [a2, a5]; exact hβγ.symm)
  have n34 : t3 ≠ t4 := ne_of_angle (by rw [a3, a4]; exact hαγ)
  have n35 : t3 ≠ t5 := ne_of_angle (by rw [a3, a5]; exact hαβ)
  have n45 : t4 ≠ t5 := ne_of_angle (by rw [a4, a5]; exact hβγ.symm)
  have n15 : t1 ≠ t5 := by
    intro h
    subst h
    have hm := hasV_vertices h1 h5
    rcases hm.1 with e | e | e
    · exact lp_ne_of_eta S (by linarith : η ≠ η - 1) e
    · exact lp_ne_of_xi S hε (by linarith : ξ - 1 ≠ ξ) e
    · exact lp_ne_of_xi S hε (by linarith : ξ - 1 ≠ ξ + 1) e
  -- the sum of the five angles is 2π - α
  have hsum : ∑ i ∈ ({t1, t2, t3, t4, t5} : Finset (Fin N)), (D.tile i).localAngle (lpG (e : ℝ) (f : ℝ) ε x ξ η)
      = 2 * Real.pi - α := by
    rw [Finset.sum_insert (by simp [n12, n13, n14, n15]), Finset.sum_insert (by simp [n23, n24, n25]),
      Finset.sum_insert (by simp [n34, n35]), Finset.sum_insert (by simp [n45]), Finset.sum_singleton,
      a1, a2, a3, a4, a5]
    have := S.hA.hγdef; have := S.hA.hrel
    linarith
  obtain ⟨G0, hG0S, hG0α, hrest⟩ := residue_alphaB D.toDissection D.model (fun i => (D.tiles_congruent i).symm)
    S.hA.hrel S.hA.hγdef S.hA.hirr S.hA.hα S.hA.hβ S.hM.hα' S.hM.hβ' S.hM.hγ' hx {t1, t2, t3, t4, t5} hsum
  intro G g1 g2 g3 g4 g5 hne
  have hGS : G ∉ ({t1, t2, t3, t4, t5} : Finset (Fin N)) := by simp [g1, g2, g3, g4, g5]
  by_cases hG : G = G0
  · rw [hG]; exact hG0α
  · exact absurd (hrest G hGS hG) hne


end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.sector_five_uniqueG
