import Mathlib
import Erdos634.Draft.BRPFW4Sector4

/-!
Credit: Michael Beeson and Rosu (Lemma 33 and its Remark: the orientations of the run are not assumed, the proof forces them), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, S6/S7 (blocker 2): the orientation step of Lemma 33  (NOTE/UNAUDITED)

`orient_stepG`: in the lattice frame, if `Δ_{w-1,0}` and `∇_{w-1,0}` are tiles (angles `β`, `γ` at `Q = x(w,0)`), `Q` is a frontier non-vertex of `T`, and `T'` is ANY tile with a `c`-edge
`[x(w,0), x(w+1,0)]` north of the base, then `T' = Δ_{w,0}`.  (Printed Lemma 33: "so `T_{w+1}` has its `α` angle at `Q` and `T_{w+1} = Δ_{w,0}`".)  Proof: pin equation at `Q`,
`residue_alphaB_total` for the sector `α`, then `row_edge_UG`.
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay ε x : ℝ}

/-- a tile having a vertex that another tile (given by `HasV`) does not have is a different tile -/
theorem tile_ne_of_vertex {t t' : Fin N} {A B C P : Plane} (h : HasV D t A B C) (hA : P ≠ A) (hB : P ≠ B)
    (hC : P ≠ C) (hP : ∃ i, (D.tile t').pts i = P) : t' ≠ t := by
  rintro rfl
  obtain ⟨i, hi⟩ := hP
  obtain ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩ := h
  have hcov : ∀ i k m j : Fin 3, k ≠ m → k ≠ j → m ≠ j → i = k ∨ i = m ∨ i = j := by decide
  rcases hcov i k m j hkm hkj hmj with rfl | rfl | rfl
  · exact hA (hi.symm.trans hk)
  · exact hB (hi.symm.trans hm)
  · exact hC (hi.symm.trans hj)

theorem orient_stepG (C : CtxBase D e f α β γ L ax ay ε x) {w : ℕ} (hw1 : 1 ≤ w)
    (hQf : lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 ∈ frontier D.target.carrier)
    (hQnv : lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 ∉ Set.range D.target.pts)
    (hU : UTG D (e : ℝ) (f : ℝ) ε x ((w : ℝ) - 1) 0) (hN : DTG D (e : ℝ) (f : ℝ) ε x ((w : ℝ) - 1) 0)
    {t : Fin N} {k m : Fin 3} (hkm : k ≠ m) (hk : (D.tile t).pts k = lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0)
    (hm : (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) + 1) 0) :
    UTG D (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 := by
  have S := C.S
  have hε := C.e2
  have hu := S.e0
  have huv := S.hef'
  obtain ⟨tD, hD⟩ := hU
  obtain ⟨tN, hN'⟩ := hN
  have e1 : lpG (e : ℝ) (f : ℝ) ε x (((w : ℝ) - 1) + 1) 0 = lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0 :=
    lpG_congr (by ring) rfl
  have aD : (D.tile tD).localAngle (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0) = β := by
    have := (U_anglesG S hε hD).2.1
    rwa [e1] at this
  have aN : (D.tile tN).localAngle (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0) = γ := by
    have := (D_anglesG S hε hN').1
    rwa [e1] at this
  have hβγ := beta_ne_gamma S
  have hDN : tD ≠ tN := ne_of_angle (by rw [aD, aN]; exact hβγ)
  have hsum : ∑ i ∈ ({tD, tN} : Finset (Fin N)), (D.tile i).localAngle (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0)
      = Real.pi - α := by
    rw [Finset.sum_insert (by simp [hDN]), Finset.sum_singleton, aD, aN, S.hA.hγdef]
    have := S.hA.hrel
    linarith
  have htot := Erdos634.PinPlumbing.pin_angle_sum D.toDissection hQf hQnv
  -- T' is neither
  have hxm : (D.tile t).pts m = lpG (e : ℝ) (f : ℝ) ε x ((w : ℝ) + 1) 0 := hm
  have n1 : t ≠ tD := by
    refine tile_ne_of_vertex hD ?_ ?_ ?_ ⟨m, hxm⟩
    · exact lpG_ne_xi hu huv hε (by linarith)
    · exact lpG_ne_xi hu huv hε (by linarith)
    · exact lpG_ne_eta hu huv (by norm_num)
  have n2 : t ≠ tN := by
    refine tile_ne_of_vertex hN' ?_ ?_ ?_ ⟨m, hxm⟩
    · exact lpG_ne_xi hu huv hε (by linarith)
    · exact lpG_ne_eta hu huv (by norm_num)
    · exact lpG_ne_eta hu huv (by norm_num)
  have hnotin : t ∉ ({tD, tN} : Finset (Fin N)) := by simp [n1, n2]
  obtain ⟨j₃, hjk, hjm⟩ := MarchInduction.fin3_third k m hkm
  have hkj : k ≠ j₃ := Ne.symm hjk
  have hmj : m ≠ j₃ := Ne.symm hjm
  have hang := angle_at_vertexG D S.tile S.hM t hkm hkj hmj
  have hop := vertex_dist_casesG D S.hM t hmj
  have hβpos : 0 < β := by
    have h := Erdos634.MarchFlank.cornerAngle_pos D.model 1
    have e' : cornerAngle (D.model.pts (1 + 1)) (D.model.pts 1) (D.model.pts (1 + 2)) = β := S.hM.hβ'
    rw [e'] at h; exact h
  have hγpos : 0 < γ := by rw [S.hA.hγdef]; linarith [S.hA.hα]
  have hnz : (D.tile t).localAngle (lpG (e : ℝ) (f : ℝ) ε x (w : ℝ) 0) ≠ 0 := by
    rw [← hk]
    rcases hop with h | h | h
    · rw [hang.1 h]; exact S.hA.hα.ne'
    · rw [hang.2.1 h]; exact hβpos.ne'
    · rw [hang.2.2 h]; exact hγpos.ne'
  have hα' := residue_alphaB_total D.toDissection D.model (fun i => (D.tiles_congruent i).symm) S.hA.hrel S.hA.hγdef S.hA.hirr
    S.hA.hα S.hA.hβ S.hM.hα' S.hM.hβ' S.hM.hγ' htot {tD, tN} hsum t hnotin hnz
  have hαk : (D.tile t).localAngle ((D.tile t).pts k) = α := by rw [hk]; exact hα'
  have hdd : dist ((D.tile t).pts k) ((D.tile t).pts m) = (f : ℝ) ^ 2 := by
    rw [hk, hm]; exact dist_step_uG hu huv hε (w : ℝ) 0
  have hαβ := alpha_ne_beta S
  have hαγ := alpha_ne_gamma S
  refine ⟨t, ?_⟩
  have hle : ∀ i, GHG (f : ℝ) ((D.tile t).pts i) ≤ -((f : ℝ) ^ 2 * hhG (e : ℝ) (f : ℝ) * 0) := by
    intro i
    rw [GHG_apply]
    have := (S.pts_mem t i).1
    have := S.c_pos
    nlinarith
  rcases sides_of_c_edgeG D S.tile S.hM t hkm hkj hmj hdd with ⟨s1, s2⟩ | ⟨s1, s2⟩
  · exfalso
    have := hang.2.1 (by rw [dist_comm]; exact s2)
    rw [hαk] at this; exact hαβ this
  · exact row_edge_UG S hε hkm hkj hmj hk hm hle s1 s2

end Erdos634.Draft.BRPFW4
