import Mathlib
import Erdos634.Draft.BRPFW4Bridge6
import Erdos634.Draft.BRPFW4Bridge7a
import Erdos634.Draft.BRPFW4A3

/-!
Credit: Michael Beeson and Rosu (Lemma 32), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4: PRINTED Lemma 32 (trapezoid lemma)  (NOTE/UNAUDITED)
`printedL32`: `PrintedL32` of `BRPFW4Def` (implicit hypotheses `S` is a side of `T`, `1 <= n` explicit) from `lemma32_gen3` (no row clamp, no `alpha` in (ii)) and the normalising isometry (`frame_data`).
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG Erdos634.MarchInduction
  Erdos634.MarchSlots Erdos634.BaseBetaTargetCoord

theorem printedL32 : PrintedL32 := by
  intro N D₀ k m U ev j0 n s r hm1 hmk hco hMod hirr hnoγ hev hj0 hside hn1 hrun hnk hstop ht1 hr1 hrs hsn hcon
  obtain ⟨hTrap, i0, hi0, hEast⟩ := hcon
  have hj02 : j0 0 ^ 2 + j0 1 ^ 2 = 1 := by
    have := Erdos634.Geometry.norm_sq_coords j0; rw [hj0] at this; linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hc : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  obtain ⟨D, g, u, L', ax, ay, S, hD, hgU, hori, hcr, hmem, hQnv, hQf, hnoγD, hstopD, hVnv⟩ :=
    run_lattice k m U ev n hm1 hmk hco D₀ hMod hnoγ hev hside hn1 hrun hnk hstop
  have hgU0 : g U = lpG (m : ℝ) (k : ℝ) 1 u 0 0 := by
    have := hgU 0
    rw [zero_smul, add_zero] at this
    rw [this, base_lp]; exact mkPt_congr (by ring) rfl
  have hgUn : ∀ t : ℝ, g (U + (t * (k : ℝ) ^ 2) • ev) = lpG (m : ℝ) (k : ℝ) 1 u t 0 := by
    intro t; rw [hgU, base_lp]
  have C : CtxBase D m k (modelAlpha (m : ℝ) (k : ℝ)) (modelBeta (m : ℝ) (k : ℝ))
      (2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ)) L' ax ay 1 u := ⟨S, Or.inl rfl⟩
  have hεε : (1 : ℝ) ^ 2 = 1 := by norm_num
  -- T_1 = Delta_{0,0}, the third vertex of T_1
  obtain ⟨hcross1, t1, hV1, hα1⟩ := ht1
  have hV1D := hasV_transport g hD hV1
  have hlat1 : HasV D t1 (lpG (m : ℝ) (k : ℝ) 1 u 0 0) (lpG (m : ℝ) (k : ℝ) 1 u (0 + 1) 0)
      (lpG (m : ℝ) (k : ℝ) 1 u 0 (0 + 1)) := by
    obtain ⟨k1, m1, j1, hkm1, hkj1, hmj1, hk1, hm1', hj1⟩ := hV1
    have hk1' : (D.tile t1).pts k1 = lpG (m : ℝ) (k : ℝ) 1 u 0 0 := by rw [hD, hk1, hgU0]
    have hm1'' : (D.tile t1).pts m1 = lpG (m : ℝ) (k : ℝ) 1 u (0 + 1) 0 := by
      rw [hD, hm1', ← hgUn (0 + 1)]; congr 2; simp
    have hα1D : (D.tile t1).localAngle ((D.tile t1).pts k1) = modelAlpha (m : ℝ) (k : ℝ) := by
      rw [localAngle_transport g hD, hk1]; exact hα1
    exact hasV_of_alpha_c_edge C hkm1 hk1' hm1'' hα1D
  have hb1 : g (U + ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) • j0) = lpG (m : ℝ) (k : ℝ) 1 u 0 (0 + 1) := by
    have h2 := hV1D
    rw [hgU0] at h2
    have e2 : g (U + ((k : ℝ) ^ 2) • ev) = lpG (m : ℝ) (k : ℝ) 1 u (0 + 1) 0 := by
      rw [← hgUn (0 + 1)]; congr 2; simp
    rw [e2] at h2
    exact hasV_third_eq h2 hlat1
  have hT1 : UTG D (m : ℝ) (k : ℝ) 1 u 0 0 := ⟨t1, hlat1⟩
  -- the lattice map
  have hFgP : ∀ P w : Plane, g (P + w) = (Erdos634.Ladder.isoAff g).linear w + g P := by
    intro P w
    have := (Erdos634.Ladder.isoAff g).map_vadd P w
    simpa [vadd_eq_add, add_comm] using this
  have hAc : (Erdos634.Ladder.isoAff g).linear (((k : ℝ) ^ 2) • ev) = mkPt ((k : ℝ) ^ 2) 0 := by
    have h := hFgP U (((k : ℝ) ^ 2) • ev)
    rw [hgU, hgU0] at h
    have h2 : (Erdos634.Ladder.isoAff g).linear (((k : ℝ) ^ 2) • ev) = mkPt (u + (k : ℝ) ^ 2) 0 - lpG (m : ℝ) (k : ℝ) 1 u 0 0 :=
      eq_sub_of_add_eq h.symm
    rw [h2, lpG_zero]
    apply plane_ext <;> simp
  have hAb : (Erdos634.Ladder.isoAff g).linear (((k : ℝ) ^ 2 - (m : ℝ) ^ 2) • j0) =
      lpG (m : ℝ) (k : ℝ) 1 u 0 (0 + 1) - lpG (m : ℝ) (k : ℝ) 1 u 0 0 := by
    have h := hFgP U ((((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • j0)
    rw [hb1, hgU0] at h
    exact eq_sub_of_add_eq h.symm
  have hAe : ∀ t : ℝ, (Erdos634.Ladder.isoAff g).linear (t • ev) = mkPt t 0 := by
    intro t
    have h := hFgP U (t • ev)
    rw [hgU, hgU0] at h
    have h2 : (Erdos634.Ladder.isoAff g).linear (t • ev) = mkPt (u + t) 0 - lpG (m : ℝ) (k : ℝ) 1 u 0 0 :=
      eq_sub_of_add_eq h.symm
    rw [h2, lpG_zero]
    apply plane_ext <;> simp
  have hxl : ∀ ξ η : ℝ, g (xl U ev j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ξ η) = lpG (m : ℝ) (k : ℝ) 1 u ξ η := by
    intro ξ η
    unfold xl
    have hsm : (η * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) • j0 = η • (((k : ℝ) ^ 2 - (m : ℝ) ^ 2) • j0) := by rw [smul_smul]
    rw [hFgP, hsm, map_smul, hAb, hgUn]
    apply plane_ext
    · simp [lpG_fst]; ring
    · simp [lpG_snd]

  -- Trap and EastB in lattice coordinates
  have hTrapG : TrapG D (m : ℝ) (k : ℝ) 1 u s r := by
    refine ⟨fun i j hj hij => ?_, fun i j hj hij => ?_⟩
    · obtain ⟨t, h⟩ := hTrap.1 i j hj hij
      exact ⟨t, by have := hasV_transport g hD h; simpa only [hxl] using this⟩
    · obtain ⟨t, h⟩ := hTrap.2 i j hj hij
      exact ⟨t, by have := hasV_transport g hD h; simpa only [hxl] using this⟩
  have hBE : BEastG0 D (m : ℝ) (k : ℝ) 1 u (i0 : ℝ) (r : ℝ) := by
    obtain ⟨t, Y, hV, hcr0⟩ := hEast
    obtain ⟨k1, m1, j1, hkm1, hkj1, hmj1, hk1, hm1', hj1⟩ := hV
    have hxlP : (g (xl U ev j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) (i0 : ℝ) (r : ℝ))) 1 = (r : ℝ) * hhG (m : ℝ) (k : ℝ) := by
      rw [hxl, lpG_snd]
    have hxlU : cross ev (xl U ev j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) (i0 : ℝ) (r : ℝ) - U) = (r : ℝ) * hhG (m : ℝ) (k : ℝ) := by
      rw [← hori, add_sub_cancel]; exact hxlP
    refine ⟨t, k1, m1, hkm1, by rw [hD, hk1, hxl], ?_, ?_⟩
    · rw [hD, hm1', hFgP, hAe, hxl]
      have hν := nuG_spec S.e0 S.hef'
      apply plane_ext
      · simp only [PiLp.add_apply, mkPt_zero, lpG_fst]; nlinarith [hν]
      · simp only [PiLp.add_apply, mkPt_one, lpG_snd]; ring
    · intro i
      rw [GHG_apply]
      have hcov := fin3_cover k1 m1 j1 hkm1 hkj1 hmj1 i
      have hy : ∀ p : Plane, p = (D₀.tile t).pts k1 ∨ p = (D₀.tile t).pts m1 ∨ p = (D₀.tile t).pts j1 → True := fun _ _ => trivial
      have hpts : ((D.tile t).pts i) 1 ≥ (r : ℝ) * hhG (m : ℝ) (k : ℝ) := by
        rcases hcov with rfl | rfl | rfl
        · rw [hD, hk1, hxlP]
        · rw [hD, hm1', hFgP, hAe]
          simp only [PiLp.add_apply, mkPt_one]
          rw [hxlP]; simp
        · rw [hD, hj1]
          have := hori (Y - U)
          rw [add_sub_cancel] at this
          rw [this]
          have h3 : cross ev (Y - U) = cross ev (Y - xl U ev j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) (i0 : ℝ) (r : ℝ)) +
              cross ev (xl U ev j0 ((k : ℝ) ^ 2) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) (i0 : ℝ) (r : ℝ) - U) := by
            simp only [cross, PiLp.sub_apply]; ring
          rw [h3, hxlU]; linarith [hcr0]
      have hc2 : (0 : ℝ) < (k : ℝ) ^ 2 := hc
      nlinarith [hpts]
  exact lemma32_gen3 C hn1 hnk hcr hQf hQnv (hQf n hn1 le_rfl) hVnv hnoγD hstopD s r i0 hr1 hrs hsn (by omega) hTrapG hBE

end Erdos634.Draft.BRPFW4

