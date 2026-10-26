import Mathlib
import Erdos634.Draft.BRPFW4Sec3G
import Erdos634.Draft.BRPFW4Case3A
import Erdos634.Draft.BRPFW4T0
import Erdos634.Draft.BRPFW4Case3B

/-!
Credit: Michael Beeson and Rosu (Lemma 34, Case 3), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4 S6: tiles with a `c` edge on the side, in the frame  (NOTE/UNAUDITED)
`c_tile_dists`: a tile with a `c` edge `[A,B]` on the side has `(beta at A, alpha at B)` with `|WA| = a, |WB| = b`, or `(alpha at A, beta at B)` with `|WA| = b, |WB| = a`.
`pol_ray_west`: the `b` edge at the `alpha` vertex at the east end of a `c` edge has polar angle `pi - alpha`.
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG Erdos634.MarchInduction
  Erdos634.MarchSlots Erdos634.BaseBetaTargetCoord

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay : ℝ}

theorem c_tile_dists (S : SetupG D e f α β γ L ax ay) {t : Fin N} {A B W : Plane} (hV : HasV D t A B W)
    (hAB : dist A B = (f : ℝ) ^ 2) :
    (dist W A = (e : ℝ) * f ∧ dist W B = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 ∧ (D.tile t).localAngle A = β ∧ (D.tile t).localAngle B = α) ∨
    (dist W A = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 ∧ dist W B = (e : ℝ) * f ∧ (D.tile t).localAngle A = α ∧ (D.tile t).localAngle B = β) := by
  have h1 := hV.anglesG S.tile S.hM
  have h2 := hV.rot.anglesG S.tile S.hM
  obtain ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩ := hV
  have hdAB : dist ((D.tile t).pts k) ((D.tile t).pts m) = (f : ℝ) ^ 2 := by rw [hk, hm]; exact hAB
  rcases sides_of_c_edgeG D S.tile S.hM t hkm hkj hmj hdAB with ⟨s1, s2⟩ | ⟨s1, s2⟩
  · -- dist(W, A) = ef, dist(W, B) = b: angle at A is beta, at B is alpha
    left
    rw [hj, hk] at s1; rw [hj, hm] at s2
    refine ⟨s1, s2, ?_, ?_⟩
    · exact h1.2.1 (by rw [dist_comm]; exact s2)
    · exact h2.1 s1
  · right
    rw [hj, hk] at s1; rw [hj, hm] at s2
    refine ⟨s1, s2, ?_, ?_⟩
    · exact h1.1 (by rw [dist_comm]; exact s2)
    · exact h2.2.1 s1

theorem A_inj {g : Plane ≃ᵢ Plane} {z : Plane} (h : (Erdos634.Ladder.isoAff g).linear z = 0) : z = 0 := by
  have h1 := g_aff g 0 z
  rw [h, zero_add, zero_add] at h1
  exact g.injective h1

set_option maxHeartbeats 4000000 in
/-- frame data of the outer `beta` tile (east case) as the printed `East3` -/
theorem east_convert {D₀ D : CongruentDissection N} {m k : ℕ} {α β γ L' ax ay : ℝ} (hαT : α = alphaT m k)
    (S : SetupG D m k α β γ L' ax ay) (g : Plane ≃ᵢ Plane) (hD : ∀ i m', (D.tile i).pts m' = g ((D₀.tile i).pts m'))
    {P0 e : Plane} (hev2 : e 0 ^ 2 + e 1 ^ 2 = 1) (hgU : ∀ s : ℝ, g (P0 + s • e) = mkPt s 0)
    (hAe : (Erdos634.Ladder.isoAff g).linear e = mkPt 1 0)
    (hAJ : (Erdos634.Ladder.isoAff g).linear (mkPt (-(e 1)) (e 0)) = mkPt 0 1)
    (s₀ : ℝ) {tE : Fin N} {W1 : Plane}
    (hVE : HasV D₀ tE (P0 + s₀ • e) ((P0 + s₀ • e) + ((k : ℝ) ^ 2) • e) W1)
    (hnW : 0 < cross e (W1 - (P0 + s₀ • e)))
    (hUTG : HasV D tE (lpG (m : ℝ) (k : ℝ) 1 s₀ 0 0) (lpG (m : ℝ) (k : ℝ) 1 s₀ (0 + 1) 0) (lpG (m : ℝ) (k : ℝ) 1 s₀ 0 (0 + 1)))
    {G : Fin N} {kk jG jG' : Fin 3} (hkj : jG ≠ kk) (hkj' : jG' ≠ kk) (hjj : jG ≠ jG')
    (hk : (D.tile G).pts kk = mkPt s₀ 0)
    (hpolm : pol ((D.tile G).pts jG - mkPt s₀ 0) = α) (hpolj : α < pol ((D.tile G).pts jG' - mkPt s₀ 0))
    (hang : (D.tile G).localAngle (mkPt s₀ 0) = β) :
    East3 D₀ k m (P0 + s₀ • e) e := by
  set c : ℝ := (k : ℝ) ^ 2 with hc
  set X0 : Plane := P0 + s₀ • e with hX0
  have hu := S.e0
  have huv := S.hef'
  have hεε : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hcpos : 0 < c := S.c_pos
  have hbpos : (0 : ℝ) < c - (m : ℝ) ^ 2 := S.b_pos
  have hh := hhG_pos hu huv
  have hgX0 : g X0 = mkPt s₀ 0 := hgU s₀
  have hP0 : lpG (m : ℝ) (k : ℝ) 1 s₀ 0 0 = mkPt s₀ 0 := lpG_zero _ _ _ _
  have hD0 : ∀ i m', (D₀.tile i).pts m' = g.symm ((D.tile i).pts m') := by intro i m'; rw [hD, g.symm_apply_apply]
  -- the third vertex of `tE`
  have hVE' := hasV_transport g hD hVE
  have hgXc : g (X0 + c • e) = mkPt (s₀ + c) 0 := by
    rw [hX0, add_assoc, ← add_smul]; exact hgU _
  rw [hgX0, hgXc] at hVE'
  have hUTG' : HasV D tE (mkPt s₀ 0) (mkPt (s₀ + c) 0) (lpG (m : ℝ) (k : ℝ) 1 s₀ 0 (0 + 1)) := by
    have e1 : lpG (m : ℝ) (k : ℝ) 1 s₀ (0 + 1) 0 = mkPt (s₀ + c) 0 := by
      rw [base_lp]; exact mkPt_congr (by rw [hc]; ring) rfl
    rw [← hP0, ← e1]; exact hUTG
  have hgW1 : g W1 = lpG (m : ℝ) (k : ℝ) 1 s₀ 0 (0 + 1) := hasV_third_eq hVE' hUTG'
  have hdW1 : dist W1 X0 = c - (m : ℝ) ^ 2 := by
    rw [← g.dist_eq, hgW1, hgX0, ← hP0, dist_comm]
    have := dist_step_vG (x := s₀) hu huv hεε 0 0
    rw [this]
  set wf : Plane := lpG (m : ℝ) (k : ℝ) 1 s₀ 0 (0 + 1) - lpG (m : ℝ) (k : ℝ) 1 s₀ 0 0 with hwf
  have hwA : (Erdos634.Ladder.isoAff g).linear (W1 - X0) = wf := by
    have h := g_aff g X0 (W1 - X0)
    rw [add_sub_cancel, hgW1, hgX0, ← hP0] at h
    rw [hwf, h]; abel
  have hw1 : 0 < wf 1 := by simp only [hwf, PiLp.sub_apply, lpG_snd]; linarith
  have hw0 : wf ≠ 0 := by intro h; rw [h] at hw1; simp at hw1
  have hpw := pol_ray S hUTG
  have hinj := (D.tile G).indep.injective
  have hzG : (D.tile G).pts jG - mkPt s₀ 0 ≠ 0 := by
    rw [sub_ne_zero, ← hk]; intro h; exact hkj (hinj h)
  have hzG' : (D.tile G).pts jG' - mkPt s₀ 0 ≠ 0 := by
    rw [sub_ne_zero, ← hk]; intro h; exact hkj' (hinj h)
  have hzG1 : 0 ≤ ((D.tile G).pts jG - mkPt s₀ 0) 1 := by
    simp only [PiLp.sub_apply, mkPt_one]; linarith [(S.pts_mem G jG).1]
  have hzG1' : 0 ≤ ((D.tile G).pts jG' - mkPt s₀ 0) 1 := by
    simp only [PiLp.sub_apply, mkPt_one]; linarith [(S.pts_mem G jG').1]
  have hsm := eq_smul_of_pol_eq hzG hw0 hzG1 hw1.le (by rw [hpolm]; exact hpw.symm)
  set lam : ℝ := ‖(D.tile G).pts jG - mkPt s₀ 0‖ / ‖wf‖ with hlam
  have hlampos : 0 < lam := div_pos (norm_pos_of_ne hzG) (norm_pos_of_ne hw0)
  -- back in `D₀`
  set X : Plane := (D₀.tile G).pts jG with hXdef
  set Y : Plane := (D₀.tile G).pts jG' with hYdef
  have hgX : g X = (D.tile G).pts jG := (hD G jG).symm
  have hgY : g Y = (D.tile G).pts jG' := (hD G jG').symm
  have hAX : (Erdos634.Ladder.isoAff g).linear (X - X0) = (D.tile G).pts jG - mkPt s₀ 0 := by
    have h := g_aff g X0 (X - X0)
    rw [add_sub_cancel, hgX, hgX0] at h
    rw [h]; abel
  have hAY : (Erdos634.Ladder.isoAff g).linear (Y - X0) = (D.tile G).pts jG' - mkPt s₀ 0 := by
    have h := g_aff g X0 (Y - X0)
    rw [add_sub_cancel, hgY, hgX0] at h
    rw [h]; abel
  have hXe : X - X0 = lam • (W1 - X0) := by
    have : (Erdos634.Ladder.isoAff g).linear (X - X0 - lam • (W1 - X0)) = 0 := by
      rw [map_sub, map_smul, hAX, hwA, hsm]; abel
    exact sub_eq_zero.mp (A_inj this)
  have hkk : (D₀.tile G).pts kk = X0 := by rw [hD0, hk, ← hgX0, g.symm_apply_apply]
  have hVEc := hVE
  obtain ⟨k0, m0, j0, -, -, -, hk0, -, -⟩ := hVEc
  refine ⟨tE, W1, hVE, hdW1, hnW, ?_, G, X, Y, lam * (c - (m : ℝ) ^ 2), mul_pos hlampos hbpos, ?_, ?_, ?_, ?_⟩
  · have h1 := localAngle_transport g hD tE k0
    have e1 : (D.tile tE).pts k0 = mkPt s₀ 0 := by rw [hD, hk0, hgX0]
    rw [e1, hk0] at h1
    have h2 : (D.tile tE).localAngle (mkPt s₀ 0) = α := by rw [← hP0]; exact (U_anglesG S hεε hUTG).1
    rw [← h1, h2, hαT]
  · exact ⟨kk, jG, jG', hkj.symm, hkj'.symm, hjj, hkk, rfl, rfl⟩
  · rw [smul_smul, mul_assoc, mul_one_div_cancel hbpos.ne', mul_one]
    exact sub_eq_iff_eq_add'.mp hXe
  · rw [cross_smul_left]
    have hcr : cross (W1 - X0) (Y - X0) = cross wf ((D.tile G).pts jG' - mkPt s₀ 0) := by
      have h0 := A_cross (A := ((Erdos634.Ladder.isoAff g).linear : Plane →ₗ[ℝ] Plane)) hev2 hAe hAJ (W1 - X0) (Y - X0)
      simp only [LinearEquiv.coe_coe] at h0
      rw [hwA, hAY] at h0
      exact h0.symm
    rw [hcr]
    have hc1 := pol_cross hw0 hzG' hw1.le hzG1'
    rw [hpw] at hc1
    obtain ⟨q0, q1⟩ := pol_mem (x := (D.tile G).pts jG' - mkPt s₀ 0)
    have hsin : 0 < Real.sin (pol ((D.tile G).pts jG' - mkPt s₀ 0) - α) := by
      have hαpos : 0 < α := S.hA.hα
      apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
    rw [hc1]
    have := norm_pos_of_ne hzG'
    have := norm_pos_of_ne hw0
    have hb : 0 < 1 / (c - (m : ℝ) ^ 2) := by positivity
    positivity
  · have hd := dist_at_beta S hkj.symm (by rw [hk]; exact hang)
    rw [hk, ← hgX0, ← hgX, g.dist_eq] at hd
    rw [dist_comm]; exact hd

set_option maxHeartbeats 4000000 in
/-- frame data of the outer `beta` tile (west case) as the printed `West3` -/
theorem west_convert {D₀ D : CongruentDissection N} {m k : ℕ} {α β γ L' ax ay : ℝ} (hαT : α = alphaT m k)
    (S : SetupG D m k α β γ L' ax ay) (g : Plane ≃ᵢ Plane) (hD : ∀ i m', (D.tile i).pts m' = g ((D₀.tile i).pts m'))
    {P0 e : Plane} (hev2 : e 0 ^ 2 + e 1 ^ 2 = 1) (hgU : ∀ s : ℝ, g (P0 + s • e) = mkPt s 0)
    (hAe : (Erdos634.Ladder.isoAff g).linear e = mkPt 1 0)
    (hAJ : (Erdos634.Ladder.isoAff g).linear (mkPt (-(e 1)) (e 0)) = mkPt 0 1)
    (s₀ : ℝ) {tW : Fin N} {W2 : Plane}
    (hVW : HasV D₀ tW (P0 + s₀ • e) ((P0 + s₀ • e) - ((k : ℝ) ^ 2) • e) W2)
    (hnW : 0 < cross e (W2 - (P0 + s₀ • e)))
    (hangW : (D.tile tW).localAngle (mkPt s₀ 0) = α)
    {G : Fin N} {kk jG jG' : Fin 3} (hkj : jG ≠ kk) (hkj' : jG' ≠ kk) (hjj : jG ≠ jG')
    (hk : (D.tile G).pts kk = mkPt s₀ 0)
    (hpolm : pol ((D.tile G).pts jG - mkPt s₀ 0) = Real.pi - α)
    (hpolj : pol ((D.tile G).pts jG' - mkPt s₀ 0) < Real.pi - α)
    (hang : (D.tile G).localAngle (mkPt s₀ 0) = β) :
    West3 D₀ k m (P0 + s₀ • e) e := by
  set c : ℝ := (k : ℝ) ^ 2 with hc
  set X0 : Plane := P0 + s₀ • e with hX0
  have hu := S.e0
  have huv := S.hef'
  have hεε : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hcpos : 0 < c := S.c_pos
  have hbpos : (0 : ℝ) < c - (m : ℝ) ^ 2 := S.b_pos
  have hαpos := S.hA.hα
  have hgX0 : g X0 = mkPt s₀ 0 := hgU s₀
  have hD0 : ∀ i m', (D₀.tile i).pts m' = g.symm ((D.tile i).pts m') := by intro i m'; rw [hD, g.symm_apply_apply]
  have hVW' := hasV_transport g hD hVW
  have hgXc : g (X0 - c • e) = mkPt (s₀ - c) 0 := by
    have : X0 - c • e = P0 + (s₀ + -c) • e := by rw [hX0, add_smul, neg_smul, ← add_assoc, ← sub_eq_add_neg]
    rw [this, hgU]; exact mkPt_congr (by ring) rfl
  rw [hgX0, hgXc] at hVW'
  have hWfr : HasV D tW (mkPt (s₀ - c) 0) (mkPt s₀ 0) (g W2) := by
    have := hVW'.swap; exact this
  -- the `b` edge: `|W2 X0| = b`
  have hAB : dist (mkPt (s₀ - c) 0 : Plane) (mkPt s₀ 0) = c := by
    have := dist_mkPt_base (s₀ - c) c hcpos.le
    rw [sub_add_cancel] at this; exact this
  have hdW2 : dist W2 X0 = c - (m : ℝ) ^ 2 := by
    rcases c_tile_dists S hWfr hAB with ⟨-, h2, -, h4⟩ | ⟨-, -, -, h4⟩
    · rw [← g.dist_eq, hgX0]; exact h2
    · exfalso
      rw [hangW] at h4
      exact S.hA.hαβ h4
  -- the polar angle of the `b` edge
  have hrot := hWfr.rot
  obtain ⟨kb, mw, ja, hkmb, hkjb, hmjb, hkb, hmw, hja⟩ := hrot
  have hwpt : g W2 = (D.tile tW).pts mw := hmw.symm
  have hBpt : (D.tile tW).pts kb = mkPt s₀ 0 := hkb
  have hinjW := (D.tile tW).indep.injective
  have hw1 : 0 ≤ (g W2 - mkPt s₀ 0) 1 := by
    simp only [PiLp.sub_apply, mkPt_one]; rw [hwpt]; linarith [(S.pts_mem tW mw).1]
  have hw0 : g W2 - mkPt s₀ 0 ≠ 0 := by
    rw [sub_ne_zero, hwpt, ← hBpt]; intro h; exact hkmb (hinjW h).symm
  have hwB : pol (g W2 - mkPt s₀ 0) = Real.pi - α := by
    have h3 := Erdos634.Draft.ThmDRun.localAngle_vertex3 (D.tile tW) hkmb hkjb hmjb
    rw [hkb, hmw, hja, hangW] at h3
    have h4 : InnerProductGeometry.angle (g W2 - mkPt s₀ 0) (mkPt (s₀ - c) 0 - mkPt s₀ 0) = α := by
      rw [h3]; unfold EuclideanGeometry.angle; simp [vsub_eq_sub]
    have e1 : (mkPt (s₀ - c) 0 : Plane) - mkPt s₀ 0 = mkPt (-c) 0 := by
      refine plane_ext ?_ ?_ <;> simp
    have hpq : pol (mkPt (-c) 0) = Real.pi := pol_edge_pi (by simp) (by simp; exact hcpos)
    rw [e1, pol_angle hw0 (by intro h; have h0 := congrArg (fun p : Plane => p 0) h; simp at h0; linarith) hw1 (by simp), hpq] at h4
    obtain ⟨p0, p1⟩ := pol_mem (x := g W2 - mkPt s₀ 0)
    rw [abs_of_nonpos (by linarith)] at h4
    linarith
  set wf : Plane := g W2 - mkPt s₀ 0 with hwf
  have hwA : (Erdos634.Ladder.isoAff g).linear (W2 - X0) = wf := by
    have h := g_aff g X0 (W2 - X0)
    rw [add_sub_cancel, hgX0] at h
    rw [hwf, h]; abel
  have hinj := (D.tile G).indep.injective
  have hzG : (D.tile G).pts jG - mkPt s₀ 0 ≠ 0 := by
    rw [sub_ne_zero, ← hk]; intro h; exact hkj (hinj h)
  have hzG' : (D.tile G).pts jG' - mkPt s₀ 0 ≠ 0 := by
    rw [sub_ne_zero, ← hk]; intro h; exact hkj' (hinj h)
  have hzG1 : 0 ≤ ((D.tile G).pts jG - mkPt s₀ 0) 1 := by
    simp only [PiLp.sub_apply, mkPt_one]; linarith [(S.pts_mem G jG).1]
  have hzG1' : 0 ≤ ((D.tile G).pts jG' - mkPt s₀ 0) 1 := by
    simp only [PiLp.sub_apply, mkPt_one]; linarith [(S.pts_mem G jG').1]
  have hsm := eq_smul_of_pol_eq hzG hw0 hzG1 hw1 (by rw [hpolm]; exact hwB.symm)
  set lam : ℝ := ‖(D.tile G).pts jG - mkPt s₀ 0‖ / ‖wf‖ with hlam
  have hlampos : 0 < lam := div_pos (norm_pos_of_ne hzG) (norm_pos_of_ne hw0)
  set X : Plane := (D₀.tile G).pts jG with hXdef
  set Y : Plane := (D₀.tile G).pts jG' with hYdef
  have hgX : g X = (D.tile G).pts jG := (hD G jG).symm
  have hgY : g Y = (D.tile G).pts jG' := (hD G jG').symm
  have hAX : (Erdos634.Ladder.isoAff g).linear (X - X0) = (D.tile G).pts jG - mkPt s₀ 0 := by
    have h := g_aff g X0 (X - X0)
    rw [add_sub_cancel, hgX, hgX0] at h
    rw [h]; abel
  have hAY : (Erdos634.Ladder.isoAff g).linear (Y - X0) = (D.tile G).pts jG' - mkPt s₀ 0 := by
    have h := g_aff g X0 (Y - X0)
    rw [add_sub_cancel, hgY, hgX0] at h
    rw [h]; abel
  have hXe : X - X0 = lam • (W2 - X0) := by
    have : (Erdos634.Ladder.isoAff g).linear (X - X0 - lam • (W2 - X0)) = 0 := by
      rw [map_sub, map_smul, hAX, hwA, hsm]; abel
    exact sub_eq_zero.mp (A_inj this)
  have hkk : (D₀.tile G).pts kk = X0 := by rw [hD0, hk, ← hgX0, g.symm_apply_apply]
  have hVWc := hVW
  obtain ⟨k0, m0, j0, -, -, -, hk0, -, -⟩ := hVWc
  refine ⟨tW, W2, hVW, hdW2, hnW, ?_, G, X, Y, lam * (c - (m : ℝ) ^ 2), mul_pos hlampos hbpos, ?_, ?_, ?_, ?_⟩
  · have h1 := localAngle_transport g hD tW k0
    have e1 : (D.tile tW).pts k0 = mkPt s₀ 0 := by rw [hD, hk0, hgX0]
    rw [e1, hk0] at h1
    rw [← h1, hangW, hαT]
  · exact ⟨kk, jG, jG', hkj.symm, hkj'.symm, hjj, hkk, rfl, rfl⟩
  · rw [smul_smul, mul_assoc, mul_one_div_cancel hbpos.ne', mul_one]
    exact sub_eq_iff_eq_add'.mp hXe
  · rw [cross_smul_left]
    have hcr : cross (W2 - X0) (Y - X0) = cross wf ((D.tile G).pts jG' - mkPt s₀ 0) := by
      have h0 := A_cross (A := ((Erdos634.Ladder.isoAff g).linear : Plane →ₗ[ℝ] Plane)) hev2 hAe hAJ (W2 - X0) (Y - X0)
      simp only [LinearEquiv.coe_coe] at h0
      rw [hwA, hAY] at h0
      exact h0.symm
    rw [hcr]
    have hc1 := pol_cross hw0 hzG' hw1 hzG1'
    rw [hwB] at hc1
    obtain ⟨q0, q1⟩ := pol_mem (x := (D.tile G).pts jG' - mkPt s₀ 0)
    have hsin : Real.sin (pol ((D.tile G).pts jG' - mkPt s₀ 0) - (Real.pi - α)) < 0 := by
      rw [sin_neg_iff_of_mem (by linarith) (by linarith)]; linarith
    rw [hc1]
    have h1 := norm_pos_of_ne hzG'
    have h2 := norm_pos_of_ne hw0
    have hb : 0 < 1 / (c - (m : ℝ) ^ 2) := by positivity
    have : ‖wf‖ * ‖(D.tile G).pts jG' - mkPt s₀ 0‖ * Real.sin (pol ((D.tile G).pts jG' - mkPt s₀ 0) - (Real.pi - α)) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos h2 h1) hsin
    nlinarith
  · have hd := dist_at_beta S hkj.symm (by rw [hk]; exact hang)
    rw [hk, ← hgX0, ← hgX, g.dist_eq] at hd
    rw [dist_comm]; exact hd

end Erdos634.Draft.BRPFW4
