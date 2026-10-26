import Mathlib
import Erdos634.Draft.BRPFW4Glue
import Erdos634.Draft.BRPFW4Bridge7
import Erdos634.Draft.ThmDStopBeta

/-!
Credit: Michael Beeson and Rosu (Lemma 34, Case 1: the tile with its `beta` angle at `X0` has an `a` or `c` edge on the ray along the `b` edge of `T1`), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4 S6: the tile `T_0` of Lemma 33 from the `beta` sector  (NOTE/UNAUDITED)
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG Erdos634.MarchInduction
  Erdos634.MarchSlots Erdos634.BaseBetaTargetCoord

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ L ax ay : ℝ}

theorem eq_smul_of_pol_eq {x y : Plane} (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : 0 ≤ x 1) (hy1 : 0 ≤ y 1)
    (h : pol x = pol y) : x = (‖x‖ / ‖y‖) • y := by
  have hnx := norm_pos_of_ne hx
  have hny := norm_pos_of_ne hy
  have c := pol_cos hx
  have c' := pol_cos hy
  have s := pol_sin hx hx1
  have s' := pol_sin hy hy1
  rw [h] at c s
  refine plane_ext ?_ ?_
  · simp only [PiLp.smul_apply, smul_eq_mul]
    have : x 0 / ‖x‖ = y 0 / ‖y‖ := by rw [← c, ← c']
    field_simp at this ⊢; linarith
  · simp only [PiLp.smul_apply, smul_eq_mul]
    have : x 1 / ‖x‖ = y 1 / ‖y‖ := by rw [← s, ← s']
    field_simp at this ⊢; linarith

/-- the edges at a vertex with angle `beta` are the `a` and `c` edges -/
theorem dist_at_beta (S : SetupG D e f α β γ L ax ay) {i : Fin N} {k m : Fin 3} (hkm : k ≠ m)
    (hang : (D.tile i).localAngle ((D.tile i).pts k) = β) :
    dist ((D.tile i).pts k) ((D.tile i).pts m) = (e : ℝ) * f ∨ dist ((D.tile i).pts k) ((D.tile i).pts m) = (f : ℝ) ^ 2 := by
  obtain ⟨n, hnk, hnm⟩ := fin3_third k m hkm
  have hkn : k ≠ n := Ne.symm hnk
  have hmn : m ≠ n := Ne.symm hnm
  have ha := angle_at_vertexG D S.tile S.hM i hkm hkn hmn
  have hab := S.hA.hαβ
  have hbc : β ≠ γ := beta_ne_gamma S
  have hmn_b : dist ((D.tile i).pts m) ((D.tile i).pts n) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
    rcases vertex_dist_casesG D S.hM i hmn with h | h | h
    · exact absurd (hang.symm.trans (ha.1 h)) (Ne.symm hab)
    · exact h
    · exact absurd (hang.symm.trans (ha.2.2 h)) hbc
  rcases sides_of_b_edgeG D S.tile S.hM i hmn hkm.symm hnk hmn_b with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- the polar angle of the `b` edge of `Delta_{x,0}` at its `alpha` vertex is `alpha` -/
theorem pol_ray (S : SetupG D e f α β γ L ax ay) {x : ℝ} {tA : Fin N}
    (hAV : HasV D tA (lpG (e : ℝ) (f : ℝ) 1 x 0 0) (lpG (e : ℝ) (f : ℝ) 1 x (0 + 1) 0) (lpG (e : ℝ) (f : ℝ) 1 x 0 (0 + 1))) :
    pol (lpG (e : ℝ) (f : ℝ) 1 x 0 (0 + 1) - lpG (e : ℝ) (f : ℝ) 1 x 0 0) = α := by
  have hu := S.e0
  have huv := S.hef'
  have hεε : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hh := hhG_pos hu huv
  have hc : (0 : ℝ) < (f : ℝ) ^ 2 := S.c_pos
  have h1 : (lpG (e : ℝ) (f : ℝ) 1 x (0 + 1) 0 - lpG (e : ℝ) (f : ℝ) 1 x 0 0) = mkPt ((f : ℝ) ^ 2) 0 := by
    refine plane_ext ?_ ?_
    · simp only [PiLp.sub_apply, lpG_fst, mkPt_zero]; ring
    · simp only [PiLp.sub_apply, lpG_snd, mkPt_one]; ring
  have hpe : pol (mkPt ((f : ℝ) ^ 2) 0) = 0 := pol_edge_zero (by simp) (by simp; exact hc)
  have hw1 : 0 < (lpG (e : ℝ) (f : ℝ) 1 x 0 (0 + 1) - lpG (e : ℝ) (f : ℝ) 1 x 0 0) 1 := by
    simp only [PiLp.sub_apply, lpG_snd]; linarith
  have hw0 : lpG (e : ℝ) (f : ℝ) 1 x 0 (0 + 1) - lpG (e : ℝ) (f : ℝ) 1 x 0 0 ≠ 0 := by
    intro h; rw [h] at hw1; simp at hw1
  have hang := (U_anglesG S hεε hAV).1
  obtain ⟨kA, mA, jA, hkm, hkj, hmj, hk, hm, hj⟩ := hAV
  have h3 := Erdos634.Draft.ThmDRun.localAngle_vertex3 (D.tile tA) hkm hkj hmj
  rw [hk, hm, hj] at h3
  rw [hang] at h3
  have h4 : InnerProductGeometry.angle (lpG (e : ℝ) (f : ℝ) 1 x (0 + 1) 0 - lpG (e : ℝ) (f : ℝ) 1 x 0 0)
      (lpG (e : ℝ) (f : ℝ) 1 x 0 (0 + 1) - lpG (e : ℝ) (f : ℝ) 1 x 0 0) = α := by
    rw [h3]; unfold EuclideanGeometry.angle; simp [vsub_eq_sub]
  rw [h1, pol_angle (by intro h; rw [h] at hpe; simp [pol] at hpe) hw0 (by simp) hw1.le, hpe] at h4
  obtain ⟨p0, p1⟩ := pol_mem (x := lpG (e : ℝ) (f : ℝ) 1 x 0 (0 + 1) - lpG (e : ℝ) (f : ℝ) 1 x 0 0)
  rw [zero_sub, abs_neg, abs_of_nonneg p0] at h4
  exact h4

set_option maxHeartbeats 3000000 in
/-- **`T_0` from the `beta` sector** (Lemma 34, Case 1, `X_0` interior to the side): at the interior point `x` of the side, `Delta_{x,0}` is a tile and the tile before it has `gamma` at its right end `x`;
the leftover sector is filled by a tile with its `beta` angle, an `a` or `c` edge of which lies on the ray along the `b` edge of `Delta_{x,0}`, on the far side. -/
theorem T0_of_prev_gamma (S : SetupG D e f α β γ L ax ay) {x : ℝ} (hx0 : 0 < x) (hxL : x < L)
    (hA : UTG D (e : ℝ) (f : ℝ) 1 x 0 0)
    (hB : ∃ (tB : Fin N) (kB mB : Fin 3) (x' : ℝ), kB ≠ mB ∧ x' < x ∧ (D.tile tB).pts kB = mkPt x 0 ∧
      (D.tile tB).pts mB = mkPt x' 0 ∧ (D.tile tB).localAngle (mkPt x 0) = γ) :
    ∃ (ed : Fin N) (kk mm : Fin 3) (t : ℝ), kk ≠ mm ∧ (D.tile ed).pts kk = lpG (e : ℝ) (f : ℝ) 1 x 0 0 ∧ 0 < t ∧
      (D.tile ed).pts mm = lpG (e : ℝ) (f : ℝ) 1 x 0 t ∧
      (dist ((D.tile ed).pts kk) ((D.tile ed).pts mm) = (e : ℝ) * f ∨
        dist ((D.tile ed).pts kk) ((D.tile ed).pts mm) = (f : ℝ) ^ 2) ∧
      (∀ i, FXG (e : ℝ) (f : ℝ) 1 ((D.tile ed).pts i) ≤ lvG (e : ℝ) (f : ℝ) 1 x 0) := by
  have hu := S.e0
  have huv := S.hef'
  have hεε : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hrel := S.hA.hrel
  have hγdef := S.hA.hγdef
  have hαpos := S.hA.hα
  have hβpos := S.hA.hβ
  have hh := hhG_pos hu huv
  have hc : (0 : ℝ) < (f : ℝ) ^ 2 := S.c_pos
  obtain ⟨hp, hv⟩ := S.base_frontier hx0 hxL
  have hP0 : lpG (e : ℝ) (f : ℝ) 1 x 0 0 = mkPt x 0 := lpG_zero _ _ _ _
  obtain ⟨tA, hAV⟩ := hA
  obtain ⟨tB, kB, mB, x', hkmB, hx', hkB, hmB, hBang⟩ := hB
  have aA : (D.tile tA).localAngle (mkPt x 0) = α := by rw [← hP0]; exact (U_anglesG S hεε hAV).1
  have htot := Erdos634.PinPlumbing.pin_angle_sum D.toDissection hp hv
  have hAB : tA ≠ tB := ne_of_angle (by rw [aA, hBang]; exact alpha_ne_gamma S)
  have hsum0 : ∑ i ∈ ({tA, tB} : Finset (Fin N)), (D.tile i).localAngle (mkPt x 0) = Real.pi - β := by
    rw [Finset.sum_pair hAB, aA, hBang, hγdef]; linarith
  have hnz : ∑ i ∈ Finset.univ \ ({tA, tB} : Finset (Fin N)), (D.tile i).localAngle (mkPt x 0) ≠ 0 := by
    have := Finset.sum_sdiff (Finset.subset_univ ({tA, tB} : Finset (Fin N))) (f := fun i => (D.tile i).localAngle (mkPt x 0))
    simp only at this
    rw [htot, hsum0] at this
    intro h0; rw [h0] at this; linarith
  obtain ⟨G, hGmem, hGne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
  have hGS : G ∉ ({tA, tB} : Finset (Fin N)) := (Finset.mem_sdiff.mp hGmem).2
  have hGβ := residue_betaB_total D.toDissection D.model (fun i => (D.tiles_congruent i).symm) S.hA.hrel S.hA.hγdef S.hA.hirr
    S.hA.hα S.hA.hβ S.hM.hα' S.hM.hβ' S.hM.hγ' htot {tA, tB} hsum0 G hGS hGne
  have hGA : tA ≠ G := fun h => hGS (by simp [h])
  have hGB : tB ≠ G := fun h => hGS (by simp [h])
  obtain ⟨kG, hkG, -⟩ : ∃ kG : Fin 3, mkPt x 0 = (D.tile G).pts kG ∧ True := by
    rcases Erdos634.PinPlumbing.localAngle_cases (D.tile G) (mkPt x 0) with ⟨j, hj, -⟩ | h | h | h
    · exact ⟨j, hj, trivial⟩
    · exfalso; rw [hGβ] at h; linarith [Real.pi_pos]
    · exfalso; rw [hGβ] at h; linarith [Real.pi_pos]
    · exfalso; exact hGne h
  have hAV' := hAV
  obtain ⟨kA, mA, jA, hkmA, hkjA, hmjA, hkA, hmA, hjA⟩ := hAV
  have hPA : (D.tile tA).pts kA = mkPt x 0 := by rw [hkA, hP0]
  have hP1 : (mkPt x 0 : Plane) 1 = 0 := by simp
  have hGang_v : (D.tile G).localAngle ((D.tile G).pts kG) = β := by rw [← hkG]; exact hGβ
  have hαγ : α + γ < Real.pi := by rw [hγdef]; linarith
  have hγpos : 0 < γ := by rw [hγdef]; linarith
  have hAang : cornerAngle ((D.tile tA).pts (kA + 1)) ((D.tile tA).pts kA) ((D.tile tA).pts (kA + 2)) = α := by
    rw [← Tri.localAngle_vertex, hPA]; exact aA
  have hBang' : cornerAngle ((D.tile tB).pts (kB + 1)) ((D.tile tB).pts kB) ((D.tile tB).pts (kB + 2)) = γ := by
    rw [← Tri.localAngle_vertex, hkB]; exact hBang
  have hGang : cornerAngle ((D.tile G).pts (kG + 1)) ((D.tile G).pts kG) ((D.tile G).pts (kG + 2)) = Real.pi - α - γ := by
    rw [← Tri.localAngle_vertex, hGang_v, hγdef]; linarith
  have hAe : ∃ j, j ≠ kA ∧ ((D.tile tA).pts j) 1 = 0 ∧ (mkPt x 0 : Plane) 0 < ((D.tile tA).pts j) 0 := by
    refine ⟨mA, hkmA.symm, ?_, ?_⟩
    · rw [hmA, lpG_snd]; ring
    · rw [hmA, lpG_fst]; simp only [mkPt_zero]; nlinarith
  have hBe : ∃ j, j ≠ kB ∧ ((D.tile tB).pts j) 1 = 0 ∧ ((D.tile tB).pts j) 0 < (mkPt x 0 : Plane) 0 := by
    refine ⟨mB, hkmB.symm, ?_, ?_⟩
    · rw [hmB]; simp
    · rw [hmB]; simp only [mkPt_zero]; exact hx'
  obtain ⟨jG, jG', hjk, hjk', hjj, hpolG, hpolG'⟩ := fill_edges D.toDissection hGA hGB hP1 hPA hkB hkG.symm
    (fun j => (S.pts_mem tA j).1) (fun j => (S.pts_mem tB j).1) (fun j => (S.pts_mem G j).1) hαpos hγpos hαγ
    hAang hBang' hGang hAe hBe
  -- the ray
  have hpw := pol_ray S hAV'
  set w : Plane := lpG (e : ℝ) (f : ℝ) 1 x 0 (0 + 1) - lpG (e : ℝ) (f : ℝ) 1 x 0 0 with hwdef
  have hw1 : 0 < w 1 := by simp only [hwdef, PiLp.sub_apply, lpG_snd]; linarith
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw1; simp at hw1
  have hinj := (D.tile G).indep.injective
  have hzG : (D.tile G).pts jG - mkPt x 0 ≠ 0 := by
    rw [sub_ne_zero, hkG]; intro h; exact hjk (hinj h)
  have hzG' : (D.tile G).pts jG' - mkPt x 0 ≠ 0 := by
    rw [sub_ne_zero, hkG]; intro h; exact hjk' (hinj h)
  have hzG1 : 0 ≤ ((D.tile G).pts jG - mkPt x 0) 1 := by
    simp only [PiLp.sub_apply, mkPt_one]; linarith [(S.pts_mem G jG).1]
  have hzG1' : 0 ≤ ((D.tile G).pts jG' - mkPt x 0) 1 := by
    simp only [PiLp.sub_apply, mkPt_one]; linarith [(S.pts_mem G jG').1]
  have hsm := eq_smul_of_pol_eq hzG hw0 hzG1 hw1.le (by rw [hpolG, hpw])
  set lam : ℝ := ‖(D.tile G).pts jG - mkPt x 0‖ / ‖w‖ with hlam
  have hlampos : 0 < lam := div_pos (norm_pos_of_ne hzG) (norm_pos_of_ne hw0)
  have hjG : (D.tile G).pts jG = lpG (e : ℝ) (f : ℝ) 1 x 0 lam := by
    have h1 : (D.tile G).pts jG = mkPt x 0 + ((D.tile G).pts jG - mkPt x 0) := by abel
    rw [h1, hsm]
    refine plane_ext ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hwdef, PiLp.sub_apply, lpG_fst, mkPt_zero]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hwdef, PiLp.sub_apply, lpG_snd, mkPt_one]; ring
  -- the far side
  have hFw : FXG (e : ℝ) (f : ℝ) 1 w = 0 := by
    simp only [hwdef, map_sub, FXG_lp hεε]; ring
  have hFP : FXG (e : ℝ) (f : ℝ) 1 (mkPt x 0) = lvG (e : ℝ) (f : ℝ) 1 x 0 := by
    rw [← hP0]; exact FXG_lp hεε 0 0
  have hj0 : ((1 / ‖w‖) • w : Plane) 0 ^ 2 + ((1 / ‖w‖) • w : Plane) 1 ^ 2 = 1 := by
    have hn := norm_pos_of_ne hw0
    have h2 := Erdos634.Geometry.norm_sq_coords w
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp; linarith
  have hnw := norm_pos_of_ne hw0
  have hψ0 : FXG (e : ℝ) (f : ℝ) 1 ((1 / ‖w‖) • w) = 0 := by rw [map_smul, hFw, smul_zero]
  have hcev : 0 < FXG (e : ℝ) (f : ℝ) 1 (((f : ℝ) ^ 2) • (mkPt 1 0 : Plane)) := by
    have : ((f : ℝ) ^ 2) • (mkPt 1 0 : Plane) = lpG (e : ℝ) (f : ℝ) 1 x (0 + 1) 0 - lpG (e : ℝ) (f : ℝ) 1 x 0 0 := by
      refine plane_ext ?_ ?_
      · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, lpG_fst, mkPt_zero]; ring
      · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, lpG_snd, mkPt_one]; ring
    rw [this, map_sub, FXG_lp hεε, FXG_lp hεε]
    have := lvG_lt (e := (e : ℝ)) (f := (f : ℝ)) (ε := 1) (x := x) hu huv (show (0 : ℝ) < 0 + 1 by norm_num)
    linarith
  have hcr0 : cross ((1 / ‖w‖) • w : Plane) (mkPt 1 0) < 0 := by
    simp only [cross, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]
    have : 0 < 1 / ‖w‖ := by positivity
    nlinarith [mul_pos this hw1]
  have hZpos : 0 < cross ((1 / ‖w‖) • w : Plane) ((D.tile G).pts jG' - mkPt x 0) := by
    have hc1 := pol_cross hw0 hzG' hw1.le hzG1'
    rw [hpw, hpolG'] at hc1
    have hsin : 0 < Real.sin (Real.pi - γ - α) := by
      apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
    have : cross ((1 / ‖w‖) • w : Plane) ((D.tile G).pts jG' - mkPt x 0) =
        (1 / ‖w‖) * cross w ((D.tile G).pts jG' - mkPt x 0) := by
      simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, hc1]
    have := norm_pos_of_ne hzG'
    positivity
  have hFZ := west_side_sign hj0 hψ0 hc hcev hcr0 hZpos
  have hFj' : FXG (e : ℝ) (f : ℝ) 1 ((D.tile G).pts jG') < lvG (e : ℝ) (f : ℝ) 1 x 0 := by
    have h1 : (D.tile G).pts jG' = mkPt x 0 + ((D.tile G).pts jG' - mkPt x 0) := by abel
    rw [h1, map_add, hFP]; linarith
  refine ⟨G, kG, jG, lam, fun h => hjk h.symm, by rw [← hkG, hP0], hlampos, hjG, dist_at_beta S (fun h => hjk h.symm) hGang_v, ?_⟩
  intro i
  rcases fin3_cover kG jG jG' (fun h => hjk h.symm) (fun h => hjk' h.symm) hjj i with rfl | rfl | rfl
  · rw [← hkG, hFP]
  · rw [hjG, FXG_lp hεε]
  · exact hFj'.le

set_option maxHeartbeats 3000000 in
/-- **`T_0` from a tile on the ray**: a tile with a vertex at `x`, one edge along the ray (`b` edge direction of `Delta_{x,0}`) and its third vertex strictly beyond the ray (polar angle in `(alpha, pi]`). -/
theorem T0_of_ray (S : SetupG D e f α β γ L ax ay) {x : ℝ}
    (hA : UTG D (e : ℝ) (f : ℝ) 1 x 0 0) {G : Fin N} {kG jG jG' : Fin 3}
    (hkj : jG ≠ kG) (hkj' : jG' ≠ kG) (hjj : jG ≠ jG')
    (hk : (D.tile G).pts kG = lpG (e : ℝ) (f : ℝ) 1 x 0 0)
    (hpolm : pol ((D.tile G).pts jG - (D.tile G).pts kG) = α)
    (hpolj : α < pol ((D.tile G).pts jG' - (D.tile G).pts kG))
    (hdist : dist ((D.tile G).pts kG) ((D.tile G).pts jG) = (e : ℝ) * f ∨
      dist ((D.tile G).pts kG) ((D.tile G).pts jG) = (f : ℝ) ^ 2) :
    ∃ (ed : Fin N) (kk mm : Fin 3) (t : ℝ), kk ≠ mm ∧ (D.tile ed).pts kk = lpG (e : ℝ) (f : ℝ) 1 x 0 0 ∧ 0 < t ∧
      (D.tile ed).pts mm = lpG (e : ℝ) (f : ℝ) 1 x 0 t ∧
      (dist ((D.tile ed).pts kk) ((D.tile ed).pts mm) = (e : ℝ) * f ∨
        dist ((D.tile ed).pts kk) ((D.tile ed).pts mm) = (f : ℝ) ^ 2) ∧
      (∀ i, FXG (e : ℝ) (f : ℝ) 1 ((D.tile ed).pts i) ≤ lvG (e : ℝ) (f : ℝ) 1 x 0) ∧
      (∃ i, FXG (e : ℝ) (f : ℝ) 1 ((D.tile ed).pts i) < lvG (e : ℝ) (f : ℝ) 1 x 0) := by
  have hu := S.e0
  have huv := S.hef'
  have hεε : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hαpos := S.hA.hα
  have hrel := S.hA.hrel
  have hh := hhG_pos hu huv
  have hc : (0 : ℝ) < (f : ℝ) ^ 2 := S.c_pos
  have hP0 : lpG (e : ℝ) (f : ℝ) 1 x 0 0 = mkPt x 0 := lpG_zero _ _ _ _
  obtain ⟨tA, hAV⟩ := hA
  have hAV' := hAV
  have hpw := pol_ray S hAV'
  rw [hk] at hpolm hpolj
  set P : Plane := lpG (e : ℝ) (f : ℝ) 1 x 0 0 with hPdef
  set w : Plane := lpG (e : ℝ) (f : ℝ) 1 x 0 (0 + 1) - lpG (e : ℝ) (f : ℝ) 1 x 0 0 with hwdef
  have hw1 : 0 < w 1 := by simp only [hwdef, PiLp.sub_apply, lpG_snd]; linarith
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw1; simp at hw1
  have hinj := (D.tile G).indep.injective
  have hzG : (D.tile G).pts jG - P ≠ 0 := by
    rw [sub_ne_zero, ← hk]; intro h; exact hkj (hinj h)
  have hzG' : (D.tile G).pts jG' - P ≠ 0 := by
    rw [sub_ne_zero, ← hk]; intro h; exact hkj' (hinj h)
  have hP1 : P 1 = 0 := by rw [hPdef, lpG_snd]; ring
  have hzG1 : 0 ≤ ((D.tile G).pts jG - P) 1 := by
    simp only [PiLp.sub_apply]; linarith [(S.pts_mem G jG).1]
  have hzG1' : 0 ≤ ((D.tile G).pts jG' - P) 1 := by
    simp only [PiLp.sub_apply]; linarith [(S.pts_mem G jG').1]
  have hsm := eq_smul_of_pol_eq hzG hw0 hzG1 hw1.le (by rw [hpolm, hpw])
  set lam : ℝ := ‖(D.tile G).pts jG - P‖ / ‖w‖ with hlam
  have hlampos : 0 < lam := div_pos (norm_pos_of_ne hzG) (norm_pos_of_ne hw0)
  have hjG : (D.tile G).pts jG = lpG (e : ℝ) (f : ℝ) 1 x 0 lam := by
    have h1 : (D.tile G).pts jG = P + ((D.tile G).pts jG - P) := by abel
    rw [h1, hsm]
    refine plane_ext ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hwdef, PiLp.sub_apply, hPdef, lpG_fst]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hwdef, PiLp.sub_apply, hPdef, lpG_snd]; ring
  have hFw : FXG (e : ℝ) (f : ℝ) 1 w = 0 := by
    simp only [hwdef, map_sub, FXG_lp hεε]; ring
  have hFP : FXG (e : ℝ) (f : ℝ) 1 P = lvG (e : ℝ) (f : ℝ) 1 x 0 := FXG_lp hεε 0 0
  have hj0 : ((1 / ‖w‖) • w : Plane) 0 ^ 2 + ((1 / ‖w‖) • w : Plane) 1 ^ 2 = 1 := by
    have hn := norm_pos_of_ne hw0
    have h2 := Erdos634.Geometry.norm_sq_coords w
    simp only [PiLp.smul_apply, smul_eq_mul]
    field_simp; linarith
  have hnw := norm_pos_of_ne hw0
  have hψ0 : FXG (e : ℝ) (f : ℝ) 1 ((1 / ‖w‖) • w) = 0 := by rw [map_smul, hFw, smul_zero]
  have hcev : 0 < FXG (e : ℝ) (f : ℝ) 1 (((f : ℝ) ^ 2) • (mkPt 1 0 : Plane)) := by
    have : ((f : ℝ) ^ 2) • (mkPt 1 0 : Plane) = lpG (e : ℝ) (f : ℝ) 1 x (0 + 1) 0 - lpG (e : ℝ) (f : ℝ) 1 x 0 0 := by
      refine plane_ext ?_ ?_
      · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, lpG_fst, mkPt_zero]; ring
      · simp only [PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, lpG_snd, mkPt_one]; ring
    rw [this, map_sub, FXG_lp hεε, FXG_lp hεε]
    have := lvG_lt (e := (e : ℝ)) (f := (f : ℝ)) (ε := 1) (x := x) hu huv (show (0 : ℝ) < 0 + 1 by norm_num)
    linarith
  have hcr0 : cross ((1 / ‖w‖) • w : Plane) (mkPt 1 0) < 0 := by
    simp only [cross, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one]
    have : 0 < 1 / ‖w‖ := by positivity
    nlinarith [mul_pos this hw1]
  obtain ⟨q0, q1⟩ := pol_mem (x := (D.tile G).pts jG' - P)
  have hZpos : 0 < cross ((1 / ‖w‖) • w : Plane) ((D.tile G).pts jG' - P) := by
    have hc1 := pol_cross hw0 hzG' hw1.le hzG1'
    rw [hpw] at hc1
    have hsin : 0 < Real.sin (pol ((D.tile G).pts jG' - P) - α) := by
      apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
    have : cross ((1 / ‖w‖) • w : Plane) ((D.tile G).pts jG' - P) =
        (1 / ‖w‖) * cross w ((D.tile G).pts jG' - P) := by
      simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this, hc1]
    have := norm_pos_of_ne hzG'
    positivity
  have hFZ := west_side_sign hj0 hψ0 hc hcev hcr0 hZpos
  have hFj' : FXG (e : ℝ) (f : ℝ) 1 ((D.tile G).pts jG') < lvG (e : ℝ) (f : ℝ) 1 x 0 := by
    have h1 : (D.tile G).pts jG' = P + ((D.tile G).pts jG' - P) := by abel
    rw [h1, map_add, hFP]; linarith
  refine ⟨G, kG, jG, lam, fun h => hkj h.symm, hk, hlampos, hjG, hdist, ?_, jG', hFj'⟩
  intro i
  rcases fin3_cover kG jG jG' (fun h => hkj h.symm) (fun h => hkj' h.symm) hjj i with rfl | rfl | rfl
  · rw [hk, hFP]
  · rw [hjG, FXG_lp hεε]
  · exact hFj'.le

theorem pol_smul {t : ℝ} (ht : 0 < t) (x : Plane) : pol (t • x) = pol x := by
  unfold pol
  rw [norm_smul, Real.norm_of_nonneg ht.le]
  simp only [PiLp.smul_apply, smul_eq_mul]
  by_cases hx : ‖x‖ = 0
  · simp [hx]
  · congr 1; field_simp

set_option maxHeartbeats 3000000 in
/-- **`T_0` from the printed end hypothesis** (Lemma 34, Case 1, `X_0` a vertex of the side; frame form at the left end `(0,0)`). -/
theorem T0_of_endhyp (S : SetupG D e f α β γ L ax ay)
    (hA : UTG D (e : ℝ) (f : ℝ) 1 0 0 0)
    (hend : ∀ (i₀ : Fin N) (E W : Plane), HasV D i₀ (mkPt 0 0) E W →
      dist W (mkPt 0 0) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 → E = mkPt ((f : ℝ) ^ 2) 0 →
      (D.tile i₀).localAngle (mkPt 0 0) = α →
      ∃ T' : Fin N, T' ≠ i₀ ∧ ∃ (X Y : Plane) (t : ℝ), 0 < t ∧ HasV D T' (mkPt 0 0) X Y ∧
        X = mkPt 0 0 + t • (W - mkPt 0 0) ∧
        (dist X (mkPt 0 0) = (e : ℝ) * f ∨ dist X (mkPt 0 0) = (f : ℝ) ^ 2)) :
    ∃ (ed : Fin N) (kk mm : Fin 3) (t : ℝ), kk ≠ mm ∧ (D.tile ed).pts kk = lpG (e : ℝ) (f : ℝ) 1 0 0 0 ∧ 0 < t ∧
      (D.tile ed).pts mm = lpG (e : ℝ) (f : ℝ) 1 0 0 t ∧
      (dist ((D.tile ed).pts kk) ((D.tile ed).pts mm) = (e : ℝ) * f ∨
        dist ((D.tile ed).pts kk) ((D.tile ed).pts mm) = (f : ℝ) ^ 2) ∧
      (∀ i, FXG (e : ℝ) (f : ℝ) 1 ((D.tile ed).pts i) ≤ lvG (e : ℝ) (f : ℝ) 1 0 0) ∧
      (∃ i, FXG (e : ℝ) (f : ℝ) 1 ((D.tile ed).pts i) < lvG (e : ℝ) (f : ℝ) 1 0 0) := by
  have hu := S.e0
  have huv := S.hef'
  have hεε : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hαpos := S.hA.hα
  have hrel := S.hA.hrel
  have hc : (0 : ℝ) < (f : ℝ) ^ 2 := S.c_pos
  have hh := hhG_pos hu huv
  have hP0 : lpG (e : ℝ) (f : ℝ) 1 0 0 0 = mkPt 0 0 := lpG_zero _ _ _ _
  obtain ⟨tA, hAV⟩ := hA
  have hAV' := hAV
  have aA : (D.tile tA).localAngle (mkPt 0 0) = α := by rw [← hP0]; exact (U_anglesG S hεε hAV).1
  have hE : lpG (e : ℝ) (f : ℝ) 1 0 (0 + 1) 0 = mkPt ((f : ℝ) ^ 2) 0 := by
    rw [base_lp]; refine mkPt_congr ?_ rfl; ring
  have hAV2 : HasV D tA (mkPt 0 0) (mkPt ((f : ℝ) ^ 2) 0) (lpG (e : ℝ) (f : ℝ) 1 0 0 (0 + 1)) := by
    rw [← hP0, ← hE]; exact hAV
  have hdW : dist (lpG (e : ℝ) (f : ℝ) 1 0 0 (0 + 1)) (mkPt 0 0) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
    rw [← hP0, dist_comm]; exact dist_step_vG hu huv hεε 0 0
  obtain ⟨T', hT'ne, X, Y, t, ht, hV', hXdef, hXd⟩ := hend tA _ _ hAV2 hdW rfl aA
  set w : Plane := lpG (e : ℝ) (f : ℝ) 1 0 0 (0 + 1) - lpG (e : ℝ) (f : ℝ) 1 0 0 0 with hwdef
  have hw1 : 0 < w 1 := by simp only [hwdef, PiLp.sub_apply, lpG_snd]; linarith
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw1; simp at hw1
  have hpw := pol_ray S hAV'
  obtain ⟨kk, mm, jj, hkm, hkj, hmj, hk, hm, hj⟩ := hV'
  -- polar facts
  have hXP : X - mkPt 0 0 = t • w := by rw [hXdef, ← hP0]; simp [hwdef]
  have hpolm : pol ((D.tile T').pts mm - (D.tile T').pts kk) = α := by
    rw [hk, hm, hXP, pol_smul ht]; exact hpw
  -- the wedge of `R` is `(0, alpha)`
  obtain ⟨kA, mA, jA, hkmA, hkjA, hmjA, hkA, hmA, hjA⟩ := hAV
  have hP1 : (mkPt 0 0 : Plane) 1 = 0 := by simp
  have hPA : (D.tile tA).pts kA = mkPt 0 0 := by rw [hkA, hP0]
  obtain ⟨loA, hiA, hltA, hwA, h0A, hπA, hpA, hfA⟩ := wedge_iff (D.tile tA) kA (fun j => (S.pts_mem tA j).1) (by rw [hPA]; exact hP1)
  have hloA : loA = 0 := by
    have hz : pol ((D.tile tA).pts mA - (D.tile tA).pts kA) = 0 := by
      rw [hkA, hmA, hE, hP0]; exact pol_edge_zero (by simp) (by simp; exact hc)
    have hcovA : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ b = a + 2 := by decide
    rcases hcovA kA mA hkmA with rfl | rfl <;> rcases hpA with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> first | linarith | (exfalso; linarith)
  have hAang : cornerAngle ((D.tile tA).pts (kA + 1)) ((D.tile tA).pts kA) ((D.tile tA).pts (kA + 2)) = α := by
    rw [← Tri.localAngle_vertex, hPA]; exact aA
  have hhiA : hiA = α := by linarith
  -- the other edge of `T'` is beyond the ray
  have hy' : ∀ j, 0 ≤ ((D.tile T').pts j) 1 := fun j => (S.pts_mem T' j).1
  obtain ⟨lo, hi, hlt, hw', h0, hπ, hp, hf⟩ := wedge_iff (D.tile T') kk hy' (by rw [hk]; exact hP1)
  have hjj_cov : ∀ k m j : Fin 3, k ≠ m → k ≠ j → m ≠ j → (j = k + 1 ∧ m = k + 2) ∨ (j = k + 2 ∧ m = k + 1) := by decide
  have hpolj : α < pol ((D.tile T').pts jj - (D.tile T').pts kk) := by
    by_contra hcon
    push_neg at hcon
    have hyj : 0 ≤ pol ((D.tile T').pts jj - (D.tile T').pts kk) := (pol_mem).1
    have hlow : pol ((D.tile T').pts jj - (D.tile T').pts kk) < α := by
      rcases lt_or_eq_of_le hcon with h | h
      · exact h
      · exfalso
        rcases hjj_cov kk mm jj hkm hkj hmj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
          simp only [hpolm] at * <;> linarith
    have hφ0 : 0 < (pol ((D.tile T').pts jj - (D.tile T').pts kk) + α) / 2 := by linarith
    have hφπ : (pol ((D.tile T').pts jj - (D.tile T').pts kk) + α) / 2 < Real.pi := by
      have := S.hA.hβ; linarith
    have hlo' : lo = pol ((D.tile T').pts jj - (D.tile T').pts kk) ∧ hi = α := by
      rcases hjj_cov kk mm jj hkm hkj hmj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hp with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        simp only [hpolm] at * <;> first | exact ⟨by linarith, by linarith⟩ | (exfalso; linarith)
    have a1 := (hfA _ hφ0 hφπ).mpr ⟨by linarith, by rw [hhiA]; linarith⟩
    have g1 := (hf _ hφ0 hφπ).mpr ⟨by rw [hlo'.1]; linarith, by rw [hlo'.2]; linarith⟩
    exact Erdos634.MarchOverlap.Dissection.wedge_disjoint_at_vertex D.toDissection (Ne.symm hT'ne)
      (by rw [hPA, hk]) _ ⟨a1.1, a1.2, g1.1, g1.2⟩
  have hdist : dist ((D.tile T').pts kk) ((D.tile T').pts mm) = (e : ℝ) * f ∨
      dist ((D.tile T').pts kk) ((D.tile T').pts mm) = (f : ℝ) ^ 2 := by
    rw [hk, hm, dist_comm]; exact hXd
  exact T0_of_ray S ⟨tA, hAV'⟩ hkm.symm hkj.symm hmj (hk.trans hP0.symm) hpolm hpolj hdist

end Erdos634.Draft.BRPFW4
