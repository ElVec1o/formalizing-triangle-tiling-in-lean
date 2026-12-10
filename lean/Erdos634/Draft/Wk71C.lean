import Mathlib
import Erdos634.Draft.Wk71A
import Erdos634.Draft.Wk71B

/-!
# Wk71C: the labelled chart tile and the labelled chart parallelogram (item 15e, atom G2c)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2 (i) and Fig. 1, 2; Discrete Comput. Geom. 48 (2012) 334-335), Beeson, Beeson-Zhang, Zhang; `LaczL22.chart_tile`, `rect_ratSim` (this project).

* `cld_chart_tile`: the labelled form of `LaczL22.chart_tile`: a chart triangle whose Gram squared sides are `k^2` times those of `R.Delta` through `sigma`, with `sigma i0 = 0`, `sigma i2 = 2`,
  is a `CLD` with the defect `[chart (vertex i0) = X] - [chart (vertex i2) = X]`.
* `cld_chart_rect`: the labelled form of `chart_rect` for the angle `cos1` (the corner of the parallelogram is the angle of `R.Delta` at vertex `1`): the chart rectangle `[s0, s0+p] x [t0, t0+q]`
  (`p, q` rational positive) is a `CLD` with ZERO defect.  Both orientations of the chart are handled.
Witnesses and controls for these two: see `Wk71H` (the `(2,3,4)` triangle `R234`, chart from `exists_gram_chart`, and the printed statements, which consume them).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.Wk36 Erdos634.CertCoord Erdos634.Draft.Wk43
  Erdos634.Draft.Wk58 Erdos634.LaczL22 Erdos634.Realizable Erdos634.Draft.Wk71

namespace Erdos634.Draft.Wk71

private theorem htri3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide

theorem tri_dist_of_three (T Δ : Tri) (σ : Equiv.Perm (Fin 3)) (k : ℝ)
    (h01 : dist (T.pts 0) (T.pts 1) = k * dist (Δ.pts (σ 0)) (Δ.pts (σ 1)))
    (h12 : dist (T.pts 1) (T.pts 2) = k * dist (Δ.pts (σ 1)) (Δ.pts (σ 2)))
    (h20 : dist (T.pts 2) (T.pts 0) = k * dist (Δ.pts (σ 2)) (Δ.pts (σ 0))) :
    ∀ i j, dist (T.pts i) (T.pts j) = k * dist (Δ.pts (σ i)) (Δ.pts (σ j)) := by
  intro i j
  rcases htri3 i with rfl | rfl | rfl <;> rcases htri3 j with rfl | rfl | rfl
  · simp
  · exact h01
  · rw [dist_comm, h20, dist_comm]
  · rw [dist_comm, h01, dist_comm]
  · simp
  · exact h12
  · exact h20
  · rw [dist_comm, h12, dist_comm]
  · simp

/-- **the labelled chart tile** -/
theorem cld_chart_tile (R : RTri) (A w d : Plane) (h : w 0 * d 1 - w 1 * d 0 ≠ 0) (W Dd : ℚ)
    (hw : inner ℝ w w = (W : ℝ) ^ 2) (hd : inner ℝ d d = (Dd : ℝ) ^ 2) (g : ℝ)
    (hwd : inner ℝ w d = g) (x0 y0 x1 y1 x2 y2 : ℝ) (hdet : det3 x0 y0 x1 y1 x2 y2 ≠ 0)
    (σ : Equiv.Perm (Fin 3)) (k : ℚ) (hk : 0 < k)
    (h01 : (x0 - x1) ^ 2 * (W : ℝ) ^ 2 + 2 * ((x0 - x1) * (y0 - y1)) * g + (y0 - y1) ^ 2 * (Dd : ℝ) ^ 2
      = (k : ℝ) ^ 2 * dist (R.Δ.pts (σ 0)) (R.Δ.pts (σ 1)) ^ 2)
    (h12 : (x1 - x2) ^ 2 * (W : ℝ) ^ 2 + 2 * ((x1 - x2) * (y1 - y2)) * g + (y1 - y2) ^ 2 * (Dd : ℝ) ^ 2
      = (k : ℝ) ^ 2 * dist (R.Δ.pts (σ 1)) (R.Δ.pts (σ 2)) ^ 2)
    (h20 : (x2 - x0) ^ 2 * (W : ℝ) ^ 2 + 2 * ((x2 - x0) * (y2 - y0)) * g + (y2 - y0) ^ 2 * (Dd : ℝ) ^ 2
      = (k : ℝ) ^ 2 * dist (R.Δ.pts (σ 2)) (R.Δ.pts (σ 0)) ^ 2)
    (i0 i2 : Fin 3) (hi0 : σ i0 = 0) (hi2 : σ i2 = 2) :
    CLD R (chartEquiv A w d h '' (mkTri x0 y0 x1 y1 x2 y2 hdet).carrier)
      (dd (chartEquiv A w d h (![mkPt x0 y0, mkPt x1 y1, mkPt x2 y2] i0))
        (chartEquiv A w d h (![mkPt x0 y0, mkPt x1 y1, mkPt x2 y2] i2))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsq : ∀ (p q : Plane), dist (chartEquiv A w d h p) (chartEquiv A w d h q) ^ 2
      = (p 0 - q 0) ^ 2 * (W : ℝ) ^ 2 + 2 * ((p 0 - q 0) * (p 1 - q 1)) * g
        + (p 1 - q 1) ^ 2 * (Dd : ℝ) ^ 2 := by
    intro p q
    rw [dist_chart_sq, hw, hd, hwd]
  have key := cld_tile R (Erdos634.DissectionMap.mapTri (chartEquiv A w d h) (mkTri x0 y0 x1 y1 x2 y2 hdet)) σ k hk
    (tri_dist_of_three _ R.Δ σ (k : ℝ) ?_ ?_ ?_)
  · rw [Erdos634.DissectionMap.mapTri_carrier] at key
    refine CLD.congr_d key (fun X => ?_)
    have e0 : σ.symm 0 = i0 := by rw [← hi0]; simp
    have e2 : σ.symm 2 = i2 := by rw [← hi2]; simp
    rw [e0, e2]
    rfl
  · refine eq_of_sq_eq' dist_nonneg (by positivity) ?_
    show dist (chartEquiv A w d h (mkPt x0 y0)) (chartEquiv A w d h (mkPt x1 y1)) ^ 2 = _
    rw [hsq, mul_pow]; simpa only [mkPt_zero, mkPt_one] using h01
  · refine eq_of_sq_eq' dist_nonneg (by positivity) ?_
    show dist (chartEquiv A w d h (mkPt x1 y1)) (chartEquiv A w d h (mkPt x2 y2)) ^ 2 = _
    rw [hsq, mul_pow]; simpa only [mkPt_zero, mkPt_one] using h12
  · refine eq_of_sq_eq' dist_nonneg (by positivity) ?_
    show dist (chartEquiv A w d h (mkPt x2 y2)) (chartEquiv A w d h (mkPt x0 y0)) ^ 2 = _
    rw [hsq, mul_pow]; simpa only [mkPt_zero, mkPt_one] using h20

/-- the chart rectangle is a box of cells -/
theorem rect_image_eq (A w d : Plane) (h : w 0 * d 1 - w 1 * d 0 ≠ 0) (s0 t0 p q du dv : ℝ) (P Q : ℕ)
    (hdu : 0 < du) (hdv : 0 < dv) (hp : (P : ℝ) * du = p) (hq : (Q : ℝ) * dv = q) :
    chartEquiv A w d h '' Erdos634.LaczL22.rectSet s0 (s0 + p) t0 (t0 + q) =
      rectReg (du • w) (dv • d) (A + s0 • w + t0 • d) P Q := by
  rw [chart_image_rect]
  ext x
  constructor
  · rintro ⟨s, t, h1, h2, h3, h4, rfl⟩
    have e1 : (s - s0) / du * du = s - s0 := div_mul_cancel₀ _ hdu.ne'
    have e2 : (t - t0) / dv * dv = t - t0 := div_mul_cancel₀ _ hdv.ne'
    refine ⟨(s - s0) / du, (t - t0) / dv, ?_, div_nonneg (by linarith) hdu.le, ?_, div_nonneg (by linarith) hdv.le, ?_⟩
    · unfold pq
      simp only [smul_smul, e1, e2]
      module
    · rw [div_le_iff₀ hdu, hp]; linarith
    · rw [div_le_iff₀ hdv, hq]; linarith
  · rintro ⟨p', q', rfl, h1, h2, h3, h4⟩
    refine ⟨s0 + p' * du, t0 + q' * dv, ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith [mul_nonneg h1 hdu.le]
    · have := mul_le_mul_of_nonneg_right h2 hdu.le
      rw [hp] at this; linarith
    · nlinarith [mul_nonneg h3 hdv.le]
    · have := mul_le_mul_of_nonneg_right h4 hdv.le
      rw [hq] at this; linarith
    · unfold pq
      simp only [smul_smul]
      module

theorem cos1_real (R : RTri) : (R.cos1 : ℝ) = ((R.a : ℝ) ^ 2 + R.c ^ 2 - R.b ^ 2) / (2 * R.a * R.c) := by
  have ha : (R.a : ℝ) ≠ 0 := by exact_mod_cast R.pa.ne'
  have hc : (R.c : ℝ) ≠ 0 := by exact_mod_cast R.pc.ne'
  simp only [RTri.cos1]; push_cast; ring

/-- **the labelled chart parallelogram** (zero defect), the corner being the angle of `R.Delta` at vertex `1` -/
theorem cld_chart_rect (R : RTri) (A w d : Plane) (h : w 0 * d 1 - w 1 * d 0 ≠ 0) (W Dd : ℚ)
    (hW : 0 < W) (hD : 0 < Dd) (hw : inner ℝ w w = (W : ℝ) ^ 2) (hd : inner ℝ d d = (Dd : ℝ) ^ 2)
    (hwd : inner ℝ w d = (W : ℝ) * Dd * (R.cos1 : ℝ)) (s0 t0 p q : ℚ) (hp : 0 < p) (hq : 0 < q) :
    CLD R (chartEquiv A w d h '' Erdos634.LaczL22.rectSet (s0 : ℝ) ((s0 : ℝ) + p) (t0 : ℝ) ((t0 : ℝ) + q))
      (fun _ => 0) := by
  have ha := R.pa
  have hc := R.pc
  set α : ℚ := p * W / R.a with hαdef
  set β : ℚ := q * Dd / R.c with hβdef
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  refine ⟨⟨α.den * β.den, Nat.mul_pos α.den_pos β.den_pos⟩, fun m hm => ?_⟩
  have hm' : α.den * β.den ∣ (m : ℕ) := PNat.dvd_iff.mp hm
  obtain ⟨P, hP1, hP⟩ := exists_nat_scale α hα m (Dvd.dvd.trans (Dvd.intro _ rfl) hm') m.pos
  obtain ⟨Q, hQ1, hQ⟩ := exists_nat_scale β hβ m (Dvd.dvd.trans (Dvd.intro_left _ rfl) hm') m.pos
  have mR : (0 : ℝ) < ((m : ℕ) : ℝ) := Nat.cast_pos.mpr m.pos
  have hPq : (P : ℚ) * R.a = p * W * m := by rw [hP, hαdef]; field_simp
  have hQq : (Q : ℚ) * R.c = q * Dd * m := by rw [hQ, hβdef]; field_simp
  have hPR : (P : ℝ) * R.a = p * W * ((m : ℕ) : ℝ) := by exact_mod_cast hPq
  have hQR : (Q : ℝ) * R.c = q * Dd * ((m : ℕ) : ℝ) := by exact_mod_cast hQq
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP1
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ1
  have pR : (0 : ℝ) < p := by exact_mod_cast hp
  have qR : (0 : ℝ) < q := by exact_mod_cast hq
  have WR : (0 : ℝ) < W := by exact_mod_cast hW
  have DR : (0 : ℝ) < Dd := by exact_mod_cast hD
  have aR : (0 : ℝ) < R.a := by exact_mod_cast ha
  have cR : (0 : ℝ) < R.c := by exact_mod_cast hc
  have bR : (0 : ℝ) < R.b := by exact_mod_cast R.pb
  set du : ℝ := (p : ℝ) / P with hdudef
  set dv : ℝ := (q : ℝ) / Q with hdvdef
  have hdu0 : 0 < du := by positivity
  have hdv0 : 0 < dv := by positivity
  have hPdu : (P : ℝ) * du = p := by rw [hdudef]; field_simp
  have hQdv : (Q : ℝ) * dv = q := by rw [hdvdef]; field_simp
  have hduW : du * W = R.a / ((m : ℕ) : ℝ) := by
    rw [hdudef, div_mul_eq_mul_div, div_eq_div_iff hPpos.ne' mR.ne']
    linarith [hPR]
  have hdvD : dv * Dd = R.c / ((m : ℕ) : ℝ) := by
    rw [hdvdef, div_mul_eq_mul_div, div_eq_div_iff hQpos.ne' mR.ne']
    linarith [hQR]
  have wn : ‖w‖ = W := by
    refine (sq_eq_sq₀ (norm_nonneg _) WR.le).mp ?_
    rw [← real_inner_self_eq_norm_sq, hw]
  have dn : ‖d‖ = Dd := by
    refine (sq_eq_sq₀ (norm_nonneg _) DR.le).mp ?_
    rw [← real_inner_self_eq_norm_sq, hd]
  have n_u : ‖du • w‖ = R.a / ((m : ℕ) : ℝ) := by
    rw [norm_smul, wn, Real.norm_of_nonneg hdu0.le]; exact hduW
  have n_wc : ‖dv • d‖ = R.c / ((m : ℕ) : ℝ) := by
    rw [norm_smul, dn, Real.norm_of_nonneg hdv0.le]; exact hdvD
  have n_uw : ‖du • w - dv • d‖ = R.b / ((m : ℕ) : ℝ) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sub_sq_real, n_u, n_wc, real_inner_smul_left, real_inner_smul_right, hwd]
    have e : du * (dv * ((W : ℝ) * Dd * (R.cos1 : ℝ))) = (du * W) * (dv * Dd) * (R.cos1 : ℝ) := by ring
    rw [e, hduW, hdvD, cos1_real]
    field_simp
    ring
  have sw1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have sw2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  have sw0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have dMa : dist ((Mq R m).pts 2) ((Mq R m).pts 1) = R.a / ((m : ℕ) : ℝ) := by
    rw [Mq_dist, sw1, sw2, R.ha]; ring
  have dMc : dist ((Mq R m).pts 2) ((Mq R m).pts 0) = R.c / ((m : ℕ) : ℝ) := by
    rw [Mq_dist, sw2, sw0, dist_comm, R.hc]; ring
  have dMb : dist ((Mq R m).pts 1) ((Mq R m).pts 0) = R.b / ((m : ℕ) : ℝ) := by
    rw [Mq_dist, sw1, sw0, R.hb]; ring
  have himg := rect_image_eq A w d h (s0 : ℝ) (t0 : ℝ) (p : ℝ) (q : ℝ) du dv P Q hdu0 hdv0 hPdu hQdv
  rw [himg]
  have hcr : cross2 (du • w) (dv • d) = (du * dv) * (w 0 * d 1 - w 1 * d 0) := by
    unfold cross2
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  have hdd : 0 < du * dv := by positivity
  rcases lt_or_gt_of_ne h with hneg | hpos
  · -- negative chart orientation: the cells are read with the two vectors exchanged
    have hK : 0 < cross2 (dv • d) (du • w) := by
      have : cross2 (dv • d) (du • w) = - cross2 (du • w) (dv • d) := by unfold cross2; ring
      rw [this, hcr]; nlinarith
    have hp0 : (finRotate 3).symm 0 = 2 := by decide
    have hp1 : (finRotate 3).symm 1 = 0 := by decide
    have hp2 : (finRotate 3).symm 2 = 1 := by decide
    have hs0 : ((finRotate 3).symm).symm 0 = 1 := by decide
    have hs1 : ((finRotate 3).symm).symm 1 = 2 := by decide
    have key := ld_rect_zero hK (A + (s0 : ℝ) • w + (t0 : ℝ) • d) (Mq R m) (finRotate 3).symm ?_ ?_ ?_
      (by rw [hs0]; decide) (by rw [hs1]; decide) Q P hQ1 hP1
    · rw [rectReg_swap]; exact key
    · rw [hp0, hp1, dMc]; exact n_wc
    · rw [hp0, hp2, dMa]; exact n_u
    · rw [hp1, hp2, dist_comm, dMb, norm_sub_rev]; exact n_uw
  · have hK : 0 < cross2 (du • w) (dv • d) := by rw [hcr]; positivity
    have hp0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
    have hp1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
    have hp2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
    exact ld_rect_zero hK (A + (s0 : ℝ) • w + (t0 : ℝ) • d) (Mq R m) (Equiv.swap 0 2)
      (by rw [hp0, hp1, dMa]; exact n_u) (by rw [hp0, hp2, dMc]; exact n_wc)
      (by rw [hp1, hp2, dMb]; exact n_uw) (by decide) (by decide) P Q hP1 hQ1

#print axioms Erdos634.Draft.Wk71.cld_chart_tile
#print axioms Erdos634.Draft.Wk71.cld_chart_rect

end Erdos634.Draft.Wk71
