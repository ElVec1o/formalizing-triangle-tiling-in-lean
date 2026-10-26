import Erdos634.Draft.L95CFig4Br2
import Erdos634.Draft.LaczFormalTrapChart2
import Erdos634.Draft.LaczFormalL24Main

/-!
# L95C Fig4Br3: the trapezoid `G B C F` of Fig. 4 as a rational similar dissection (Stage C2 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2, Thm 2.4, Fig. 4), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
The scaled trapezoid `G B C F` (`G B || F C`, base angle `alpha` at `G`) is fed to the vertex form `LaczTrapChart.lemma22_ii_vert` of the rational Lemma 2.2(ii) for the label-swapped tile `R.sw01`
(base `|GB| = R.c lGB`, leg `|GF| = R.c`, `tau = (1 - a0^2)^2 / (a0^4 - a0^2 + 1)`), then relabelled back.
-/

namespace Erdos634.L95C.F4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.L95C.Gen Erdos634.LaczL22 Erdos634.LaczL21 Erdos634.LaczL35
  Erdos634.LaczTrapChart EuclideanGeometry

namespace Ctx

variable (X : Ctx)

theorem lGB_pos : (0 : ℚ) < lGB X.a0 := by
  have h0 : (0 : ℚ) < X.a0 := X.ha0q
  unfold lGB
  have : (0 : ℚ) < X.a0 ^ 4 - X.a0 ^ 2 + 1 := by nlinarith [sq_nonneg (X.a0 ^ 2 - 1 / 2)]
  positivity

theorem dQ_GB : dist (pt (sm X.ρ (F4_B X.s X.c))) (pt (sm X.ρ (F4_G X.s X.c))) = X.R.c * (lGB X.a0 : ℝ) := by
  apply X.dist_Q _ _ _ (lpos_GB X)
  rw [dsq_comm']; exact dsqX_GB X

theorem dQ_GF : dist (pt (sm X.ρ (F4_F X.s X.c))) (pt (sm X.ρ (F4_G X.s X.c))) = X.R.c * (lGF X.a0 : ℝ) := by
  apply X.dist_Q _ _ _ (lpos_GF X)
  rw [dsq_comm']; exact dsqX_GF X

theorem dQ_BF : dist (pt (sm X.ρ (F4_B X.s X.c))) (pt (sm X.ρ (F4_F X.s X.c))) ^ 2 = (X.R.c : ℝ) ^ 2 * (lBF X.a0 : ℝ) := by
  rw [dist_pt_sq, dsq_sm, dsqX_BF]
  have hs := X.s_pos; have hc := X.c_pos
  unfold Ctx.ρ
  field_simp
  ring

theorem cos_angle_BGF :
    Real.cos (∠ (pt (sm X.ρ (F4_B X.s X.c))) (pt (sm X.ρ (F4_G X.s X.c))) (pt (sm X.ρ (F4_F X.s X.c)))) = (2 - (X.a0 : ℝ) ^ 2) / 2 := by
  have h := law_cos (pt (sm X.ρ (F4_B X.s X.c))) (pt (sm X.ρ (F4_G X.s X.c))) (pt (sm X.ρ (F4_F X.s X.c)))
  simp only [← sq] at h
  rw [dQ_BF, dQ_GB, dQ_GF] at h
  have hRc : (0 : ℝ) < X.R.c := by exact_mod_cast X.R.pc
  have hGB : (0 : ℝ) < lGB X.a0 := by exact_mod_cast X.lGB_pos
  have ha : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  have hgb : (lGB X.a0 : ℝ) = ((X.a0 : ℝ) ^ 4 - (X.a0 : ℝ) ^ 2 + 1) / (X.a0 : ℝ) ^ 2 := by unfold lGB; push_cast; ring
  have hbf : (lBF X.a0 : ℝ) = (2 * (X.a0 : ℝ) ^ 8 - 5 * (X.a0 : ℝ) ^ 6 + 7 * (X.a0 : ℝ) ^ 4 - 4 * (X.a0 : ℝ) ^ 2 + 1) / (X.a0 : ℝ) ^ 4 := by
    unfold lBF; push_cast; ring
  have hgf : (lGF X.a0 : ℝ) = 1 := by unfold lGF; norm_num
  rw [hgf] at h
  rw [hbf, hgb] at h
  rw [hgb] at hGB
  have hden : 0 < (X.a0 : ℝ) ^ 4 - (X.a0 : ℝ) ^ 2 + 1 := by nlinarith [sq_nonneg ((X.a0 : ℝ) ^ 2 - 1 / 2)]
  field_simp at h
  set cs := Real.cos (∠ (pt (sm X.ρ (F4_B X.s X.c))) (pt (sm X.ρ (F4_G X.s X.c))) (pt (sm X.ρ (F4_F X.s X.c)))) with hcs
  have hD : 0 < (X.a0 : ℝ) ^ 2 * ((X.a0 : ℝ) ^ 4 - (X.a0 : ℝ) ^ 2 + 1) := by positivity
  have key : ((X.a0 : ℝ) ^ 2 * ((X.a0 : ℝ) ^ 4 - (X.a0 : ℝ) ^ 2 + 1)) * (2 * cs) =
      ((X.a0 : ℝ) ^ 2 * ((X.a0 : ℝ) ^ 4 - (X.a0 : ℝ) ^ 2 + 1)) * (2 - (X.a0 : ℝ) ^ 2) := by
    nlinarith [h]
  have := mul_left_cancel₀ hD.ne' key
  linarith


/-- The ratio `|FC| / |GB|` of the parallel sides. -/
def tq (a0 : ℚ) : ℚ := (1 - a0 ^ 2) ^ 2 / (a0 ^ 4 - a0 ^ 2 + 1)

theorem tq_pos : (0 : ℚ) < tq X.a0 := by
  have h0 : (0 : ℚ) < X.a0 := X.ha0q
  have hb : (0 : ℚ) < 1 - X.a0 ^ 2 := by nlinarith [X.ha1q]
  have : (0 : ℚ) < X.a0 ^ 4 - X.a0 ^ 2 + 1 := by nlinarith [sq_nonneg (X.a0 ^ 2 - 1 / 2)]
  unfold tq; positivity

theorem tq_cast : ((tq X.a0 : ℚ) : ℝ) = (1 - 4 * X.s ^ 2) ^ 2 / (16 * X.s ^ 4 - 4 * X.s ^ 2 + 1) := by
  unfold tq
  have h2 : (X.a0 : ℝ) = 2 * X.s := by unfold Ctx.s; ring
  push_cast
  rw [h2]
  have hden : 0 < 16 * X.s ^ 4 - 4 * X.s ^ 2 + 1 := by nlinarith [sq_nonneg (4 * X.s ^ 2 - 1 / 2)]
  have hden2 : (2 * X.s) ^ 4 - (2 * X.s) ^ 2 + 1 = 16 * X.s ^ 4 - 4 * X.s ^ 2 + 1 := by ring
  rw [hden2]
  congr 1; ring

theorem hang_BGF :
    ∠ (pt (sm X.ρ (F4_B X.s X.c))) (pt (sm X.ρ (F4_G X.s X.c))) (pt (sm X.ρ (F4_F X.s X.c))) = vang X.R.sw01.Δ 1 := by
  apply LaczL35.angle_eq_of_cos (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)
    (by unfold vang; exact EuclideanGeometry.angle_nonneg _ _ _) (by unfold vang; exact EuclideanGeometry.angle_le_pi _ _ _)
  rw [X.cos_angle_BGF, RTri.cos_vang1]
  have hRc : (0 : ℝ) < X.R.c := by exact_mod_cast X.R.pc
  have ha0 : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  have ha1 : (X.a0 : ℝ) < 1 := by exact_mod_cast X.ha1q
  have hb0 : 0 < 1 - (X.a0 : ℝ) ^ 2 := by nlinarith
  have hA' : (X.R.a : ℝ) = X.a0 * X.R.c := by exact_mod_cast X.hA
  have hB' : (X.R.b : ℝ) = (1 - (X.a0 : ℝ) ^ 2) * X.R.c := by exact_mod_cast X.hB
  simp only [RTri.sw01]
  rw [hA', hB']
  field_simp
  ring

theorem trap_ratsim :
    RatSimDiss X.R.Δ (convexHull ℝ {pt (sm X.ρ (F4_G X.s X.c)), pt (sm X.ρ (F4_B X.s X.c)), pt (sm X.ρ (F4_C X.s X.c)),
      pt (sm X.ρ (F4_F X.s X.c))}) := by
  have hRc : (0 : ℝ) < X.R.c := by exact_mod_cast X.R.pc
  have hgb := X.lGB_pos
  have hW : (0 : ℚ) < X.R.c * lGB X.a0 := mul_pos X.R.pc hgb
  have hD : (0 : ℚ) < X.R.c := X.R.pc
  have hwn : ‖pt (sm X.ρ (F4_B X.s X.c)) - pt (sm X.ρ (F4_G X.s X.c))‖ = (((X.R.c * lGB X.a0 : ℚ)) : ℝ) := by
    rw [← dist_eq_norm, X.dQ_GB]; push_cast; ring
  have hdn : ‖pt (sm X.ρ (F4_F X.s X.c)) - pt (sm X.ρ (F4_G X.s X.c))‖ = ((X.R.c : ℚ) : ℝ) := by
    rw [← dist_eq_norm, X.dQ_GF]; unfold lGF; push_cast; ring
  have hτ : tq X.a0 = tTau X.R.sw01.a X.R.sw01.b X.R.sw01.c (X.R.c * lGB X.a0) X.R.c := by
    have h0 : (0 : ℚ) < X.a0 := X.ha0q
    have hb : (0 : ℚ) < 1 - X.a0 ^ 2 := by nlinarith [X.ha1q]
    have hd : (0 : ℚ) < X.a0 ^ 4 - X.a0 ^ 2 + 1 := by nlinarith [sq_nonneg (X.a0 ^ 2 - 1 / 2)]
    have hc := X.R.pc
    have hd2 : (1 - X.a0 ^ 2 + X.a0 ^ 4) ≠ 0 := by nlinarith
    have hd3 : X.a0 ^ 4 - X.a0 ^ 2 + 1 ≠ 0 := hd.ne'
    simp only [tTau, RTri.sw01, X.hA, X.hB, tq, lGB]
    generalize hDd : X.a0 ^ 4 - X.a0 ^ 2 + 1 = D at *
    field_simp
    rw [← hDd]
    ring
  have hC : pt (sm X.ρ (F4_C X.s X.c)) - pt (sm X.ρ (F4_F X.s X.c)) =
      ((tq X.a0 : ℚ) : ℝ) • (pt (sm X.ρ (F4_B X.s X.c)) - pt (sm X.ρ (F4_G X.s X.c))) := by
    have hden : 0 < 16 * X.s ^ 4 - 4 * X.s ^ 2 + 1 := by nlinarith [sq_nonneg (4 * X.s ^ 2 - 1 / 2)]
    have hv : pt (F4_C X.s X.c) - pt (F4_F X.s X.c) =
        ((1 - 4 * X.s ^ 2) ^ 2 / (16 * X.s ^ 4 - 4 * X.s ^ 2 + 1)) • (pt (F4_B X.s X.c) - pt (F4_G X.s X.c)) := by
      simp only [pt]
      rw [mkPt_sub, mkPt_sub, mkPt_smul]
      congr 1
      · rw [div_mul_eq_mul_div, eq_div_iff hden.ne']
        simp only [F4_C, F4_F, F4_B, F4_G]; ring
      · rw [div_mul_eq_mul_div, eq_div_iff hden.ne']
        simp only [F4_C, F4_F, F4_B, F4_G]; ring
    rw [X.tq_cast, pt_sm, pt_sm, pt_sm, pt_sm, ← smul_sub, ← smul_sub, hv, smul_comm]
  have key := lemma22_ii_vert X.R.sw01 (pt (sm X.ρ (F4_G X.s X.c))) (pt (sm X.ρ (F4_B X.s X.c))) (pt (sm X.ρ (F4_C X.s X.c)))
    (pt (sm X.ρ (F4_F X.s X.c))) (X.R.c * lGB X.a0) X.R.c hW hD hwn hdn X.hang_BGF (tq X.a0) hτ X.tq_pos hC
  exact RatSimDiss.relabel (Δ := X.R.Δ) (Equiv.swap 0 1) key

end Ctx

end Erdos634.L95C.F4
