import Erdos634.Draft.L95CFig6Br1
import Erdos634.Draft.LaczFormalTrapChart2

/-!
# L95C Fig6Br2: tile, the two trapezoids and the assembly of the scaled Fig. 6 (Stage C3 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.5, Lemma 2.2, Fig. 6), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
Tile `A B C` (sides `c, a, b`); trapezoid `F D A C` (`FD || CA`, base `W = a + 2b`, leg `DA = c`, `tau = b / W`) by the vertex form of Lemma 2.2(ii) for `R.sw01`;
isosceles trapezoid `F C B E` (base `FC = a`, leg `FE = a`, top `BE = 2 FC`) by the vertex form of Lemma 2.2(iii) for `R.rot`; the union by `RatSimDiss.union`.
-/

namespace Erdos634.L95C.F6

open Erdos634.Geometry Erdos634.CertCoord Erdos634.L95C.Gen Erdos634.LaczL22 Erdos634.LaczL21 Erdos634.LaczL35 Erdos634.LaczL25
  Erdos634.LaczTrapChart EuclideanGeometry

theorem dist_of_dsq6 (p q : P2) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (h : dsq p q = ℓ ^ 2) : dist (pt p) (pt q) = ℓ := by
  have h1 := Erdos634.L95C.dist_pt_sq p q
  rw [h] at h1
  exact (sq_eq_sq₀ dist_nonneg hℓ).mp h1

theorem dsq_comm6 (p q : P2) : dsq p q = dsq q p := by simp only [dsq]; ring

theorem vec_smul6 {p q p' q' : P2} (t : ℝ) (h1 : p.1 - q.1 = t * (p'.1 - q'.1)) (h2 : p.2 - q.2 = t * (p'.2 - q'.2)) :
    pt p - pt q = t • (pt p' - pt q') := by
  simp only [pt]
  rw [mkPt_sub, mkPt_sub, mkPt_smul, h1, h2]

theorem F6_hB1 (P : Par6) : 0 ≤ D3 (F6_B P) (F6_E P) (F6_C P) := by
  have e : D3 (F6_B P) (F6_E P) (F6_C P) = (1 / 2) * P.r * P.sa ^ 2 * (P.l * P.sa + P.sa ^ 2) := by
    simp only [D3, det3, F6_B, F6_E, F6_C]; ring
  rw [e]; have := P.hr; have := P.hsa; have := P.hl; positivity

theorem F6_hC1 (P : Par6) : 0 ≤ D3 (F6_E P) (F6_F P) (F6_C P) := by
  have e : D3 (F6_E P) (F6_F P) (F6_C P) = (1 / 2) * P.l * P.r * P.sa ^ 3 := by
    simp only [D3, det3, F6_E, F6_F, F6_C]; ring
  rw [e]; have := P.hr; have := P.hsa; have := P.hl; positivity

theorem F6_hB2 (P : Par6) : 0 ≤ D3 (F6_F P) (F6_D P) (F6_C P) := by
  have e : D3 (F6_F P) (F6_D P) (F6_C P) = (1 / 2) * P.d * P.l * P.r * P.sa := by
    simp only [D3, det3, F6_F, F6_D, F6_C, Par6.d]; ring
  rw [e]; have := P.hr; have := P.hsa; have := P.hl; have := P.d_pos; positivity

theorem F6_hC2 (P : Par6) : 0 ≤ D3 (F6_D P) (F6_A P) (F6_C P) := by
  have e : D3 (F6_D P) (F6_A P) (F6_C P) = (1 / 2) * P.l * P.r * P.sa * (P.sa * P.sb) := by
    simp only [D3, det3, F6_D, F6_A, F6_C]; ring
  rw [e]; have := P.hr; have := P.hsa; have := P.hl; have := P.hsb; positivity

namespace Ctx

variable (X : Ctx)

theorem c_nn : 0 ≤ X.c := X.c_pos.le
theorem cu_nn : 0 ≤ X.c * X.u := (mul_pos X.c_pos X.u_pos).le
theorem cv_nn : 0 ≤ X.c * X.v := (mul_pos X.c_pos X.v_pos).le

theorem tile0 : RatSimTile X.R.Δ (tri (sm X.ρ (F6_A X.P)) (sm X.ρ (F6_B X.P)) (sm X.ρ (F6_C X.P))
    (tri_sm_pos X.ρ_pos.ne' (F6_pos X.P 0))) := by
  refine ratSimTile_of_sq X.R _ 1 1 one_pos ?_ ?_ ?_
  · show dist (pt (sm X.ρ (F6_A X.P))) (pt (sm X.ρ (F6_B X.P))) ^ 2 = _
    rw [Erdos634.L95C.dist_pt_sq, X.dsq_AB]
    simp only [Equiv.Perm.coe_one, id_eq]
    rw [X.R.hc]; unfold Ctx.c; push_cast; ring
  · show dist (pt (sm X.ρ (F6_B X.P))) (pt (sm X.ρ (F6_C X.P))) ^ 2 = _
    rw [Erdos634.L95C.dist_pt_sq, X.dsq_BC]
    simp only [Equiv.Perm.coe_one, id_eq]
    rw [X.R.ha, X.ha]; push_cast; ring
  · show dist (pt (sm X.ρ (F6_C X.P))) (pt (sm X.ρ (F6_A X.P))) ^ 2 = _
    rw [Erdos634.L95C.dist_pt_sq, X.dsq_CA]
    simp only [Equiv.Perm.coe_one, id_eq]
    rw [X.R.hb, X.hb]; push_cast; ring

theorem hW6 : ((X.R.a + 2 * X.R.b : ℚ) : ℝ) = X.c * (X.u + 2 * X.v) := by
  push_cast; rw [X.ha, X.hb]; ring

theorem trapD : RatSimDiss X.R.Δ (convexHull ℝ {pt (sm X.ρ (F6_D X.P)), pt (sm X.ρ (F6_F X.P)),
    pt (sm X.ρ (F6_C X.P)), pt (sm X.ρ (F6_A X.P))}) := by
  have hRa := X.R.pa
  have hRb := X.R.pb
  have hu := X.u_pos
  have hv := X.v_pos
  have hc := X.c_pos
  obtain ⟨W, hWdef⟩ : ∃ W : ℚ, W = X.R.a + 2 * X.R.b := ⟨_, rfl⟩
  have hW : 0 < W := by rw [hWdef]; positivity
  obtain ⟨τq, hτdef⟩ : ∃ τq : ℚ, τq = X.R.b / W := ⟨_, rfl⟩
  have hτW : τq * W = X.R.b := by rw [hτdef]; field_simp
  have hτ0 : 0 < τq := by rw [hτdef]; positivity
  have hWr : (W : ℝ) = X.c * (X.u + 2 * X.v) := by rw [hWdef]; exact X.hW6
  have hnn : 0 ≤ X.c * (X.u + 2 * X.v) := by positivity
  have hwn : ‖pt (sm X.ρ (F6_F X.P)) - pt (sm X.ρ (F6_D X.P))‖ = (W : ℝ) := by
    rw [← dist_eq_norm, hWr]
    exact dist_of_dsq6 _ _ _ hnn X.dsq_FD
  have hFA : dist (pt (sm X.ρ (F6_F X.P))) (pt (sm X.ρ (F6_A X.P))) = X.c * 1 :=
    dist_of_dsq6 _ _ _ (by positivity) X.dsq_FA
  have hDA : dist (pt (sm X.ρ (F6_A X.P))) (pt (sm X.ρ (F6_D X.P))) = X.c * 1 :=
    dist_of_dsq6 _ _ _ (by positivity) (by rw [dsq_comm6]; exact X.dsq_DA)
  have hFD : dist (pt (sm X.ρ (F6_F X.P))) (pt (sm X.ρ (F6_D X.P))) = X.c * (X.u + 2 * X.v) :=
    dist_of_dsq6 _ _ _ hnn X.dsq_FD
  have hdn : ‖pt (sm X.ρ (F6_A X.P)) - pt (sm X.ρ (F6_D X.P))‖ = ((X.R.c : ℚ) : ℝ) := by
    rw [← dist_eq_norm, hDA]; unfold Ctx.c; ring
  have hang : ∠ (pt (sm X.ρ (F6_F X.P))) (pt (sm X.ρ (F6_D X.P))) (pt (sm X.ρ (F6_A X.P))) = vang X.R.sw01.Δ 1 := by
    apply LaczL35.angle_eq_of_cos (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)
      (by unfold vang; exact EuclideanGeometry.angle_nonneg _ _ _) (by unfold vang; exact EuclideanGeometry.angle_le_pi _ _ _)
    rw [RTri.cos_vang1]
    have law := law_cos (pt (sm X.ρ (F6_F X.P))) (pt (sm X.ρ (F6_D X.P))) (pt (sm X.ρ (F6_A X.P)))
    rw [hFA, hFD, hDA] at law
    set cs' := Real.cos (∠ (pt (sm X.ρ (F6_F X.P))) (pt (sm X.ρ (F6_D X.P))) (pt (sm X.ρ (F6_A X.P)))) with hcs'
    have hpos : 0 < X.c ^ 2 * (X.u + 2 * X.v) := by positivity
    have key : (X.c ^ 2 * (X.u + 2 * X.v)) * (2 * cs') = (X.c ^ 2 * (X.u + 2 * X.v)) * (X.u + 2 * X.v) := by
      linear_combination law
    have h2 := mul_left_cancel₀ hpos.ne' key
    simp only [RTri.sw01]
    rw [X.ha, X.hb]
    have hcc : ((X.R.c : ℚ) : ℝ) = X.c := rfl
    rw [hcc]
    have hh : X.c ^ 2 * (X.u ^ 2 + X.u * X.v + X.v ^ 2) = X.c ^ 2 := by rw [X.huv]; ring
    have e : cs' = (X.u + 2 * X.v) / 2 := by linarith
    rw [e]
    field_simp
    nlinarith [hh]
  have hτ : τq = tTau X.R.sw01.a X.R.sw01.b X.R.sw01.c W X.R.c := tau_sw01 X.R X.hγ W τq hWdef hτdef
  have hτr : (τq : ℝ) * (X.c * (X.u + 2 * X.v)) = X.c * X.v := by
    rw [← hWr, ← X.hb]; exact_mod_cast hτW
  have hC : pt (sm X.ρ (F6_C X.P)) - pt (sm X.ρ (F6_A X.P)) =
      (τq : ℝ) • (pt (sm X.ρ (F6_F X.P)) - pt (sm X.ρ (F6_D X.P))) := by
    apply vec_smul6
    · rw [X.smC, X.smA, X.smF, X.smD]; simp only [QC6, Ctx.QA, Ctx.QF, Ctx.QD]; linear_combination hτr
    · rw [X.smC, X.smA, X.smF, X.smD]; simp only [QC6, Ctx.QA, Ctx.QF, Ctx.QD]; ring
  have key := lemma22_ii_vert X.R.sw01 (pt (sm X.ρ (F6_D X.P))) (pt (sm X.ρ (F6_F X.P))) (pt (sm X.ρ (F6_C X.P)))
    (pt (sm X.ρ (F6_A X.P))) W X.R.c hW X.R.pc hwn hdn hang τq hτ hτ0 hC
  exact RatSimDiss.relabel (Δ := X.R.Δ) (Equiv.swap 0 1) key

theorem trapB : RatSimDiss X.R.Δ (convexHull ℝ {pt (sm X.ρ (F6_F X.P)), pt (sm X.ρ (F6_C X.P)),
    pt (sm X.ρ (F6_B X.P)), pt (sm X.ρ (F6_E X.P))}) := by
  have hRa := X.R.pa
  have hu := X.u_pos
  have hc := X.c_pos
  have hτI : tTauI X.R.rot.a X.R.rot.b X.R.rot.c X.R.a X.R.a = 2 := tauI_rot X.R X.hγ
  have hcu : 0 ≤ X.c * X.u := X.cu_nn
  have hCF : dist (pt (sm X.ρ (F6_C X.P))) (pt (sm X.ρ (F6_F X.P))) = X.c * X.u :=
    dist_of_dsq6 _ _ _ hcu (by rw [dsq_comm6]; exact X.dsq_FC)
  have hEF : dist (pt (sm X.ρ (F6_E X.P))) (pt (sm X.ρ (F6_F X.P))) = X.c * X.u :=
    dist_of_dsq6 _ _ _ hcu X.dsq_EF
  have hCE : dist (pt (sm X.ρ (F6_C X.P))) (pt (sm X.ρ (F6_E X.P))) ^ 2 = 3 * (X.c * X.u) ^ 2 := by
    rw [Erdos634.L95C.dist_pt_sq, X.dsq_CE]
  have hwn : ‖pt (sm X.ρ (F6_C X.P)) - pt (sm X.ρ (F6_F X.P))‖ = ((X.R.a : ℚ) : ℝ) := by
    rw [← dist_eq_norm, hCF, X.ha]
  have hdn : ‖pt (sm X.ρ (F6_E X.P)) - pt (sm X.ρ (F6_F X.P))‖ = ((X.R.a : ℚ) : ℝ) := by
    rw [← dist_eq_norm, hEF, X.ha]
  have hang : ∠ (pt (sm X.ρ (F6_C X.P))) (pt (sm X.ρ (F6_F X.P))) (pt (sm X.ρ (F6_E X.P))) = vang X.R.rot.Δ 1 := by
    apply LaczL35.angle_eq_of_cos (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)
      (by unfold vang; exact EuclideanGeometry.angle_nonneg _ _ _) (by unfold vang; exact EuclideanGeometry.angle_le_pi _ _ _)
    rw [RTri.cos_vang1]
    have law := law_cos (pt (sm X.ρ (F6_C X.P))) (pt (sm X.ρ (F6_F X.P))) (pt (sm X.ρ (F6_E X.P)))
    simp only [← sq] at law
    rw [hCE, hCF, hEF] at law
    set cs' := Real.cos (∠ (pt (sm X.ρ (F6_C X.P))) (pt (sm X.ρ (F6_F X.P))) (pt (sm X.ρ (F6_E X.P)))) with hcs'
    have hpos : 0 < (X.c * X.u) ^ 2 := by positivity
    have key : (X.c * X.u) ^ 2 * (2 * cs') = (X.c * X.u) ^ 2 * (-1) := by linear_combination law
    have h2 := mul_left_cancel₀ hpos.ne' key
    have e : cs' = -1 / 2 := by linarith
    simp only [RTri.rot]
    rw [e]
    have hγR : (X.R.a : ℝ) ^ 2 + X.R.a * X.R.b + X.R.b ^ 2 = (X.R.c : ℝ) ^ 2 := by exact_mod_cast X.hγ
    have ha0 : (X.R.a : ℝ) ≠ 0 := by exact_mod_cast hRa.ne'
    have hb0 : (X.R.b : ℝ) ≠ 0 := by exact_mod_cast X.R.pb.ne'
    field_simp
    nlinarith [hγR]
  have hC : pt (sm X.ρ (F6_B X.P)) - pt (sm X.ρ (F6_E X.P)) =
      ((tTauI X.R.rot.a X.R.rot.b X.R.rot.c X.R.a X.R.a : ℚ) : ℝ) •
        (pt (sm X.ρ (F6_C X.P)) - pt (sm X.ρ (F6_F X.P))) := by
    rw [hτI]
    push_cast
    apply vec_smul6
    · rw [X.smB, X.smE, X.smC, X.smF]; simp only [QC6, Ctx.QB, Ctx.QE, Ctx.QF]; ring
    · rw [X.smB, X.smE, X.smC, X.smF]; simp only [QC6, Ctx.QB, Ctx.QE, Ctx.QF]; ring
  have key := lemma22_iii_vert X.R.rot (pt (sm X.ρ (F6_F X.P))) (pt (sm X.ρ (F6_C X.P))) (pt (sm X.ρ (F6_B X.P)))
    (pt (sm X.ρ (F6_E X.P))) X.R.a X.R.a hRa hRa hwn hdn hang (by rw [hτI]; norm_num) hC
  exact RatSimDiss.relabel (Δ := X.R.Δ) (finRotate 3) key

end Ctx

end Erdos634.L95C.F6
