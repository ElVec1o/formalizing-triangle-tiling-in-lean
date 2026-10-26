import Erdos634.Draft.L95CRatBase

/-!
# L95C RatBase2: `L22_K P` is a `RatSimDiss` for rational data (Lemma 2.2 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Lemma 2.2), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
-/

namespace Erdos634.L95C.Strips

open Erdos634.Geometry Erdos634.LaczL22 Erdos634.LaczL21 Erdos634.CertCoord Erdos634.L95C.L22 Erdos634.L95C.Gen Erdos634.L95C Erdos634.LaczL35
  Erdos634.LaczL37 Erdos634.LaczTrapChart EuclideanGeometry

theorem ratSimDiss_single' {Δ : Tri} (T : Tri) (h : RatSimTile Δ T) : RatSimDiss Δ T.carrier :=
  ⟨Unit, inferInstance, fun _ => T, Set.iUnion_const _, fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => h⟩

theorem sgq {R : RTri} {P : Par} (h : RatPar R P) :
    P.ca * P.q * P.sa * P.sb + P.cb * P.q * P.sa ^ 2 = P.q * P.sa * P.sg := by unfold Par.sg; ring

theorem RatPar.tile0 {R : RTri} {P : Par} (h : RatPar R P) :
    RatSimTile R.Δ (triN (L22_E P) (L22_B P) (L22_C P) (by
      have := L22_sf1 P; simp only [D3, det3] at this ⊢; intro hh; linarith)) := by
  obtain ⟨r, hr⟩ := h.hq.mul h.hsasb
  have hpos : 0 < P.q * (P.sa * P.sb) := by have := P.hq; have := P.hsa; have := P.hsb; positivity
  have hr0 : (0 : ℝ) ≤ r := by rw [← hr]; exact hpos.le
  refine ratsimtile_of_simto R _ _ _ _ (P.sa ^ 2) (P.sb ^ 2) (P.sg ^ 2) h.hprop1 h.hprop2 (L22_sim0 P) r ?_
  apply dist_q_of_dsq _ _ r hr0
  rw [rdsq_BC, ← hr]; ring

theorem RatPar.tile1 {R : RTri} {P : Par} (h : RatPar R P) :
    RatSimTile R.Δ (triN (L22_B P) (L22_F P) (L22_E P) (by
      have := L22_sf2 P; simp only [D3, det3] at this ⊢; intro hh; linarith)) := by
  obtain ⟨r, hr⟩ := h.dd_q
  have hpos : 0 < P.ca * P.q * P.sa * P.sb + P.cb * P.q * P.sa ^ 2 := by
    rw [sgq h]; have := P.hq; have := P.hsa; have := P.sg_pos; positivity
  have hr0 : (0 : ℝ) ≤ r := by rw [← hr]; exact hpos.le
  refine ratsimtile_of_simto R _ _ _ _ (P.sa ^ 2) (P.sb ^ 2) (P.sg ^ 2) h.hprop1 h.hprop2 (L22_sim1 P) r ?_
  apply dist_q_of_dsq _ _ r hr0
  rw [rdsq_FE, ← hr]

theorem parSet_one_eq (A w d : Plane) : parSet A w d 1 1 = trapPlane A w d 1 := by
  ext x
  simp only [parSet, trapPlane, Set.mem_setOf_eq]
  constructor
  · rintro ⟨s, t, h1, h2, h3, h4, h5⟩
    exact ⟨s, t, h3, h4, h1, by linarith, h5⟩
  · rintro ⟨s, t, h3, h4, h1, h2, h5⟩
    exact ⟨s, t, h1, by linarith, h3, h4, h5⟩

theorem RatPar.para {R : RTri} {P : Par} (h : RatPar R P) :
    RatSimDiss R.Δ (convexHull ℝ {pt (L22_A P), pt (L22_F P), pt (L22_E P), pt (L22_D P)}) := by
  have hF1 := L22_F1 P
  have hF2 := L22_Fy P
  have hA1 : (L22_A P).1 = 0 := rfl
  have hA2 : (L22_A P).2 = 0 := rfl
  have hfx := P.fx_pos
  obtain ⟨W, hW⟩ := h.fx_q
  obtain ⟨Dd, hDd⟩ := h.dd_q
  have hDpos : 0 < P.ca * P.q * P.sa * P.sb + P.cb * P.q * P.sa ^ 2 := by
    rw [sgq h]; have := P.hq; have := P.hsa; have := P.sg_pos; positivity
  have hW0 : (0 : ℝ) < W := by rw [← hW]; exact hfx
  have hD0 : (0 : ℝ) < Dd := by rw [← hDd]; exact hDpos
  have hWq : (0 : ℚ) < W := by exact_mod_cast hW0
  have hDq : (0 : ℚ) < Dd := by exact_mod_cast hD0
  set w : Plane := pt (L22_F P) - pt (L22_A P) with hw
  set d : Plane := pt (L22_D P) - pt (L22_A P) with hd
  have hwe : w = mkPt P.fx 0 := by
    rw [hw]; simp only [pt]; rw [mkPt_sub, hF1, hF2, hA1, hA2]; simp
  have hde : d = mkPt (L22_D P).1 (L22_D P).2 := by
    rw [hd]; simp only [pt]; rw [mkPt_sub, hA1, hA2]; simp
  have hwn : ‖w‖ = (W : ℝ) := by
    rw [hwe]; apply norm_mkPt_of _ _ _ (by exact_mod_cast hWq.le); rw [← hW]; ring
  have hD1 : (L22_D P).1 = P.cb * (P.ca * P.q * P.sa * P.sb + P.cb * P.q * P.sa ^ 2) := by
    simp only [L22_D]; ring
  have hdsq := rdsq_AD P
  have hdn : ‖d‖ = (Dd : ℝ) := by
    rw [hde]; apply norm_mkPt_of _ _ _ (by exact_mod_cast hDq.le)
    rw [← hDd]; simp only [dsq, hA1, hA2] at hdsq; nlinarith [hdsq]
  have hang : InnerProductGeometry.angle w d = cornerAngle (R.sw01.Δ.pts 1) (R.sw01.Δ.pts 0) (R.sw01.Δ.pts 2) := by
    have e1 : cornerAngle (R.sw01.Δ.pts 1) (R.sw01.Δ.pts 0) (R.sw01.Δ.pts 2) = vang R.sw01.Δ 0 := rfl
    rw [e1]
    apply angle_eq_of_cos (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)
      (by unfold vang; exact angle_nonneg _ _ _) (by unfold vang; exact angle_le_pi _ _ _)
    rw [InnerProductGeometry.cos_angle, RTri.cos_vang0]
    simp only [RTri.sw01]
    have hwn' : ‖mkPt P.fx 0‖ = (W : ℝ) := hwe ▸ hwn
    have hdn' : ‖mkPt (L22_D P).1 (L22_D P).2‖ = (Dd : ℝ) := hde ▸ hdn
    rw [hwe, hde, inner_mkPt, hwn', hdn', ← h.hcb]
    have hWr : (W : ℝ) = P.fx := by rw [hW]
    have hDr : (Dd : ℝ) = P.ca * P.q * P.sa * P.sb + P.cb * P.q * P.sa ^ 2 := by rw [hDd]
    rw [hWr, hDr, hD1]
    have : (0 : ℝ) < P.fx * (P.ca * P.q * P.sa * P.sb + P.cb * P.q * P.sa ^ 2) := by positivity
    rw [div_eq_iff this.ne']
    ring
  have key := lemma22_i R.sw01 (pt (L22_A P)) w d W Dd hWq hDq hwn hdn hang 1 1 one_pos one_pos
  have key' := RatSimDiss.relabel (Δ := R.Δ) (Equiv.swap 0 1) key
  simp only [Rat.cast_one] at key'
  rw [parSet_one_eq, hw, hd] at key'
  have hC : pt (L22_E P) - pt (L22_D P) = (1 : ℝ) • (pt (L22_F P) - pt (L22_A P)) := by
    have p1 := L22_par1 P
    have p2 := L22_par2 P
    simp only [pt]
    rw [mkPt_sub, mkPt_sub, one_smul]
    congr 1 <;> linarith
  have := trapPlane_eq_hull (pt (L22_A P)) (pt (L22_F P)) (pt (L22_E P)) (pt (L22_D P)) 1 one_pos hC
  rw [this] at key'
  exact key'

end Erdos634.L95C.Strips
