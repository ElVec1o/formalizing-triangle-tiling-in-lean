import Erdos634.Draft.L95CFig7SBr1
import Erdos634.Draft.LaczFormalL30All
import Erdos634.PlacementCompletenessR

/-!
# L95C Fig7SBr2: trapezoid, assembly and the second picture of Fig. 7 as the printed case `(2 alpha, 2 beta, alpha + beta)` of Theorem 2.5 (Stage C5 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.5, Lemma 2.2, Fig. 7), Beeson (arXiv 1206.2229), Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
Tiles `tile0..tile2`; the trapezoid `B0 Zp Z L1` (`B0 Zp || L1 Z`, base `W = a^2 (a + 2b)`, leg `|B0 L1| = a c (a - b)`, `tau = b (2a + b) / (a (a + 2b))`, angle `beta` at `B0`) by the vertex form of Lemma 2.2(ii)
for `R` itself; union by `RatSimDiss.union`; target `ap B0 R` with angles `2 alpha, 2 beta, alpha + beta`.  `theta_bridge_lt` has the conclusion of `LaczL30.theta_lt` (`b < a`), `theta_bridge_all` that of `LaczL30.theta_all`.
-/

namespace Erdos634.L95C.S7

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom Erdos634.AreaDet Erdos634.L95C.Gen Erdos634.LaczL22 Erdos634.LaczL21 Erdos634.LaczL35
  Erdos634.LaczTrapChart EuclideanGeometry


theorem dist_of_dsq7 (p q : P2) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (h : dsq p q = ℓ ^ 2) : dist (pt p) (pt q) = ℓ := by
  have h1 := Erdos634.L95C.dist_pt_sq p q
  rw [h] at h1
  exact (sq_eq_sq₀ dist_nonneg hℓ).mp h1

theorem vec_smul7 {p q p' q' : P2} (t : ℝ) (h1 : p.1 - q.1 = t * (p'.1 - q'.1)) (h2 : p.2 - q.2 = t * (p'.2 - q'.2)) :
    pt p - pt q = t • (pt p' - pt q') := by
  simp only [pt]
  rw [mkPt_sub, mkPt_sub, mkPt_smul, h1, h2]

theorem ratSimDiss_single7 {Δ : Tri} (T : Tri) (h : RatSimTile Δ T) : RatSimDiss Δ T.carrier :=
  ⟨Unit, inferInstance, fun _ => T, Set.iUnion_const _, fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => h⟩

theorem isRat3 (T : Tri) (q01 q12 q20 : ℚ) (h01 : dist (T.pts 0) (T.pts 1) = q01) (h12 : dist (T.pts 1) (T.pts 2) = q12)
    (h20 : dist (T.pts 2) (T.pts 0) = q20) : IsRationalTri T := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨0, by simp⟩
  · exact ⟨q01, h01⟩
  · exact ⟨q20, by rw [dist_comm]; exact h20⟩
  · exact ⟨q01, by rw [dist_comm]; exact h01⟩
  · exact ⟨0, by simp⟩
  · exact ⟨q12, h12⟩
  · exact ⟨q20, h20⟩
  · exact ⟨q12, by rw [dist_comm]; exact h12⟩
  · exact ⟨0, by simp⟩

theorem dsq7_ZpL1 (P : Par7) : dsq (S7_Zp P) (S7_L1 P) = 7*P.a^4*P.b^2 + P.a^3*P.b^3 + P.a^2*P.b^4 := by
  simp only [dsq, S7_Zp, S7_L1]
  linear_combination (9*P.a^4*P.b^2/4) * P.hr3

theorem trapP1 (a b c : ℝ) (hc : c ^ 2 - (a ^ 2 + a * b + b ^ 2) = 0) :
    ((a^3 + 2*a^2*b) ^ 2 + (a^2*c - a*b*c) ^ 2 - (7*a^4*b^2 + a^3*b^3 + a^2*b^4)) * ((a) * (c))
      = (a^3 + 2*a^2*b) * (a^2*c - a*b*c) * ((a) ^ 2 + (c) ^ 2 - (b) ^ 2) := by
  linear_combination (-3*a^4*b*c + 3*a^3*b^2*c) * hc


theorem tgtP3 (a b c : ℝ) (hc : c ^ 2 - (a ^ 2 + a * b + b ^ 2) = 0) :
    ((c^3) ^ 2 + (2*a*b*c + b^2*c) ^ 2 - (a^2*c + 2*a*b*c) ^ 2) * c ^ 2 = (c^3) * (2*a*b*c + b^2*c) * ((a + 2 * b) ^ 2 - 2 * c ^ 2) := by
  linear_combination (a^2*c^4 + 5*a*b*c^4 + 3*b^2*c^4 + c^6) * hc

theorem tgtP2 (a b c : ℝ) (hc : c ^ 2 - (a ^ 2 + a * b + b ^ 2) = 0) :
    ((a^2*c + 2*a*b*c) ^ 2 + (c^3) ^ 2 - (2*a*b*c + b^2*c) ^ 2) * c ^ 2 = (a^2*c + 2*a*b*c) * (c^3) * ((2 * a + b) ^ 2 - 2 * c ^ 2) := by
  linear_combination (3*a^2*c^4 + 5*a*b*c^4 + b^2*c^4 + c^6) * hc

theorem tgtP4 (a b c : ℝ) (hc : c ^ 2 - (a ^ 2 + a * b + b ^ 2) = 0) :
    (2*a*b*c + b^2*c) ^ 2 + (a^2*c + 2*a*b*c) ^ 2 - (c^3) ^ 2 = (2*a*b*c + b^2*c) * (a^2*c + 2*a*b*c) := by
  linear_combination (-a^2*c^2 - a*b*c^2 - b^2*c^2 - c^4) * hc

namespace Ctx

variable (X : Ctx)

theorem hcR : (X.R.c : ℝ) ^ 2 - ((X.R.a : ℝ) ^ 2 + (X.R.a : ℝ) * (X.R.b : ℝ) + (X.R.b : ℝ) ^ 2) = 0 := by
  have h := X.hc; rw [X.Pa, X.Pb] at h; exact h

theorem W_pos : (0 : ℚ) < X.R.a ^ 2 * (X.R.a + 2 * X.R.b) := by have := X.R.pa; have := X.R.pb; positivity
theorem Dd_pos : (0 : ℚ) < X.R.a * X.R.c * (X.R.a - X.R.b) := by
  have h1 := X.R.pc
  have h2 := X.R.pa
  have : (0 : ℚ) < X.R.a - X.R.b := by linarith [X.hba]
  positivity

theorem dBZ : dist (pt (S7_B0 X.P)) (pt (S7_Zp X.P)) = ((X.R.a ^ 2 * (X.R.a + 2 * X.R.b) : ℚ) : ℝ) :=
  dist_of_dsq7 _ _ _ (by exact_mod_cast X.W_pos.le)
    (by rw [dsq7_B0Zp X.P (X.R.c : ℝ) X.hc]; simp only [Ctx.Pa, Ctx.Pb]; push_cast; ring)

theorem dLB : dist (pt (S7_L1 X.P)) (pt (S7_B0 X.P)) = ((X.R.a * X.R.c * (X.R.a - X.R.b) : ℚ) : ℝ) :=
  dist_of_dsq7 _ _ _ (by exact_mod_cast X.Dd_pos.le)
    (by rw [dsq7_L1B0 X.P (X.R.c : ℝ) X.hc]; simp only [Ctx.Pa, Ctx.Pb]; push_cast; ring)

theorem cos_ZBL : Real.cos (∠ (pt (S7_Zp X.P)) (pt (S7_B0 X.P)) (pt (S7_L1 X.P))) =
    ((X.R.a : ℝ) ^ 2 + (X.R.c : ℝ) ^ 2 - (X.R.b : ℝ) ^ 2) / (2 * X.R.a * X.R.c) := by
  have law := law_cos (pt (S7_Zp X.P)) (pt (S7_B0 X.P)) (pt (S7_L1 X.P))
  simp only [← sq] at law
  have hD : dist (pt (S7_Zp X.P)) (pt (S7_L1 X.P)) ^ 2 = 7*X.P.a^4*X.P.b^2 + X.P.a^3*X.P.b^3 + X.P.a^2*X.P.b^4 := by
    rw [Erdos634.L95C.dist_pt_sq, dsq7_ZpL1]
  have h1 : dist (pt (S7_Zp X.P)) (pt (S7_B0 X.P)) = ((X.R.a ^ 2 * (X.R.a + 2 * X.R.b) : ℚ) : ℝ) := by rw [dist_comm]; exact X.dBZ
  rw [hD, h1, X.dLB] at law
  simp only [Ctx.Pa, Ctx.Pb] at law
  set cs' := Real.cos (∠ (pt (S7_Zp X.P)) (pt (S7_B0 X.P)) (pt (S7_L1 X.P))) with hcs'
  have hP1 := trapP1 (X.R.a : ℝ) (X.R.b : ℝ) (X.R.c : ℝ) X.hcR
  have hW : (0 : ℝ) < (X.R.a : ℝ) ^ 2 * ((X.R.a : ℝ) + 2 * X.R.b) := by
    have := X.R.pa; have := X.R.pb
    have h1 : (0 : ℝ) < X.R.a := by exact_mod_cast X.R.pa
    have h2 : (0 : ℝ) < X.R.b := by exact_mod_cast X.R.pb
    positivity
  have hD' : (0 : ℝ) < (X.R.a : ℝ) * X.R.c * ((X.R.a : ℝ) - X.R.b) := by exact_mod_cast X.Dd_pos
  have ha : (0 : ℝ) < X.R.a := by exact_mod_cast X.R.pa
  have hc : (0 : ℝ) < X.R.c := by exact_mod_cast X.R.pc
  push_cast at law
  have hWD : (0 : ℝ) < ((X.R.a : ℝ) ^ 2 * ((X.R.a : ℝ) + 2 * X.R.b)) * ((X.R.a : ℝ) * X.R.c * ((X.R.a : ℝ) - X.R.b)) := by positivity
  have key : (((X.R.a : ℝ) ^ 2 * ((X.R.a : ℝ) + 2 * X.R.b)) * ((X.R.a : ℝ) * X.R.c * ((X.R.a : ℝ) - X.R.b)) * (X.R.a * X.R.c)) * (2 * cs') =
      ((X.R.a : ℝ) ^ 2 * ((X.R.a : ℝ) + 2 * X.R.b)) * ((X.R.a : ℝ) * X.R.c * ((X.R.a : ℝ) - X.R.b)) * ((X.R.a : ℝ) ^ 2 + (X.R.c : ℝ) ^ 2 - (X.R.b : ℝ) ^ 2) := by
    linear_combination ((X.R.a : ℝ) * X.R.c) * law + hP1
  rw [eq_div_iff (by positivity)]
  apply mul_left_cancel₀ hWD.ne'
  linear_combination key

theorem hang_ZBL : ∠ (pt (S7_Zp X.P)) (pt (S7_B0 X.P)) (pt (S7_L1 X.P)) = vang X.R.Δ 1 := by
  apply LaczL35.angle_eq_of_cos (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)
    (by unfold vang; exact EuclideanGeometry.angle_nonneg _ _ _) (by unfold vang; exact EuclideanGeometry.angle_le_pi _ _ _)
  rw [X.cos_ZBL, RTri.cos_vang1]

theorem hτ_S (τq : ℚ) (hτdef : τq = X.R.b * (2 * X.R.a + X.R.b) / (X.R.a * (X.R.a + 2 * X.R.b))) :
    τq = tTau X.R.a X.R.b X.R.c (X.R.a ^ 2 * (X.R.a + 2 * X.R.b)) (X.R.a * X.R.c * (X.R.a - X.R.b)) := by
  have ha := X.R.pa.ne'
  have hb := X.R.pb.ne'
  have hc := X.R.pc.ne'
  have ht : X.R.a + 2 * X.R.b ≠ 0 := by have := X.R.pa; have := X.R.pb; positivity
  have ht2 : X.R.a + X.R.b * 2 ≠ 0 := by have := X.R.pa; have := X.R.pb; positivity
  have hγ := X.hγ
  simp only [tTau]
  rw [hτdef]
  field_simp
  linear_combination (-(X.R.a - X.R.b)) * hγ

theorem trap_ratsim : RatSimDiss X.R.Δ (convexHull ℝ {pt (S7_B0 X.P), pt (S7_Zp X.P), pt (S7_Z X.P), pt (S7_L1 X.P)}) := by
  have hW := X.W_pos
  have hD := X.Dd_pos
  have hwn : ‖pt (S7_Zp X.P) - pt (S7_B0 X.P)‖ = ((X.R.a ^ 2 * (X.R.a + 2 * X.R.b) : ℚ) : ℝ) := by
    rw [← dist_eq_norm, dist_comm]; exact X.dBZ
  have hdn : ‖pt (S7_L1 X.P) - pt (S7_B0 X.P)‖ = ((X.R.a * X.R.c * (X.R.a - X.R.b) : ℚ) : ℝ) := by
    rw [← dist_eq_norm]; exact X.dLB
  have ha := X.R.pa
  have hb := X.R.pb
  have ht : (0 : ℚ) < X.R.a + 2 * X.R.b := by positivity
  obtain ⟨τq, hτdef⟩ : ∃ τq : ℚ, τq = X.R.b * (2 * X.R.a + X.R.b) / (X.R.a * (X.R.a + 2 * X.R.b)) := ⟨_, rfl⟩
  have hτpos : 0 < τq := by rw [hτdef]; positivity
  have hτ := X.hτ_S τq hτdef
  have hC : pt (S7_Z X.P) - pt (S7_L1 X.P) = (τq : ℝ) • (pt (S7_Zp X.P) - pt (S7_B0 X.P)) := by
    have hτr : (τq : ℝ) = (X.R.b : ℝ) * (2 * (X.R.a : ℝ) + X.R.b) / ((X.R.a : ℝ) * ((X.R.a : ℝ) + 2 * X.R.b)) := by
      rw [hτdef]; push_cast; ring
    have ha' : (X.R.a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    have ht' : (X.R.a : ℝ) + 2 * X.R.b ≠ 0 := by exact_mod_cast ht.ne'
    apply vec_smul7
    · simp only [S7_Z, S7_L1, S7_Zp, S7_B0, Ctx.Pa, Ctx.Pb]; rw [hτr]; field_simp; ring
    · simp only [S7_Z, S7_L1, S7_Zp, S7_B0, Ctx.Pa, Ctx.Pb]; rw [hτr]; field_simp; ring
  have key := lemma22_ii_vert X.R (pt (S7_B0 X.P)) (pt (S7_Zp X.P)) (pt (S7_Z X.P)) (pt (S7_L1 X.P))
    (X.R.a ^ 2 * (X.R.a + 2 * X.R.b)) (X.R.a * X.R.c * (X.R.a - X.R.b)) hW hD hwn hdn X.hang_ZBL τq hτ hτpos hC
  exact key

theorem cs_trap : (S7_tl X.P 3).carrier ∪ (S7_tl X.P 4).carrier =
    convexHull ℝ {pt (S7_B0 X.P), pt (S7_Zp X.P), pt (S7_Z X.P), pt (S7_L1 X.P)} := by
  have hq := hull_quad_eq (S7_pos X.P 3) (S7_pos X.P 4) (S7_hB X.P) (S7_hC X.P)
  exact hq.symm

theorem dj (i j : Fin 5) (h : i ≠ j) : Disjoint (interior (S7_tl X.P i).carrier) (interior (S7_tl X.P j).carrier) :=
  (S7_tiling X.P).2 h

theorem cl (i : Fin 5) : IsClosed (S7_tl X.P i).carrier := (S7_tl X.P i).isCompact.isClosed

theorem ratsim_all : RatSimDiss X.R.Δ ((((S7_tl X.P 3).carrier ∪ (S7_tl X.P 4).carrier) ∪ (S7_tl X.P 0).carrier ∪ (S7_tl X.P 1).carrier) ∪ (S7_tl X.P 2).carrier) := by
  have H : RatSimDiss X.R.Δ ((S7_tl X.P 3).carrier ∪ (S7_tl X.P 4).carrier) := by rw [X.cs_trap]; exact X.trap_ratsim
  have t0 : RatSimDiss X.R.Δ (S7_tl X.P 0).carrier := ratSimDiss_single7 _ X.tile0
  have t1 : RatSimDiss X.R.Δ (S7_tl X.P 1).carrier := ratSimDiss_single7 _ X.tile1
  have t2 : RatSimDiss X.R.Δ (S7_tl X.P 2).carrier := ratSimDiss_single7 _ X.tile2
  have c43 : IsClosed ((S7_tl X.P 3).carrier ∪ (S7_tl X.P 4).carrier) := (X.cl 3).union (X.cl 4)
  have d43 : ∀ k : Fin 5, k ≠ 3 → k ≠ 4 → Disjoint (interior ((S7_tl X.P 3).carrier ∪ (S7_tl X.P 4).carrier)) (interior (S7_tl X.P k).carrier) :=
    fun k h4 h3 => disjoint_interior_union' (X.cl 3) (X.dj 3 k (Ne.symm h4)) (X.dj 4 k (Ne.symm h3))
  have s1 := RatSimDiss.union H t0 (d43 0 (by decide) (by decide))
  have A1 : ∀ k : Fin 5, k ≠ 3 → k ≠ 4 → k ≠ 0 →
      Disjoint (interior (((S7_tl X.P 3).carrier ∪ (S7_tl X.P 4).carrier) ∪ (S7_tl X.P 0).carrier)) (interior (S7_tl X.P k).carrier) :=
    fun k h4 h3 h0 => disjoint_interior_union' c43 (d43 k h4 h3) (X.dj 0 k (Ne.symm h0))
  have s2 := RatSimDiss.union s1 t1 (A1 1 (by decide) (by decide) (by decide))
  have c1 := c43.union (X.cl 0)
  have A2 : ∀ k : Fin 5, k ≠ 3 → k ≠ 4 → k ≠ 0 → k ≠ 1 →
      Disjoint (interior ((((S7_tl X.P 3).carrier ∪ (S7_tl X.P 4).carrier) ∪ (S7_tl X.P 0).carrier) ∪ (S7_tl X.P 1).carrier)) (interior (S7_tl X.P k).carrier) :=
    fun k h4 h3 h0 h1 => disjoint_interior_union' c1 (A1 k h4 h3 h0) (X.dj 1 k (Ne.symm h1))
  exact RatSimDiss.union s2 t2 (A2 2 (by decide) (by decide) (by decide) (by decide))

theorem union_eq : ((((S7_tl X.P 3).carrier ∪ (S7_tl X.P 4).carrier) ∪ (S7_tl X.P 0).carrier ∪ (S7_tl X.P 1).carrier) ∪ (S7_tl X.P 2).carrier) =
    (S7_T X.P).carrier := by
  rw [← (S7_tiling X.P).1]
  ext x
  simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
  try simp [Fin.exists_fin_succ]
  try tauto

theorem T_ratsim : RatSimDiss X.R.Δ (S7_T X.P).carrier := by
  rw [← X.union_eq]; exact X.ratsim_all

theorem sU_pos : (0 : ℚ) < X.R.a * X.R.c * (X.R.a + 2 * X.R.b) := by have := X.R.pa; have := X.R.pb; have := X.R.pc; positivity
theorem sV_pos : (0 : ℚ) < X.R.c ^ 3 := by have := X.R.pc; positivity
theorem sW_pos : (0 : ℚ) < X.R.b * X.R.c * (2 * X.R.a + X.R.b) := by have := X.R.pa; have := X.R.pb; have := X.R.pc; positivity

theorem dU : dist (pt (S7_B0 X.P)) (pt (S7_R X.P)) = ((X.R.a * X.R.c * (X.R.a + 2 * X.R.b) : ℚ) : ℝ) :=
  dist_of_dsq7 _ _ _ (by exact_mod_cast X.sU_pos.le)
    (by rw [dsq7_B0R X.P (X.R.c : ℝ) X.hc]; simp only [Ctx.Pa, Ctx.Pb]; push_cast; ring)
theorem dV : dist (pt (S7_ap X.P)) (pt (S7_B0 X.P)) = ((X.R.c ^ 3 : ℚ) : ℝ) :=
  dist_of_dsq7 _ _ _ (by exact_mod_cast X.sV_pos.le)
    (by rw [dsq7_apB0 X.P (X.R.c : ℝ) X.hc]; push_cast; ring)
theorem dW : dist (pt (S7_R X.P)) (pt (S7_ap X.P)) = ((X.R.b * X.R.c * (2 * X.R.a + X.R.b) : ℚ) : ℝ) :=
  dist_of_dsq7 _ _ _ (by exact_mod_cast X.sW_pos.le)
    (by rw [dsq7_Rap X.P (X.R.c : ℝ) X.hc]; simp only [Ctx.Pa, Ctx.Pb]; push_cast; ring)

noncomputable def T0 : Tri := (S7_T X.P).relabel (finRotate 3).symm

theorem T0_carrier : X.T0.carrier = (S7_T X.P).carrier := by
  unfold T0
  exact Erdos634.PlacementCompletenessR.relabel_carrier _ _

theorem T0_pts0 : X.T0.pts 0 = pt (S7_ap X.P) := rfl
theorem T0_pts1 : X.T0.pts 1 = pt (S7_B0 X.P) := rfl
theorem T0_pts2 : X.T0.pts 2 = pt (S7_R X.P) := rfl

theorem T0_ratsim : RatSimDiss X.R.Δ X.T0.carrier := by rw [X.T0_carrier]; exact X.T_ratsim

theorem T0_rat : IsRationalTri X.T0 :=
  isRat3 _ (X.R.c ^ 3) (X.R.a * X.R.c * (X.R.a + 2 * X.R.b)) (X.R.b * X.R.c * (2 * X.R.a + X.R.b))
    (by rw [T0_pts0, T0_pts1]; exact X.dV) (by rw [T0_pts1, T0_pts2]; exact X.dU) (by rw [T0_pts2, T0_pts0]; exact X.dW)

end Ctx

theorem cosA (R : RTri) (hγ : R.a ^ 2 + R.a * R.b + R.b ^ 2 = R.c ^ 2) :
    Real.cos (vang R.Δ 0) = ((R.a : ℝ) + 2 * R.b) / (2 * R.c) := by
  rw [RTri.cos_vang0]
  have h : (R.a : ℝ) ^ 2 + R.a * R.b + R.b ^ 2 = (R.c : ℝ) ^ 2 := by exact_mod_cast hγ
  have hb : (R.b : ℝ) ≠ 0 := by exact_mod_cast R.pb.ne'
  have hc : (R.c : ℝ) ≠ 0 := by exact_mod_cast R.pc.ne'
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-2 * (R.c : ℝ)) * h

theorem cosB (R : RTri) (hγ : R.a ^ 2 + R.a * R.b + R.b ^ 2 = R.c ^ 2) :
    Real.cos (vang R.Δ 1) = (2 * (R.a : ℝ) + R.b) / (2 * R.c) := by
  rw [RTri.cos_vang1]
  have h : (R.a : ℝ) ^ 2 + R.a * R.b + R.b ^ 2 = (R.c : ℝ) ^ 2 := by exact_mod_cast hγ
  have ha : (R.a : ℝ) ≠ 0 := by exact_mod_cast R.pa.ne'
  have hc : (R.c : ℝ) ≠ 0 := by exact_mod_cast R.pc.ne'
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (-2 * (R.c : ℝ)) * h

/-- `φ = θ + θ` from `cos φ = 2 cos² θ - 1`, `cos θ > 0`. -/
theorem angle_double (θ φ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) (hc : 0 < Real.cos θ) (g0 : 0 ≤ φ) (g1 : φ ≤ Real.pi)
    (hφ : Real.cos φ = 2 * Real.cos θ ^ 2 - 1) : φ = θ + θ := by
  have hlt : θ < Real.pi / 2 := by
    by_contra hh
    push_neg at hh
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hh (by linarith [Real.pi_pos])
    linarith
  apply LaczL35.angle_eq_of_cos g0 g1 (by linarith) (by linarith [Real.pi_pos])
  rw [← two_mul, Real.cos_two_mul]; exact hφ

namespace Ctx

variable (X : Ctx)

theorem hU : (0 : ℝ) < (X.R.a : ℝ) * X.R.c * ((X.R.a : ℝ) + 2 * X.R.b) := by exact_mod_cast X.sU_pos
theorem hV : (0 : ℝ) < (X.R.c : ℝ) ^ 3 := by exact_mod_cast X.sV_pos
theorem hWw : (0 : ℝ) < (X.R.b : ℝ) * X.R.c * (2 * (X.R.a : ℝ) + X.R.b) := by exact_mod_cast X.sW_pos

theorem angle_ap : cornerAngle (X.T0.pts 1) (X.T0.pts 0) (X.T0.pts 2) =
    cornerAngle (X.R.Δ.pts 1) (X.R.Δ.pts 0) (X.R.Δ.pts 2) + cornerAngle (X.R.Δ.pts 1) (X.R.Δ.pts 0) (X.R.Δ.pts 2) := by
  have h1 : cornerAngle (X.R.Δ.pts 1) (X.R.Δ.pts 0) (X.R.Δ.pts 2) = vang X.R.Δ 0 := rfl
  rw [h1]
  show ∠ (X.T0.pts 1) (X.T0.pts 0) (X.T0.pts 2) = vang X.R.Δ 0 + vang X.R.Δ 0
  have hcA := cosA X.R X.hγ
  have hc0 : 0 < Real.cos (vang X.R.Δ 0) := by
    rw [hcA]; have := X.R.pa; have := X.R.pb; have := X.R.pc
    have h1 : (0 : ℝ) < X.R.a := by exact_mod_cast X.R.pa
    have h2 : (0 : ℝ) < X.R.b := by exact_mod_cast X.R.pb
    have h3 : (0 : ℝ) < X.R.c := by exact_mod_cast X.R.pc
    positivity
  apply angle_double _ _ (by unfold vang; exact EuclideanGeometry.angle_nonneg _ _ _) (by unfold vang; exact EuclideanGeometry.angle_le_pi _ _ _) hc0
    (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)
  have law := law_cos (X.T0.pts 1) (X.T0.pts 0) (X.T0.pts 2)
  rw [T0_pts0, T0_pts1, T0_pts2] at law ⊢
  simp only [← sq] at law
  have hv : dist (pt (S7_B0 X.P)) (pt (S7_ap X.P)) = ((X.R.c ^ 3 : ℚ) : ℝ) := by rw [dist_comm]; exact X.dV
  rw [X.dU, hv, X.dW] at law
  push_cast at law
  set cs' := Real.cos (∠ (pt (S7_B0 X.P)) (pt (S7_ap X.P)) (pt (S7_R X.P))) with hcs'
  rw [hcA]
  have hP := tgtP3 (X.R.a : ℝ) (X.R.b : ℝ) (X.R.c : ℝ) X.hcR
  have hu := X.hU
  have hvv := X.hV
  have hw := X.hWw
  have hc : (0 : ℝ) < X.R.c := by exact_mod_cast X.R.pc
  have hvw : 0 < ((X.R.c : ℝ) ^ 3) * ((X.R.b : ℝ) * X.R.c * (2 * (X.R.a : ℝ) + X.R.b)) := by positivity
  have key : (((X.R.c : ℝ) ^ 3) * ((X.R.b : ℝ) * X.R.c * (2 * (X.R.a : ℝ) + X.R.b)) * (X.R.c : ℝ) ^ 2) * (2 * cs') =
      (((X.R.c : ℝ) ^ 3) * ((X.R.b : ℝ) * X.R.c * (2 * (X.R.a : ℝ) + X.R.b)) * (X.R.c : ℝ) ^ 2) *
        ((((X.R.a : ℝ) + 2 * X.R.b) ^ 2 - 2 * (X.R.c : ℝ) ^ 2) / (X.R.c : ℝ) ^ 2) := by
    have e : (((X.R.c : ℝ) ^ 3) * ((X.R.b : ℝ) * X.R.c * (2 * (X.R.a : ℝ) + X.R.b)) * (X.R.c : ℝ) ^ 2) *
        ((((X.R.a : ℝ) + 2 * X.R.b) ^ 2 - 2 * (X.R.c : ℝ) ^ 2) / (X.R.c : ℝ) ^ 2)
        = ((X.R.c : ℝ) ^ 3) * ((X.R.b : ℝ) * X.R.c * (2 * (X.R.a : ℝ) + X.R.b)) * (((X.R.a : ℝ) + 2 * X.R.b) ^ 2 - 2 * (X.R.c : ℝ) ^ 2) := by
      field_simp
    rw [e]
    linear_combination ((X.R.c : ℝ) ^ 2) * law + hP
  have h2 := mul_left_cancel₀ (by positivity) key
  have hcc : (X.R.c : ℝ) ^ 2 ≠ 0 := by positivity
  rw [show 2 * ((((X.R.a : ℝ) + 2 * X.R.b) / (2 * X.R.c)) ^ 2) - 1 =
      (((((X.R.a : ℝ) + 2 * X.R.b) ^ 2 - 2 * (X.R.c : ℝ) ^ 2) / (X.R.c : ℝ) ^ 2)) / 2 from by field_simp <;> ring]
  linarith

theorem angle_B0 : cornerAngle (X.T0.pts 2) (X.T0.pts 1) (X.T0.pts 0) =
    cornerAngle (X.R.Δ.pts 0) (X.R.Δ.pts 1) (X.R.Δ.pts 2) + cornerAngle (X.R.Δ.pts 0) (X.R.Δ.pts 1) (X.R.Δ.pts 2) := by
  have h1 : cornerAngle (X.R.Δ.pts 0) (X.R.Δ.pts 1) (X.R.Δ.pts 2) = vang X.R.Δ 1 := by
    show ∠ (X.R.Δ.pts 0) (X.R.Δ.pts 1) (X.R.Δ.pts 2) = _
    rw [ang1]
  rw [h1]
  show ∠ (X.T0.pts 2) (X.T0.pts 1) (X.T0.pts 0) = vang X.R.Δ 1 + vang X.R.Δ 1
  have hcB := cosB X.R X.hγ
  have hc0 : 0 < Real.cos (vang X.R.Δ 1) := by
    rw [hcB]
    have h1 : (0 : ℝ) < X.R.a := by exact_mod_cast X.R.pa
    have h2 : (0 : ℝ) < X.R.b := by exact_mod_cast X.R.pb
    have h3 : (0 : ℝ) < X.R.c := by exact_mod_cast X.R.pc
    positivity
  apply angle_double _ _ (by unfold vang; exact EuclideanGeometry.angle_nonneg _ _ _) (by unfold vang; exact EuclideanGeometry.angle_le_pi _ _ _) hc0
    (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)
  have law := law_cos (X.T0.pts 2) (X.T0.pts 1) (X.T0.pts 0)
  rw [T0_pts0, T0_pts1, T0_pts2] at law ⊢
  simp only [← sq] at law
  have hu : dist (pt (S7_R X.P)) (pt (S7_B0 X.P)) = ((X.R.a * X.R.c * (X.R.a + 2 * X.R.b) : ℚ) : ℝ) := by rw [dist_comm]; exact X.dU
  rw [X.dW, hu, X.dV] at law
  push_cast at law
  set cs' := Real.cos (∠ (pt (S7_R X.P)) (pt (S7_B0 X.P)) (pt (S7_ap X.P))) with hcs'
  rw [hcB]
  have hP := tgtP2 (X.R.a : ℝ) (X.R.b : ℝ) (X.R.c : ℝ) X.hcR
  have hU := X.hU
  have hVv := X.hV
  have hc : (0 : ℝ) < X.R.c := by exact_mod_cast X.R.pc
  have huv : 0 < ((X.R.a : ℝ) * X.R.c * ((X.R.a : ℝ) + 2 * X.R.b)) * ((X.R.c : ℝ) ^ 3) := by positivity
  have key : (((X.R.a : ℝ) * X.R.c * ((X.R.a : ℝ) + 2 * X.R.b)) * ((X.R.c : ℝ) ^ 3) * (X.R.c : ℝ) ^ 2) * (2 * cs') =
      (((X.R.a : ℝ) * X.R.c * ((X.R.a : ℝ) + 2 * X.R.b)) * ((X.R.c : ℝ) ^ 3) * (X.R.c : ℝ) ^ 2) *
        (((2 * (X.R.a : ℝ) + X.R.b) ^ 2 - 2 * (X.R.c : ℝ) ^ 2) / (X.R.c : ℝ) ^ 2) := by
    have e : (((X.R.a : ℝ) * X.R.c * ((X.R.a : ℝ) + 2 * X.R.b)) * ((X.R.c : ℝ) ^ 3) * (X.R.c : ℝ) ^ 2) *
        (((2 * (X.R.a : ℝ) + X.R.b) ^ 2 - 2 * (X.R.c : ℝ) ^ 2) / (X.R.c : ℝ) ^ 2)
        = ((X.R.a : ℝ) * X.R.c * ((X.R.a : ℝ) + 2 * X.R.b)) * ((X.R.c : ℝ) ^ 3) * ((2 * (X.R.a : ℝ) + X.R.b) ^ 2 - 2 * (X.R.c : ℝ) ^ 2) := by
      field_simp
    rw [e]
    linear_combination ((X.R.c : ℝ) ^ 2) * law + hP
  have h2 := mul_left_cancel₀ (by positivity) key
  have hcc : (X.R.c : ℝ) ^ 2 ≠ 0 := by positivity
  rw [show 2 * (((2 * (X.R.a : ℝ) + X.R.b) / (2 * X.R.c)) ^ 2) - 1 =
      ((((2 * (X.R.a : ℝ) + X.R.b) ^ 2 - 2 * (X.R.c : ℝ) ^ 2) / (X.R.c : ℝ) ^ 2)) / 2 from by field_simp <;> ring]
  linarith

theorem angle_R : cornerAngle (X.T0.pts 0) (X.T0.pts 2) (X.T0.pts 1) = Real.pi / 3 := by
  show ∠ (X.T0.pts 0) (X.T0.pts 2) (X.T0.pts 1) = Real.pi / 3
  apply LaczL35.angle_eq_of_cos (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)
    (by positivity) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three]
  have law := law_cos (X.T0.pts 0) (X.T0.pts 2) (X.T0.pts 1)
  rw [T0_pts0, T0_pts1, T0_pts2] at law ⊢
  simp only [← sq] at law
  have hw : dist (pt (S7_ap X.P)) (pt (S7_R X.P)) = ((X.R.b * X.R.c * (2 * X.R.a + X.R.b) : ℚ) : ℝ) := by rw [dist_comm]; exact X.dW
  have hu : dist (pt (S7_B0 X.P)) (pt (S7_R X.P)) = ((X.R.a * X.R.c * (X.R.a + 2 * X.R.b) : ℚ) : ℝ) := X.dU
  have hv : dist (pt (S7_ap X.P)) (pt (S7_B0 X.P)) = ((X.R.c ^ 3 : ℚ) : ℝ) := X.dV
  rw [hv, hw, hu] at law
  push_cast at law
  set cs' := Real.cos (∠ (pt (S7_ap X.P)) (pt (S7_R X.P)) (pt (S7_B0 X.P))) with hcs'
  have hP := tgtP4 (X.R.a : ℝ) (X.R.b : ℝ) (X.R.c : ℝ) X.hcR
  have hU := X.hU
  have hWw := X.hWw
  have hwu : 0 < ((X.R.b : ℝ) * X.R.c * (2 * (X.R.a : ℝ) + X.R.b)) * ((X.R.a : ℝ) * X.R.c * ((X.R.a : ℝ) + 2 * X.R.b)) := by positivity
  have key : (((X.R.b : ℝ) * X.R.c * (2 * (X.R.a : ℝ) + X.R.b)) * ((X.R.a : ℝ) * X.R.c * ((X.R.a : ℝ) + 2 * X.R.b))) * (2 * cs') =
      (((X.R.b : ℝ) * X.R.c * (2 * (X.R.a : ℝ) + X.R.b)) * ((X.R.a : ℝ) * X.R.c * ((X.R.a : ℝ) + 2 * X.R.b))) * 1 := by
    linear_combination law + hP
  have := mul_left_cancel₀ hwu.ne' key
  linarith

end Ctx

open Erdos634.LaczL30 in
theorem theta_bridge_lt (R : RTri) (hγ : R.a ^ 2 + R.a * R.b + R.b ^ 2 = R.c ^ 2) (hba : R.b < R.a) :
    ∃ T : Tri, RatSimDiss R.Δ T.carrier ∧ IsRationalTri T ∧ ThetaShape R T := by
  let X : Ctx := ⟨R, hγ, hba⟩
  exact ⟨X.T0, X.T0_ratsim, X.T0_rat, X.angle_ap, X.angle_B0, X.angle_R⟩

end Erdos634.L95C.S7
