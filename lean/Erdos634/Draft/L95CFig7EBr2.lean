import Erdos634.Draft.L95CFig7EBr1

/-!
# L95C Fig7EBr2: trapezoid, assembly and the fifth picture of Fig. 7 as the printed equilateral case of Theorem 2.5 (Stage C5 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.5, Lemma 2.2, Fig. 7), Beeson (arXiv 1206.2229), Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
Tiles `tile0..tile2`; the trapezoid `BL BR R2 M` (`M R2 || BL BR`, base `W = a^2 c`, leg `|BL M| = (a - b) c^2`, `tau = b^2/a^2`, angle `alpha` at `BL`) by the vertex form of Lemma 2.2(ii)
for `R.sw01`; union by `RatSimDiss.union`.  `equi_bridge_lt` has the conclusion of `LaczL33.equi_lt` (`b < a`), `equi_bridge_all` that of `LaczL33.equi_all`.
-/

namespace Erdos634.L95C.E7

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

theorem dsq7_BRM (P : Par7) : dsq (E7_BR P) (E7_M P) = P.a^6 - P.a^5*P.b + P.a^4*P.b^2 - P.a^3*P.b^3 + 2*P.a^2*P.b^4 + P.b^6 := by
  simp only [dsq, E7_BR, E7_M]
  linear_combination (P.a^4*P.b^2/4 + P.a^2*P.b^4/2 + P.b^6/4) * P.hr3

theorem trapP1 (a b c : ℝ) (hc : c ^ 2 - (a ^ 2 + a * b + b ^ 2) = 0) :
    ((a^2*c) ^ 2 + (a*c^2 - b*c^2) ^ 2 - (a^6 - a^5*b + a^4*b^2 - a^3*b^3 + 2*a^2*b^4 + b^6)) * ((b) * (c))
      = (a^2*c) * (a*c^2 - b*c^2) * ((b) ^ 2 + (c) ^ 2 - (a) ^ 2) := by
  linear_combination (a^4*b*c - 2*a^3*b^2*c - a^3*c^3 + 2*a^2*b^3*c + 2*a^2*b*c^3 - a*b^4*c - 2*a*b^2*c^3 + b^5*c + b^3*c^3) * hc


namespace Ctx

variable (X : Ctx)

theorem hcR : (X.R.c : ℝ) ^ 2 - ((X.R.a : ℝ) ^ 2 + (X.R.a : ℝ) * (X.R.b : ℝ) + (X.R.b : ℝ) ^ 2) = 0 := by
  have h := X.hc; rw [X.Pa, X.Pb] at h; exact h

theorem W_pos : (0 : ℚ) < X.R.a ^ 2 * X.R.c := by have := X.R.pa; have := X.R.pc; positivity
theorem Dd_pos : (0 : ℚ) < (X.R.a - X.R.b) * X.R.c ^ 2 := by
  have h1 := X.R.pc
  have : (0 : ℚ) < X.R.a - X.R.b := by linarith [X.hba]
  positivity

theorem dBLBR : dist (pt (E7_BL X.P)) (pt (E7_BR X.P)) = ((X.R.a ^ 2 * X.R.c : ℚ) : ℝ) :=
  dist_of_dsq7 _ _ _ (by exact_mod_cast X.W_pos.le)
    (by rw [dsq7_BLBR X.P (X.R.c : ℝ) X.hc]; simp only [Ctx.Pa, Ctx.Pb]; push_cast; ring)

theorem dMBL : dist (pt (E7_M X.P)) (pt (E7_BL X.P)) = (((X.R.a - X.R.b) * X.R.c ^ 2 : ℚ) : ℝ) :=
  dist_of_dsq7 _ _ _ (by exact_mod_cast X.Dd_pos.le)
    (by rw [dsq7_MBL X.P (X.R.c : ℝ) X.hc]; simp only [Ctx.Pa, Ctx.Pb]; push_cast; ring)

theorem cos_BLM : Real.cos (∠ (pt (E7_BR X.P)) (pt (E7_BL X.P)) (pt (E7_M X.P))) =
    ((X.R.b : ℝ) ^ 2 + (X.R.c : ℝ) ^ 2 - (X.R.a : ℝ) ^ 2) / (2 * X.R.b * X.R.c) := by
  have law := law_cos (pt (E7_BR X.P)) (pt (E7_BL X.P)) (pt (E7_M X.P))
  simp only [← sq] at law
  have hBRM : dist (pt (E7_BR X.P)) (pt (E7_M X.P)) ^ 2 = (X.P.a^6 - X.P.a^5*X.P.b + X.P.a^4*X.P.b^2 - X.P.a^3*X.P.b^3 + 2*X.P.a^2*X.P.b^4 + X.P.b^6) := by
    rw [Erdos634.L95C.dist_pt_sq, dsq7_BRM]
  have h1 : dist (pt (E7_BR X.P)) (pt (E7_BL X.P)) = ((X.R.a ^ 2 * X.R.c : ℚ) : ℝ) := by rw [dist_comm]; exact X.dBLBR
  rw [hBRM, h1, X.dMBL] at law
  simp only [Ctx.Pa, Ctx.Pb] at law
  set cs' := Real.cos (∠ (pt (E7_BR X.P)) (pt (E7_BL X.P)) (pt (E7_M X.P))) with hcs'
  have hP1 := trapP1 (X.R.a : ℝ) (X.R.b : ℝ) (X.R.c : ℝ) X.hcR
  have hW : (0 : ℝ) < (X.R.a : ℝ) ^ 2 * X.R.c := by exact_mod_cast X.W_pos
  have hD : (0 : ℝ) < ((X.R.a : ℝ) - X.R.b) * (X.R.c : ℝ) ^ 2 := by exact_mod_cast X.Dd_pos
  have hb : (0 : ℝ) < X.R.b := by exact_mod_cast X.R.pb
  have hc : (0 : ℝ) < X.R.c := by exact_mod_cast X.R.pc
  push_cast at law
  have hWD : (0 : ℝ) < (X.R.a : ℝ) ^ 2 * X.R.c * (((X.R.a : ℝ) - X.R.b) * (X.R.c : ℝ) ^ 2) := by positivity
  have key : ((X.R.a : ℝ) ^ 2 * X.R.c * (((X.R.a : ℝ) - X.R.b) * (X.R.c : ℝ) ^ 2) * (X.R.b * X.R.c)) * (2 * cs') =
      (X.R.a : ℝ) ^ 2 * X.R.c * (((X.R.a : ℝ) - X.R.b) * (X.R.c : ℝ) ^ 2) * ((X.R.b : ℝ) ^ 2 + (X.R.c : ℝ) ^ 2 - (X.R.a : ℝ) ^ 2) := by
    linear_combination ((X.R.b : ℝ) * X.R.c) * law + hP1
  rw [eq_div_iff (by positivity)]
  apply mul_left_cancel₀ hWD.ne'
  linear_combination key

theorem hang_BLM : ∠ (pt (E7_BR X.P)) (pt (E7_BL X.P)) (pt (E7_M X.P)) = vang X.R.sw01.Δ 1 := by
  apply LaczL35.angle_eq_of_cos (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)
    (by unfold vang; exact EuclideanGeometry.angle_nonneg _ _ _) (by unfold vang; exact EuclideanGeometry.angle_le_pi _ _ _)
  rw [X.cos_BLM, RTri.cos_vang1]
  simp only [RTri.sw01]

theorem hτ_E (τq : ℚ) (hτdef : τq = X.R.b ^ 2 / X.R.a ^ 2) :
    τq = tTau X.R.sw01.a X.R.sw01.b X.R.sw01.c (X.R.a ^ 2 * X.R.c) ((X.R.a - X.R.b) * X.R.c ^ 2) := by
  have ha := X.R.pa.ne'
  have hb := X.R.pb.ne'
  have hc := X.R.pc.ne'
  have hγ := X.hγ
  simp only [tTau, RTri.sw01]
  rw [hτdef]
  field_simp
  linear_combination (-(X.R.a - X.R.b)) * hγ

theorem trap_ratsim : RatSimDiss X.R.Δ (convexHull ℝ {pt (E7_BL X.P), pt (E7_BR X.P), pt (E7_R2 X.P), pt (E7_M X.P)}) := by
  have hW := X.W_pos
  have hD := X.Dd_pos
  have hwn : ‖pt (E7_BR X.P) - pt (E7_BL X.P)‖ = ((X.R.a ^ 2 * X.R.c : ℚ) : ℝ) := by
    rw [← dist_eq_norm, dist_comm]; exact X.dBLBR
  have hdn : ‖pt (E7_M X.P) - pt (E7_BL X.P)‖ = (((X.R.a - X.R.b) * X.R.c ^ 2 : ℚ) : ℝ) := by
    rw [← dist_eq_norm]; exact X.dMBL
  have ha := X.R.pa
  have hb := X.R.pb
  obtain ⟨τq, hτdef⟩ : ∃ τq : ℚ, τq = X.R.b ^ 2 / X.R.a ^ 2 := ⟨_, rfl⟩
  have hτpos : 0 < τq := by rw [hτdef]; positivity
  have hτ := X.hτ_E τq hτdef
  have hC : pt (E7_R2 X.P) - pt (E7_M X.P) = (τq : ℝ) • (pt (E7_BR X.P) - pt (E7_BL X.P)) := by
    have hτr : (τq : ℝ) = (X.R.b : ℝ) ^ 2 / (X.R.a : ℝ) ^ 2 := by rw [hτdef]; push_cast; ring
    have ha' : (X.R.a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
    apply vec_smul7
    · simp only [E7_R2, E7_M, E7_BR, E7_BL, Ctx.Pa, Ctx.Pb]; rw [hτr]; field_simp; ring
    · simp only [E7_R2, E7_M, E7_BR, E7_BL, Ctx.Pa, Ctx.Pb]; rw [hτr]; field_simp; ring
  have key := lemma22_ii_vert X.R.sw01 (pt (E7_BL X.P)) (pt (E7_BR X.P)) (pt (E7_R2 X.P)) (pt (E7_M X.P))
    (X.R.a ^ 2 * X.R.c) ((X.R.a - X.R.b) * X.R.c ^ 2) hW hD hwn hdn X.hang_BLM τq hτ hτpos hC
  exact RatSimDiss.relabel (Δ := X.R.Δ) (Equiv.swap 0 1) key

theorem cs_trap : (E7_tl X.P 4).carrier ∪ (E7_tl X.P 3).carrier =
    convexHull ℝ {pt (E7_BL X.P), pt (E7_BR X.P), pt (E7_R2 X.P), pt (E7_M X.P)} := by
  have hq := hull_quad_eq (E7_pos X.P 4) (E7_pos X.P 3) (E7_hB X.P) (E7_hC X.P)
  exact hq.symm

theorem dj (i j : Fin 5) (h : i ≠ j) : Disjoint (interior (E7_tl X.P i).carrier) (interior (E7_tl X.P j).carrier) :=
  (E7_tiling X.P).2 h

theorem cl (i : Fin 5) : IsClosed (E7_tl X.P i).carrier := (E7_tl X.P i).isCompact.isClosed

theorem ratsim_all : RatSimDiss X.R.Δ ((((E7_tl X.P 4).carrier ∪ (E7_tl X.P 3).carrier) ∪ (E7_tl X.P 0).carrier ∪ (E7_tl X.P 1).carrier) ∪ (E7_tl X.P 2).carrier) := by
  have H : RatSimDiss X.R.Δ ((E7_tl X.P 4).carrier ∪ (E7_tl X.P 3).carrier) := by rw [X.cs_trap]; exact X.trap_ratsim
  have t0 : RatSimDiss X.R.Δ (E7_tl X.P 0).carrier := ratSimDiss_single7 _ X.tile0
  have t1 : RatSimDiss X.R.Δ (E7_tl X.P 1).carrier := ratSimDiss_single7 _ X.tile1
  have t2 : RatSimDiss X.R.Δ (E7_tl X.P 2).carrier := ratSimDiss_single7 _ X.tile2
  have c43 : IsClosed ((E7_tl X.P 4).carrier ∪ (E7_tl X.P 3).carrier) := (X.cl 4).union (X.cl 3)
  have d43 : ∀ k : Fin 5, k ≠ 4 → k ≠ 3 → Disjoint (interior ((E7_tl X.P 4).carrier ∪ (E7_tl X.P 3).carrier)) (interior (E7_tl X.P k).carrier) :=
    fun k h4 h3 => disjoint_interior_union' (X.cl 4) (X.dj 4 k (Ne.symm h4)) (X.dj 3 k (Ne.symm h3))
  have s1 := RatSimDiss.union H t0 (d43 0 (by decide) (by decide))
  have A1 : ∀ k : Fin 5, k ≠ 4 → k ≠ 3 → k ≠ 0 →
      Disjoint (interior (((E7_tl X.P 4).carrier ∪ (E7_tl X.P 3).carrier) ∪ (E7_tl X.P 0).carrier)) (interior (E7_tl X.P k).carrier) :=
    fun k h4 h3 h0 => disjoint_interior_union' c43 (d43 k h4 h3) (X.dj 0 k (Ne.symm h0))
  have s2 := RatSimDiss.union s1 t1 (A1 1 (by decide) (by decide) (by decide))
  have c1 := c43.union (X.cl 0)
  have A2 : ∀ k : Fin 5, k ≠ 4 → k ≠ 3 → k ≠ 0 → k ≠ 1 →
      Disjoint (interior ((((E7_tl X.P 4).carrier ∪ (E7_tl X.P 3).carrier) ∪ (E7_tl X.P 0).carrier) ∪ (E7_tl X.P 1).carrier)) (interior (E7_tl X.P k).carrier) :=
    fun k h4 h3 h0 h1 => disjoint_interior_union' c1 (A1 k h4 h3 h0) (X.dj 1 k (Ne.symm h1))
  exact RatSimDiss.union s2 t2 (A2 2 (by decide) (by decide) (by decide) (by decide))

theorem union_eq : ((((E7_tl X.P 4).carrier ∪ (E7_tl X.P 3).carrier) ∪ (E7_tl X.P 0).carrier ∪ (E7_tl X.P 1).carrier) ∪ (E7_tl X.P 2).carrier) =
    (E7_T X.P).carrier := by
  rw [← (E7_tiling X.P).1]
  ext x
  simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
  try simp [Fin.exists_fin_succ]
  try tauto

theorem T_ratsim : RatSimDiss X.R.Δ (E7_T X.P).carrier := by
  rw [← X.union_eq]; exact X.ratsim_all

theorem sd_pos : (0 : ℝ) < ((X.R.a ^ 2 * X.R.c : ℚ) : ℝ) := by exact_mod_cast X.W_pos

theorem dAB : dist (pt (E7_A X.P)) (pt (E7_BL X.P)) = ((X.R.a ^ 2 * X.R.c : ℚ) : ℝ) :=
  dist_of_dsq7 _ _ _ X.sd_pos.le
    (by rw [dsq7_ABL X.P (X.R.c : ℝ) X.hc]; simp only [Ctx.Pa, Ctx.Pb]; push_cast; ring)

theorem dBA : dist (pt (E7_BR X.P)) (pt (E7_A X.P)) = ((X.R.a ^ 2 * X.R.c : ℚ) : ℝ) :=
  dist_of_dsq7 _ _ _ X.sd_pos.le
    (by rw [dsq7_BRA X.P (X.R.c : ℝ) X.hc]; simp only [Ctx.Pa, Ctx.Pb]; push_cast; ring)

theorem T_pts0 : (E7_T X.P).pts 0 = pt (E7_A X.P) := rfl
theorem T_pts1 : (E7_T X.P).pts 1 = pt (E7_BL X.P) := rfl
theorem T_pts2 : (E7_T X.P).pts 2 = pt (E7_BR X.P) := rfl

theorem T_rat : IsRationalTri (E7_T X.P) :=
  isRat3 _ (X.R.a ^ 2 * X.R.c) (X.R.a ^ 2 * X.R.c) (X.R.a ^ 2 * X.R.c)
    (by rw [T_pts0, T_pts1]; exact X.dAB) (by rw [T_pts1, T_pts2]; exact X.dBLBR)
    (by rw [T_pts2, T_pts0]; exact X.dBA)

end Ctx

open Erdos634.LaczL33 in
theorem equi_bridge_lt (R : RTri) (hγ : R.a ^ 2 + R.a * R.b + R.b ^ 2 = R.c ^ 2) (hba : R.b < R.a) :
    ∃ T : Tri, RatSimDiss R.Δ T.carrier ∧ IsRationalTri T ∧
      cornerAngle (T.pts 1) (T.pts 0) (T.pts 2) = Real.pi / 3 ∧
      cornerAngle (T.pts 2) (T.pts 1) (T.pts 0) = Real.pi / 3 ∧
      cornerAngle (T.pts 0) (T.pts 2) (T.pts 1) = Real.pi / 3 := by
  let X : Ctx := ⟨R, hγ, hba⟩
  have hs := X.sd_pos
  have d1 := X.dAB
  have d2 := X.dBLBR
  have d3 := X.dBA
  refine ⟨E7_T X.P, X.T_ratsim, X.T_rat, ?_, ?_, ?_⟩
  · show cornerAngle (pt (E7_BL X.P)) (pt (E7_A X.P)) (pt (E7_BR X.P)) = _
    exact equi_angle _ _ _ _ hs (by rw [dist_comm]; exact d1) d3 d2
  · show cornerAngle (pt (E7_BR X.P)) (pt (E7_BL X.P)) (pt (E7_A X.P)) = _
    exact equi_angle _ _ _ _ hs (by rw [dist_comm]; exact d2) d1 d3
  · show cornerAngle (pt (E7_A X.P)) (pt (E7_BR X.P)) (pt (E7_BL X.P)) = _
    exact equi_angle _ _ _ _ hs (by rw [dist_comm]; exact d3) d2 d1

end Erdos634.L95C.E7
