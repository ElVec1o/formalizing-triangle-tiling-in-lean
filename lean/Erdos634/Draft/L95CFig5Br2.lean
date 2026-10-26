import Erdos634.Draft.L95CFig5Br1
import Erdos634.Draft.LaczFormalTrapChart2
import Erdos634.PlacementCompletenessR

/-!
# L95C Fig5Br2: trapezoid, assembly and `fig5_bridge`, the printed Theorem 2.4 (fourth triple, `N(a0) > 0`) from the picture (Stage C5 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.4, Lemma 2.2, Fig. 5), Beeson (arXiv 1206.2229), Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
The five tiles (`tile0`..`tile4`) and the trapezoid `BL BR R2 M` (`M R2 || BL BR`; base `W = |BL BR|`, leg `|BL M|`, `tau = |M R2| / W = (1-a0^2)^2 / (a0^2 (a0^4-a0^2+1))`, angle `alpha` at `BL`)
by the vertex form of Lemma 2.2(ii) for `R.sw01`, glued by `RatSimDiss.union`.  `fig5_bridge` has the conclusion and the hypotheses of `LaczL26.thm24_fourth`.
-/

namespace Erdos634.L95C.F5

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom Erdos634.AreaDet Erdos634.L95C.Gen Erdos634.LaczL22 Erdos634.LaczL21 Erdos634.LaczL35
  Erdos634.LaczTrapChart EuclideanGeometry

theorem dist_of_dsq5 (p q : P2) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (h : dsq p q = ℓ ^ 2) : dist (pt p) (pt q) = ℓ := by
  have h1 := Erdos634.L95C.dist_pt_sq p q
  rw [h] at h1
  exact (sq_eq_sq₀ dist_nonneg hℓ).mp h1

theorem dsq_comm5 (p q : P2) : dsq p q = dsq q p := by simp only [dsq]; ring

theorem vec_smul5 {p q p' q' : P2} (t : ℝ) (h1 : p.1 - q.1 = t * (p'.1 - q'.1)) (h2 : p.2 - q.2 = t * (p'.2 - q'.2)) :
    pt p - pt q = t • (pt p' - pt q') := by
  simp only [pt]
  rw [mkPt_sub, mkPt_sub, mkPt_smul, h1, h2]

theorem ratSimDiss_single5 {Δ : Tri} (T : Tri) (h : RatSimTile Δ T) : RatSimDiss Δ T.carrier :=
  ⟨Unit, inferInstance, fun _ => T, Set.iUnion_const _, fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => h⟩

theorem dsq5_BRM (s c : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) : dsq (F5_BR s c) (F5_M s c) = (4*s^2*(16*s^4 - 4*s^2 + 1)) ^ 2 + (64*s^6 - 32*s^4 + 12*s^2 - 1) ^ 2 - 2 * (4*s^2*(16*s^4 - 4*s^2 + 1)) * (64*s^6 - 32*s^4 + 12*s^2 - 1) * (1 - 2*s^2) := by
  simp only [dsq, F5_BR, F5_M]
  linear_combination (16384*s^14 - 16384*s^12 + 10240*s^10 - 3584*s^8 + 832*s^6 - 96*s^4 + 4*s^2) * hcs

namespace Ctx

variable (X : Ctx)

theorem l_BLBR_pos : (0 : ℚ) < l5_BLBR X.a0 := by
  have := X.ha0q; have := X.hbq; have := X.hKq
  unfold l5_BLBR; positivity

theorem l_BLM_pos : (0 : ℚ) < l5_BLM X.a0 := by
  have := X.ha0q; have := X.hbq; have := X.hN
  unfold l5_BLM; positivity

theorem l_PBR_pos : (0 : ℚ) < l5_PBR X.a0 := by
  have := X.ha0q; have := X.hbq; have := X.hKq
  unfold l5_PBR; positivity

theorem dBLBR : dist (pt (sm X.ρ (F5_BL X.s X.c))) (pt (sm X.ρ (F5_BR X.s X.c))) = X.R.c * (l5_BLBR X.a0 : ℝ) :=
  dist_of_dsq5 _ _ _ (mul_nonneg (by exact_mod_cast X.R.pc.le) (by exact_mod_cast X.l_BLBR_pos.le)) X.dsqX_BLBR

theorem dBLM : dist (pt (sm X.ρ (F5_BL X.s X.c))) (pt (sm X.ρ (F5_M X.s X.c))) = X.R.c * (l5_BLM X.a0 : ℝ) :=
  dist_of_dsq5 _ _ _ (mul_nonneg (by exact_mod_cast X.R.pc.le) (by exact_mod_cast X.l_BLM_pos.le)) X.dsqX_BLM

theorem dPBR : dist (pt (sm X.ρ (F5_P X.s X.c))) (pt (sm X.ρ (F5_BR X.s X.c))) = X.R.c * (l5_PBR X.a0 : ℝ) :=
  dist_of_dsq5 _ _ _ (mul_nonneg (by exact_mod_cast X.R.pc.le) (by exact_mod_cast X.l_PBR_pos.le)) X.dsqX_PBR

theorem dPBL : dist (pt (sm X.ρ (F5_P X.s X.c))) (pt (sm X.ρ (F5_BL X.s X.c))) = X.R.c * (l5_PBL X.a0 : ℝ) :=
  dist_of_dsq5 _ _ _ (mul_nonneg (by exact_mod_cast X.R.pc.le) (by exact_mod_cast X.l_PBR_pos.le)) X.dsqX_PBL

/-- `rho |BR M|^2` by the law of cosines identity. -/
theorem dBRM_sq : dist (pt (sm X.ρ (F5_BR X.s X.c))) (pt (sm X.ρ (F5_M X.s X.c))) ^ 2
    = (X.R.c * (l5_BLBR X.a0 : ℝ)) ^ 2 + (X.R.c * (l5_BLM X.a0 : ℝ)) ^ 2
      - 2 * (X.R.c * (l5_BLBR X.a0 : ℝ)) * (X.R.c * (l5_BLM X.a0 : ℝ)) * (1 - 2 * X.s ^ 2) := by
  rw [Erdos634.L95C.dist_pt_sq, Erdos634.L95C.dsq_sm, dsq5_BRM X.s X.c X.hcs]
  have hk := X.κ_ne
  have hs : X.s = (X.a0 : ℝ) / 2 := rfl
  have e1 : X.ρ * (4 * X.s ^ 2 * (16 * X.s ^ 4 - 4 * X.s ^ 2 + 1)) = X.R.c * (l5_BLBR X.a0 : ℝ) := by
    have ha0r : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
    have ha : (X.a0 : ℝ) ≠ 0 := ha0r.ne'
    have hb0r : (0 : ℝ) < 1 - (X.a0 : ℝ) ^ 2 := by exact_mod_cast X.hbq
    have hb : 1 - (X.a0 : ℝ) ^ 2 ≠ 0 := hb0r.ne'
    unfold ρ l5_BLBR; rw [hs]; push_cast; field_simp; ring
  have e2 : X.ρ * (64 * X.s ^ 6 - 32 * X.s ^ 4 + 12 * X.s ^ 2 - 1) = X.R.c * (l5_BLM X.a0 : ℝ) := by
    have ha0r : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
    have ha : (X.a0 : ℝ) ≠ 0 := ha0r.ne'
    have hb0r : (0 : ℝ) < 1 - (X.a0 : ℝ) ^ 2 := by exact_mod_cast X.hbq
    have hb : 1 - (X.a0 : ℝ) ^ 2 ≠ 0 := hb0r.ne'
    unfold ρ l5_BLM; rw [hs]; push_cast; field_simp; ring
  rw [← e1, ← e2]; ring

theorem cos_BL :
    Real.cos (∠ (pt (sm X.ρ (F5_BR X.s X.c))) (pt (sm X.ρ (F5_BL X.s X.c))) (pt (sm X.ρ (F5_M X.s X.c)))) = 1 - 2 * X.s ^ 2 := by
  have law := law_cos (pt (sm X.ρ (F5_BR X.s X.c))) (pt (sm X.ρ (F5_BL X.s X.c))) (pt (sm X.ρ (F5_M X.s X.c)))
  simp only [← sq] at law
  have h1 : dist (pt (sm X.ρ (F5_BR X.s X.c))) (pt (sm X.ρ (F5_BL X.s X.c))) = X.R.c * (l5_BLBR X.a0 : ℝ) := by
    rw [dist_comm]; exact X.dBLBR
  have h2 : dist (pt (sm X.ρ (F5_M X.s X.c))) (pt (sm X.ρ (F5_BL X.s X.c))) = X.R.c * (l5_BLM X.a0 : ℝ) := by
    rw [dist_comm]; exact X.dBLM
  rw [X.dBRM_sq, h1, h2] at law
  set cs' := Real.cos (∠ (pt (sm X.ρ (F5_BR X.s X.c))) (pt (sm X.ρ (F5_BL X.s X.c))) (pt (sm X.ρ (F5_M X.s X.c)))) with hcs'
  have hRc : (0 : ℝ) < X.R.c := by exact_mod_cast X.R.pc
  have h3 : (0 : ℝ) < l5_BLBR X.a0 := by exact_mod_cast X.l_BLBR_pos
  have h4 : (0 : ℝ) < l5_BLM X.a0 := by exact_mod_cast X.l_BLM_pos
  have hpos : 0 < (X.R.c * (l5_BLBR X.a0 : ℝ)) * (X.R.c * (l5_BLM X.a0 : ℝ)) := by positivity
  have key : ((X.R.c * (l5_BLBR X.a0 : ℝ)) * (X.R.c * (l5_BLM X.a0 : ℝ))) * (2 * cs') =
      ((X.R.c * (l5_BLBR X.a0 : ℝ)) * (X.R.c * (l5_BLM X.a0 : ℝ))) * (2 * (1 - 2 * X.s ^ 2)) := by
    linear_combination law
  have := mul_left_cancel₀ hpos.ne' key
  linarith

theorem hang_BLM :
    ∠ (pt (sm X.ρ (F5_BR X.s X.c))) (pt (sm X.ρ (F5_BL X.s X.c))) (pt (sm X.ρ (F5_M X.s X.c))) = vang X.R.sw01.Δ 1 := by
  apply LaczL35.angle_eq_of_cos (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)
    (by unfold vang; exact EuclideanGeometry.angle_nonneg _ _ _) (by unfold vang; exact EuclideanGeometry.angle_le_pi _ _ _)
  rw [X.cos_BL, RTri.cos_vang1]
  have hRc : (0 : ℝ) < X.R.c := by exact_mod_cast X.R.pc
  have ha0 : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  have hb0 : 0 < 1 - (X.a0 : ℝ) ^ 2 := by exact_mod_cast X.hbq
  have hA' : (X.R.a : ℝ) = X.a0 * X.R.c := by exact_mod_cast X.hA
  have hB' : (X.R.b : ℝ) = (1 - (X.a0 : ℝ) ^ 2) * X.R.c := by exact_mod_cast X.hB
  simp only [RTri.sw01]
  rw [hA', hB']
  have hs : X.s = (X.a0 : ℝ) / 2 := rfl
  rw [hs]
  field_simp
  ring

theorem trap_ratsim :
    RatSimDiss X.R.Δ (convexHull ℝ {pt (sm X.ρ (F5_BL X.s X.c)), pt (sm X.ρ (F5_BR X.s X.c)), pt (sm X.ρ (F5_R2 X.s X.c)),
      pt (sm X.ρ (F5_M X.s X.c))}) := by
  have hRc : (0 : ℝ) < X.R.c := by exact_mod_cast X.R.pc
  have hW : (0 : ℚ) < X.R.c * l5_BLBR X.a0 := mul_pos X.R.pc X.l_BLBR_pos
  have hD : (0 : ℚ) < X.R.c * l5_BLM X.a0 := mul_pos X.R.pc X.l_BLM_pos
  have hwn : ‖pt (sm X.ρ (F5_BR X.s X.c)) - pt (sm X.ρ (F5_BL X.s X.c))‖ = (((X.R.c * l5_BLBR X.a0 : ℚ)) : ℝ) := by
    rw [← dist_eq_norm, dist_comm, X.dBLBR]; push_cast; ring
  have hdn : ‖pt (sm X.ρ (F5_M X.s X.c)) - pt (sm X.ρ (F5_BL X.s X.c))‖ = (((X.R.c * l5_BLM X.a0 : ℚ)) : ℝ) := by
    rw [← dist_eq_norm, dist_comm, X.dBLM]; push_cast; ring
  have ha := X.ha0q
  have hb := X.hbq
  have hK := X.hKq
  have hN := X.hN
  obtain ⟨τq, hτdef⟩ : ∃ τq : ℚ, τq = (1 - X.a0 ^ 2) ^ 2 / (X.a0 ^ 2 * (X.a0 ^ 4 - X.a0 ^ 2 + 1)) := ⟨_, rfl⟩
  have hτpos : 0 < τq := by rw [hτdef]; positivity
  have hτ : τq = tTau X.R.sw01.a X.R.sw01.b X.R.sw01.c (X.R.c * l5_BLBR X.a0) (X.R.c * l5_BLM X.a0) := by
    have hc := X.R.pc
    have h1 : X.a0 ≠ 0 := ha.ne'
    have h2 : 1 - X.a0 ^ 2 ≠ 0 := hb.ne'
    have h3 : X.a0 ^ 4 - X.a0 ^ 2 + 1 ≠ 0 := hK.ne'
    have h4 : X.a0 ^ 4 - (1 - X.a0 ^ 2) ^ 3 ≠ 0 := hN.ne'
    simp only [tTau, RTri.sw01, X.hA, X.hB, l5_BLBR, l5_BLM]
    rw [hτdef]
    have h5 : X.R.c ≠ 0 := hc.ne'
    generalize hKK : X.a0 ^ 4 - X.a0 ^ 2 + 1 = Kq at *
    field_simp
    rw [← hKK]
    ring
  have hC : pt (sm X.ρ (F5_R2 X.s X.c)) - pt (sm X.ρ (F5_M X.s X.c)) =
      (τq : ℝ) • (pt (sm X.ρ (F5_BR X.s X.c)) - pt (sm X.ρ (F5_BL X.s X.c))) := by
    have hs : X.s = (X.a0 : ℝ) / 2 := rfl
    have ha0r : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
    have hKr : (0 : ℝ) < (X.a0 : ℝ) ^ 4 - (X.a0 : ℝ) ^ 2 + 1 := by exact_mod_cast X.hKq
    have hτr : (τq : ℝ) = (1 - (X.a0 : ℝ) ^ 2) ^ 2 / ((X.a0 : ℝ) ^ 2 * ((X.a0 : ℝ) ^ 4 - (X.a0 : ℝ) ^ 2 + 1)) := by
      rw [hτdef]; push_cast; ring
    have hKne : (X.a0 : ℝ) ^ 2 * ((X.a0 : ℝ) ^ 4 - (X.a0 : ℝ) ^ 2 + 1) ≠ 0 := by positivity
    have hτK : (τq : ℝ) * ((X.a0 : ℝ) ^ 2 * ((X.a0 : ℝ) ^ 4 - (X.a0 : ℝ) ^ 2 + 1)) = (1 - (X.a0 : ℝ) ^ 2) ^ 2 := by
      rw [hτr]; exact div_mul_cancel₀ _ hKne
    apply vec_smul5
    · simp only [Erdos634.L95C.sm, F5_R2, F5_M, F5_BR, F5_BL]; ring
    · simp only [Erdos634.L95C.sm, F5_R2, F5_M, F5_BR, F5_BL]
      rw [hs]
      linear_combination X.ρ * hτK
  have key := lemma22_ii_vert X.R.sw01 (pt (sm X.ρ (F5_BL X.s X.c))) (pt (sm X.ρ (F5_BR X.s X.c))) (pt (sm X.ρ (F5_R2 X.s X.c)))
    (pt (sm X.ρ (F5_M X.s X.c))) (X.R.c * l5_BLBR X.a0) (X.R.c * l5_BLM X.a0) hW hD hwn hdn X.hang_BLM τq hτ hτpos hC
  exact RatSimDiss.relabel (Δ := X.R.Δ) (Equiv.swap 0 1) key

/-! ### Assembly -/

noncomputable def cs (i : Fin 7) : Set Plane :=
  (fun z : Plane => X.ρ • z) '' (F5_tl X.s X.c X.s_pos X.s_lt X.c_pos X.hN' i).carrier

theorem cs_cover_disj :
    (⋃ i, X.cs i) = (fun z : Plane => X.ρ • z) '' (F5_T X.s X.c X.s_pos X.s_lt X.c_pos X.hN').carrier ∧
    Pairwise fun i j => Disjoint (interior (X.cs i)) (interior (X.cs j)) := by
  obtain ⟨hc, hd⟩ := F5_tiling X.s X.c X.s_pos X.s_lt X.c_pos X.hN'
  exact tiling_smul X.ρ_pos.ne' _ _ hc hd

theorem cs_closed (i : Fin 7) : IsClosed (X.cs i) := by
  unfold cs
  have : IsCompact ((fun z : Plane => X.ρ • z) '' (F5_tl X.s X.c X.s_pos X.s_lt X.c_pos X.hN' i).carrier) :=
    (F5_tl X.s X.c X.s_pos X.s_lt X.c_pos X.hN' i).isCompact.image (continuous_const_smul X.ρ)
  exact this.isClosed

theorem cs_trap : X.cs 5 ∪ X.cs 6 = convexHull ℝ {pt (sm X.ρ (F5_BL X.s X.c)), pt (sm X.ρ (F5_BR X.s X.c)),
    pt (sm X.ρ (F5_R2 X.s X.c)), pt (sm X.ρ (F5_M X.s X.c))} := by
  have hq := hull_quad_eq (F5_pos X.s X.c X.s_pos X.s_lt X.c_pos X.hN' 5) (F5_pos X.s X.c X.s_pos X.s_lt X.c_pos X.hN' 6)
    (F5_hB X.s X.c X.s_pos X.s_lt X.c_pos X.hN') (F5_hC X.s X.c X.s_pos X.s_lt X.c_pos X.hN')
  have e : ({pt (sm X.ρ (F5_BL X.s X.c)), pt (sm X.ρ (F5_BR X.s X.c)), pt (sm X.ρ (F5_R2 X.s X.c)), pt (sm X.ρ (F5_M X.s X.c))} : Set Plane)
      = (fun z : Plane => X.ρ • z) '' ({pt (F5_BL X.s X.c), pt (F5_BR X.s X.c), pt (F5_R2 X.s X.c), pt (F5_M X.s X.c)} : Set Plane) := by
    simp only [Set.image_insert_eq, Set.image_singleton, Erdos634.L95C.pt_sm]
  have e2 : ({pt (F5_BL X.s X.c), pt (F5_BR X.s X.c), pt (F5_R2 X.s X.c), pt (F5_M X.s X.c)} : Set Plane) =
      {pt (F5_BL X.s X.c), pt (F5_M X.s X.c), pt (F5_R2 X.s X.c), pt (F5_BR X.s X.c)} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto
  have hq2 : convexHull ℝ ({pt (F5_BL X.s X.c), pt (F5_M X.s X.c), pt (F5_R2 X.s X.c), pt (F5_BR X.s X.c)} : Set Plane) =
      (F5_tl X.s X.c X.s_pos X.s_lt X.c_pos X.hN' 5).carrier ∪ (F5_tl X.s X.c X.s_pos X.s_lt X.c_pos X.hN' 6).carrier := hq
  rw [e, Erdos634.L95C.F4.hull_smul, e2, hq2, Set.image_union]
  rfl

theorem dj (i j : Fin 7) (h : i ≠ j) : Disjoint (interior (X.cs i)) (interior (X.cs j)) := X.cs_cover_disj.2 h

theorem dUadd {S : Set Plane} (hS : IsClosed S) {l k : Fin 7} (hl : l ≠ k) (h : Disjoint (interior S) (interior (X.cs k))) :
    Disjoint (interior (S ∪ X.cs l)) (interior (X.cs k)) :=
  disjoint_interior_union' hS h (X.dj l k hl)

theorem cs_tile (i : Fin 5) (T : Tri) (hT : X.cs i.castSucc.castSucc = T.carrier) : X.cs i.castSucc.castSucc = T.carrier := hT

theorem cs_tile0 : X.cs 0 = (tri (sm X.ρ (F5_P X.s X.c)) (sm X.ρ (F5_R1 X.s X.c)) (sm X.ρ (F5_L1 X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F5_pos X.s X.c X.s_pos X.s_lt X.c_pos X.hN' 0))).carrier :=
  (carrier_tri_sm X.ρ_pos.ne' (F5_pos X.s X.c X.s_pos X.s_lt X.c_pos X.hN' 0)).symm
theorem cs_tile1 : X.cs 1 = (tri (sm X.ρ (F5_L1 X.s X.c)) (sm X.ρ (F5_R1 X.s X.c)) (sm X.ρ (F5_O X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F5_pos X.s X.c X.s_pos X.s_lt X.c_pos X.hN' 1))).carrier :=
  (carrier_tri_sm X.ρ_pos.ne' (F5_pos X.s X.c X.s_pos X.s_lt X.c_pos X.hN' 1)).symm
theorem cs_tile2 : X.cs 2 = (tri (sm X.ρ (F5_L1 X.s X.c)) (sm X.ρ (F5_O X.s X.c)) (sm X.ρ (F5_BL X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F5_pos X.s X.c X.s_pos X.s_lt X.c_pos X.hN' 2))).carrier :=
  (carrier_tri_sm X.ρ_pos.ne' (F5_pos X.s X.c X.s_pos X.s_lt X.c_pos X.hN' 2)).symm
theorem cs_tile3 : X.cs 3 = (tri (sm X.ρ (F5_O X.s X.c)) (sm X.ρ (F5_R1 X.s X.c)) (sm X.ρ (F5_R2 X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F5_pos X.s X.c X.s_pos X.s_lt X.c_pos X.hN' 3))).carrier :=
  (carrier_tri_sm X.ρ_pos.ne' (F5_pos X.s X.c X.s_pos X.s_lt X.c_pos X.hN' 3)).symm
theorem cs_tile4 : X.cs 4 = (tri (sm X.ρ (F5_O X.s X.c)) (sm X.ρ (F5_R2 X.s X.c)) (sm X.ρ (F5_M X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F5_pos X.s X.c X.s_pos X.s_lt X.c_pos X.hN' 4))).carrier :=
  (carrier_tri_sm X.ρ_pos.ne' (F5_pos X.s X.c X.s_pos X.s_lt X.c_pos X.hN' 4)).symm

theorem ratsim_all : RatSimDiss X.R.Δ (((((X.cs 5 ∪ X.cs 6) ∪ X.cs 0) ∪ X.cs 1) ∪ X.cs 2) ∪ X.cs 3 ∪ X.cs 4) := by
  have H : RatSimDiss X.R.Δ (X.cs 5 ∪ X.cs 6) := by rw [X.cs_trap]; exact X.trap_ratsim
  have t0 : RatSimDiss X.R.Δ (X.cs 0) := by rw [X.cs_tile0]; exact ratSimDiss_single5 _ X.tile0
  have t1 : RatSimDiss X.R.Δ (X.cs 1) := by rw [X.cs_tile1]; exact ratSimDiss_single5 _ X.tile1
  have t2 : RatSimDiss X.R.Δ (X.cs 2) := by rw [X.cs_tile2]; exact ratSimDiss_single5 _ X.tile2
  have t3 : RatSimDiss X.R.Δ (X.cs 3) := by rw [X.cs_tile3]; exact ratSimDiss_single5 _ X.tile3
  have t4 : RatSimDiss X.R.Δ (X.cs 4) := by rw [X.cs_tile4]; exact ratSimDiss_single5 _ X.tile4
  have c56 : IsClosed (X.cs 5 ∪ X.cs 6) := (X.cs_closed 5).union (X.cs_closed 6)
  have d56 : ∀ k : Fin 7, k ≠ 5 → k ≠ 6 → Disjoint (interior (X.cs 5 ∪ X.cs 6)) (interior (X.cs k)) :=
    fun k h5 h6 => disjoint_interior_union' (X.cs_closed 5) (X.dj 5 k (Ne.symm h5)) (X.dj 6 k (Ne.symm h6))
  -- accumulated sets
  have A0 := d56
  have c0 := c56.union (X.cs_closed 0)
  have A1 : ∀ k : Fin 7, k ≠ 5 → k ≠ 6 → k ≠ 0 → Disjoint (interior ((X.cs 5 ∪ X.cs 6) ∪ X.cs 0)) (interior (X.cs k)) :=
    fun k h5 h6 h0 => X.dUadd c56 (Ne.symm h0) (A0 k h5 h6)
  have c1 := c0.union (X.cs_closed 1)
  have A2 : ∀ k : Fin 7, k ≠ 5 → k ≠ 6 → k ≠ 0 → k ≠ 1 →
      Disjoint (interior (((X.cs 5 ∪ X.cs 6) ∪ X.cs 0) ∪ X.cs 1)) (interior (X.cs k)) :=
    fun k h5 h6 h0 h1 => X.dUadd c0 (Ne.symm h1) (A1 k h5 h6 h0)
  have c2 := c1.union (X.cs_closed 2)
  have A3 : ∀ k : Fin 7, k ≠ 5 → k ≠ 6 → k ≠ 0 → k ≠ 1 → k ≠ 2 →
      Disjoint (interior ((((X.cs 5 ∪ X.cs 6) ∪ X.cs 0) ∪ X.cs 1) ∪ X.cs 2)) (interior (X.cs k)) :=
    fun k h5 h6 h0 h1 h2 => X.dUadd c1 (Ne.symm h2) (A2 k h5 h6 h0 h1)
  have c3 := c2.union (X.cs_closed 3)
  have A4 : ∀ k : Fin 7, k ≠ 5 → k ≠ 6 → k ≠ 0 → k ≠ 1 → k ≠ 2 → k ≠ 3 →
      Disjoint (interior (((((X.cs 5 ∪ X.cs 6) ∪ X.cs 0) ∪ X.cs 1) ∪ X.cs 2) ∪ X.cs 3)) (interior (X.cs k)) :=
    fun k h5 h6 h0 h1 h2 h3 => X.dUadd c2 (Ne.symm h3) (A3 k h5 h6 h0 h1 h2)
  have s1 := RatSimDiss.union H t0 (A0 0 (by decide) (by decide))
  have s2 := RatSimDiss.union s1 t1 (A1 1 (by decide) (by decide) (by decide))
  have s3 := RatSimDiss.union s2 t2 (A2 2 (by decide) (by decide) (by decide) (by decide))
  have s4 := RatSimDiss.union s3 t3 (A3 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  exact RatSimDiss.union s4 t4 (A4 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

/-- The target `P BR BL`, labelled as in `thm24_fourth`: `T.pts 0 = BR`, `T.pts 1 = BL`, `T.pts 2 = P` (apex, angle `alpha`). -/
noncomputable def T0 : Tri :=
  (tri (sm X.ρ (F5_P X.s X.c)) (sm X.ρ (F5_BR X.s X.c)) (sm X.ρ (F5_BL X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F5_posT X.s X.c X.s_pos X.s_lt X.c_pos X.hN'))).relabel (finRotate 3)

theorem T0_carrier : X.T0.carrier = (fun z : Plane => X.ρ • z) '' (F5_T X.s X.c X.s_pos X.s_lt X.c_pos X.hN').carrier := by
  unfold T0
  rw [Erdos634.PlacementCompletenessR.relabel_carrier]
  exact carrier_tri_sm X.ρ_pos.ne' (F5_posT X.s X.c X.s_pos X.s_lt X.c_pos X.hN')

theorem T0_pts0 : X.T0.pts 0 = pt (sm X.ρ (F5_BR X.s X.c)) := rfl
theorem T0_pts1 : X.T0.pts 1 = pt (sm X.ρ (F5_BL X.s X.c)) := rfl
theorem T0_pts2 : X.T0.pts 2 = pt (sm X.ρ (F5_P X.s X.c)) := rfl

theorem union_eq : (((((X.cs 5 ∪ X.cs 6) ∪ X.cs 0) ∪ X.cs 1) ∪ X.cs 2) ∪ X.cs 3 ∪ X.cs 4) = X.T0.carrier := by
  rw [T0_carrier, ← X.cs_cover_disj.1]
  ext x
  simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
  try simp [Fin.exists_fin_succ]
  try tauto

theorem T0_ratsim : RatSimDiss X.R.Δ X.T0.carrier := by
  rw [← X.union_eq]; exact X.ratsim_all

theorem T0_iso : dist (X.T0.pts 2) (X.T0.pts 0) = dist (X.T0.pts 2) (X.T0.pts 1) := by
  rw [T0_pts0, T0_pts1, T0_pts2, X.dPBR, X.dPBL]
  unfold l5_PBR l5_PBL
  rfl

theorem T0_angle : cornerAngle (X.T0.pts 0) (X.T0.pts 2) (X.T0.pts 1) =
    cornerAngle (X.R.Δ.pts 1) (X.R.Δ.pts 0) (X.R.Δ.pts 2) := by
  have h1 : cornerAngle (X.R.Δ.pts 1) (X.R.Δ.pts 0) (X.R.Δ.pts 2) = vang X.R.Δ 0 := rfl
  rw [h1]
  show ∠ (X.T0.pts 0) (X.T0.pts 2) (X.T0.pts 1) = vang X.R.Δ 0
  apply LaczL35.angle_eq_of_cos (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)
    (by unfold vang; exact EuclideanGeometry.angle_nonneg _ _ _) (by unfold vang; exact EuclideanGeometry.angle_le_pi _ _ _)
  rw [RTri.cos_vang0]
  have law := law_cos (X.T0.pts 0) (X.T0.pts 2) (X.T0.pts 1)
  rw [T0_pts0, T0_pts1, T0_pts2] at law ⊢
  simp only [← sq] at law
  have hBRP : dist (pt (sm X.ρ (F5_BR X.s X.c))) (pt (sm X.ρ (F5_P X.s X.c))) = X.R.c * (l5_PBR X.a0 : ℝ) := by
    rw [dist_comm]; exact X.dPBR
  have hBLP : dist (pt (sm X.ρ (F5_BL X.s X.c))) (pt (sm X.ρ (F5_P X.s X.c))) = X.R.c * (l5_PBL X.a0 : ℝ) := by
    rw [dist_comm]; exact X.dPBL
  have hBLBR' : dist (pt (sm X.ρ (F5_BR X.s X.c))) (pt (sm X.ρ (F5_BL X.s X.c))) = X.R.c * (l5_BLBR X.a0 : ℝ) := by
    rw [dist_comm]; exact X.dBLBR
  have hl : (l5_BLBR X.a0 : ℝ) = (X.a0 : ℝ) * (l5_PBR X.a0 : ℝ) := by
    have ha0r : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
    have hb0r : (0 : ℝ) < 1 - (X.a0 : ℝ) ^ 2 := by exact_mod_cast X.hbq
    unfold l5_BLBR l5_PBR; push_cast; field_simp
  have hl2 : (l5_PBL X.a0 : ℝ) = (l5_PBR X.a0 : ℝ) := rfl
  rw [hBLBR', hBRP, hBLP, hl, hl2] at law
  set cs' := Real.cos (∠ (pt (sm X.ρ (F5_BR X.s X.c))) (pt (sm X.ρ (F5_P X.s X.c))) (pt (sm X.ρ (F5_BL X.s X.c)))) with hcs'
  have hRc : (0 : ℝ) < X.R.c := by exact_mod_cast X.R.pc
  have h3 : (0 : ℝ) < l5_PBR X.a0 := by exact_mod_cast X.l_PBR_pos
  have hpos : 0 < (X.R.c * (l5_PBR X.a0 : ℝ)) ^ 2 := by positivity
  have key : (X.R.c * (l5_PBR X.a0 : ℝ)) ^ 2 * (2 * cs') = (X.R.c * (l5_PBR X.a0 : ℝ)) ^ 2 * (2 - (X.a0 : ℝ) ^ 2) := by
    linear_combination law
  have h2 := mul_left_cancel₀ hpos.ne' key
  have e : cs' = (2 - (X.a0 : ℝ) ^ 2) / 2 := by linarith
  have ha0 : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  have hb0 : 0 < 1 - (X.a0 : ℝ) ^ 2 := by exact_mod_cast X.hbq
  have hA' : (X.R.a : ℝ) = X.a0 * X.R.c := by exact_mod_cast X.hA
  have hB' : (X.R.b : ℝ) = (1 - (X.a0 : ℝ) ^ 2) * X.R.c := by exact_mod_cast X.hB
  rw [e, hA', hB']
  field_simp
  ring

end Ctx

open Erdos634.Realizable in
/-- The conclusion of `LaczL26.thm24_fourth`, as a proposition. -/
def Thm24Fourth (R : RTri) : Prop :=
  ∃ (T : Tri) (q : ℕ) (hq : 0 < q) (M : ℕ)
    (C : Erdos634.RegionDissection.CongruentRegionDissection M),
    C.region = T.carrier ∧
    C.model = scaleTri (1 / (q : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hq)).ne' R.Δ ∧
    dist (T.pts 2) (T.pts 0) = dist (T.pts 2) (T.pts 1) ∧
    cornerAngle (T.pts 0) (T.pts 2) (T.pts 1) = cornerAngle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2)

/-- **Theorem 2.4, fourth triple `(alpha, alpha+beta, alpha+beta)` for `N(a0) > 0`, from the picture of Fig. 5**: same statement and hypotheses as `LaczL26.thm24_fourth`. -/
theorem fig5_bridge (R : RTri) (a0 : ℚ) (ha0 : 0 < a0) (ha1 : a0 < 1)
    (hA : R.a = a0 * R.c) (hB : R.b = (1 - a0 ^ 2) * R.c) (hN : 0 < a0 ^ 4 - (1 - a0 ^ 2) ^ 3) : Thm24Fourth R := by
  let X : Ctx := ⟨R, a0, ha0, ha1, hA, hB, hN⟩
  obtain ⟨q, hq, M, C, hC1, hC2⟩ := RatSimDiss.toCongruent R.rational X.T0_ratsim
  exact ⟨X.T0, q, hq, M, C, hC1, hC2, X.T0_iso, X.T0_angle⟩

theorem fig5_agrees (R : RTri) (a0 : ℚ) (ha0 : 0 < a0) (ha1 : a0 < 1)
    (hA : R.a = a0 * R.c) (hB : R.b = (1 - a0 ^ 2) * R.c) (hN : 0 < a0 ^ 4 - (1 - a0 ^ 2) ^ 3) : Thm24Fourth R :=
  Erdos634.LaczL26.thm24_fourth R a0 ha0 ha1 hA hB hN

end Erdos634.L95C.F5
#print axioms Erdos634.L95C.F5.fig5_bridge
