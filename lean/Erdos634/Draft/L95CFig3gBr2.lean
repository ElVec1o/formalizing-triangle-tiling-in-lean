import Erdos634.Draft.L95CFig3gBr1

/-!
# L95C F3gBr2: trapezoid, assembly and the printed Theorem 2.3 from the picture of Fig. 3 (pi/4 < alpha < pi/3) (Stage C4/C6 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.3, Lemma 2.2, Fig. 3), Beeson (arXiv 1206.2229), Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
The four tiles and the isosceles trapezoid `G E B A` (`G E || A B`, legs `E B = A G`; base `W = |G E|`, leg `|A G|`, angle `alpha` at `G`, `tau = |A B| / W = (4k^2-1)^2 / (2 (8 k^4 - 4 k^2 + 1))`) by the vertex form of Lemma 2.2(iii)
for `R.sw01`; target `G F C`.  `L95CFig3Bridge.fig3_bridge_gt` (and `fig3_bridge`) has the conclusion and the hypotheses of `Laczkovich9t.thm23_first` (plus the regime hypothesis).
-/

namespace Erdos634.L95C.F3g

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom Erdos634.AreaDet Erdos634.L95C.Gen Erdos634.LaczL22 Erdos634.LaczL21 Erdos634.LaczL35
  Erdos634.LaczTrapChart EuclideanGeometry Erdos634.L95C.F3

theorem dist_of_dsq3 (p q : P2) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (h : dsq p q = ℓ ^ 2) : dist (pt p) (pt q) = ℓ := by
  have h1 := Erdos634.L95C.dist_pt_sq p q
  rw [h] at h1
  exact (sq_eq_sq₀ dist_nonneg hℓ).mp h1

theorem vec_smul3 {p q p' q' : P2} (t : ℝ) (h1 : p.1 - q.1 = t * (p'.1 - q'.1)) (h2 : p.2 - q.2 = t * (p'.2 - q'.2)) :
    pt p - pt q = t • (pt p' - pt q') := by
  simp only [pt]
  rw [mkPt_sub, mkPt_sub, mkPt_smul, h1, h2]

theorem ratSimDiss_single3 {Δ : Tri} (T : Tri) (h : RatSimTile Δ T) : RatSimDiss Δ T.carrier :=
  ⟨Unit, inferInstance, fun _ => T, Set.iUnion_const _, fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => h⟩

theorem F3g_hB (s c : ℝ) (hs : (19/50 : ℝ) < s) (hs2 : s < 1 / 2) (hc : 0 < c) (hN : 0 < F3g__FN s) :
    0 ≤ D3 (F3g_G s c) (F3g_E s c) (F3g_A s c) := by
  have e : D3 (F3g_G s c) (F3g_E s c) (F3g_A s c) = D3 (F3g_G s c) (F3g_E s c) (F3g_B s c) := by
    simp only [D3, det3, F3g_G, F3g_E, F3g_A, F3g_B]; ring
  rw [e]; exact (F3g_pos s c hs hs2 hc hN 4).le

theorem F3g_hC (s c : ℝ) (hs : (19/50 : ℝ) < s) (hs2 : s < 1 / 2) (hc : 0 < c) (hN : 0 < F3g__FN s) :
    0 ≤ D3 (F3g_E s c) (F3g_B s c) (F3g_A s c) := by
  have e : D3 (F3g_E s c) (F3g_B s c) (F3g_A s c) = D3 (F3g_G s c) (F3g_B s c) (F3g_A s c) := by
    simp only [D3, det3, F3g_G, F3g_E, F3g_A, F3g_B]; ring
  rw [e]; exact (F3g_pos s c hs hs2 hc hN 5).le

namespace Ctx

variable (X : Ctx)

theorem W_pos : (0 : ℚ) < X.R.a * l3g_GE X.k := by
  have := X.k_pos; have := X.e8_pos; have := X.a_pos
  unfold l3g_GE; positivity

theorem Dd_pos : (0 : ℚ) < X.R.a * l3g_AG X.k := by
  have := X.a_pos
  unfold l3g_AG; positivity

theorem dGE : dist (pt (sm X.ρ (F3g_G X.s X.c))) (pt (sm X.ρ (F3g_E X.s X.c))) = (X.R.a : ℝ) * (l3g_GE X.k : ℝ) :=
  dist_of_dsq3 _ _ _ (mul_nonneg (by exact_mod_cast X.R.pa.le) (by exact_mod_cast (by have := X.k_pos; have := X.e8_pos; unfold l3g_GE; positivity : (0 : ℚ) ≤ l3g_GE X.k))) X.dsqX_GE

theorem dAG : dist (pt (sm X.ρ (F3g_A X.s X.c))) (pt (sm X.ρ (F3g_G X.s X.c))) = (X.R.a : ℝ) * (l3g_AG X.k : ℝ) :=
  dist_of_dsq3 _ _ _ (mul_nonneg (by exact_mod_cast X.R.pa.le) (by exact_mod_cast (by unfold l3g_AG; positivity : (0 : ℚ) ≤ l3g_AG X.k))) X.dsqX_AG

theorem cos_EGA : Real.cos (∠ (pt (sm X.ρ (F3g_E X.s X.c))) (pt (sm X.ρ (F3g_G X.s X.c))) (pt (sm X.ρ (F3g_A X.s X.c)))) = (X.k : ℝ) := by
  have law := law_cos (pt (sm X.ρ (F3g_E X.s X.c))) (pt (sm X.ρ (F3g_G X.s X.c))) (pt (sm X.ρ (F3g_A X.s X.c)))
  simp only [← sq] at law
  have hEA : dist (pt (sm X.ρ (F3g_E X.s X.c))) (pt (sm X.ρ (F3g_A X.s X.c))) ^ 2 = (X.R.a : ℝ) ^ 2 * ((256*(X.k:ℝ)^10 - 256*(X.k:ℝ)^8 + 112*(X.k:ℝ)^6 - 24*(X.k:ℝ)^4 + 2*(X.k:ℝ)^2 + 1/4) : ℝ) := by
    rw [Erdos634.L95C.dist_pt_sq]; exact X.dsqX_EA
  have h1 : dist (pt (sm X.ρ (F3g_E X.s X.c))) (pt (sm X.ρ (F3g_G X.s X.c))) = (X.R.a : ℝ) * (l3g_GE X.k : ℝ) := by
    rw [dist_comm]; exact X.dGE
  rw [hEA, h1, X.dAG] at law
  set cs' := Real.cos (∠ (pt (sm X.ρ (F3g_E X.s X.c))) (pt (sm X.ρ (F3g_G X.s X.c))) (pt (sm X.ρ (F3g_A X.s X.c)))) with hcs'
  unfold l3g_GE l3g_AG at law
  push_cast at law
  have hk := X.k_pos
  have he8 := X.e8_pos
  have hkr : (0 : ℝ) < X.k := by exact_mod_cast hk
  have her : (0 : ℝ) < 8 * (X.k : ℝ) ^ 4 - 4 * (X.k : ℝ) ^ 2 + 1 := by exact_mod_cast he8
  have har : (0 : ℝ) < X.R.a := by exact_mod_cast X.R.pa
  have hpos : 0 < (X.R.a : ℝ) ^ 2 * (2 * (X.k : ℝ) * (8 * (X.k : ℝ) ^ 4 - 4 * (X.k : ℝ) ^ 2 + 1)) := by positivity
  have key : ((X.R.a : ℝ) ^ 2 * (2 * (X.k : ℝ) * (8 * (X.k : ℝ) ^ 4 - 4 * (X.k : ℝ) ^ 2 + 1))) * cs' =
      ((X.R.a : ℝ) ^ 2 * (2 * (X.k : ℝ) * (8 * (X.k : ℝ) ^ 4 - 4 * (X.k : ℝ) ^ 2 + 1))) * X.k := by
    linear_combination law
  exact mul_left_cancel₀ hpos.ne' key

theorem hang_EGA : ∠ (pt (sm X.ρ (F3g_E X.s X.c))) (pt (sm X.ρ (F3g_G X.s X.c))) (pt (sm X.ρ (F3g_A X.s X.c))) = vang X.R.sw01.Δ 1 := by
  apply LaczL35.angle_eq_of_cos (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)
    (by unfold vang; exact EuclideanGeometry.angle_nonneg _ _ _) (by unfold vang; exact EuclideanGeometry.angle_le_pi _ _ _)
  rw [X.cos_EGA, RTri.cos_vang1]
  simp only [RTri.sw01]
  have hB' : (X.R.b : ℝ) = 2 * X.k * X.R.a := by exact_mod_cast X.hB
  have hC' : (X.R.c : ℝ) = (4 * (X.k : ℝ) ^ 2 - 1) * X.R.a := by exact_mod_cast X.hC
  have har : (0 : ℝ) < X.R.a := by exact_mod_cast X.R.pa
  have hkr : (0 : ℝ) < X.k := by exact_mod_cast X.k_pos
  have hqr : (0 : ℝ) < 4 * (X.k : ℝ) ^ 2 - 1 := by exact_mod_cast X.q_pos
  rw [hB', hC']
  rw [eq_div_iff (ne_of_gt (by positivity))]
  ring

theorem hτ_I : tTauI X.R.sw01.a X.R.sw01.b X.R.sw01.c (X.R.a * l3g_GE X.k) (X.R.a * l3g_AG X.k) =
    (4 * X.k ^ 2 - 1) ^ 2 / (2 * (8 * X.k ^ 4 - 4 * X.k ^ 2 + 1)) := by
  have h1 := X.k_pos
  have h2 := X.q_pos
  have h3 := X.e8_pos
  have h4 := X.a_pos
  simp only [tTauI, RTri.sw01, X.hB, X.hC, l3g_GE, l3g_AG]
  have h5 : X.R.a ≠ 0 := h4.ne'
  have h6 : X.k ≠ 0 := h1.ne'
  generalize hq : 4 * X.k ^ 2 - 1 = Q at *
  generalize hE : 8 * X.k ^ 4 - 4 * X.k ^ 2 + 1 = E at *
  have hQ : Q ≠ 0 := h2.ne'
  have hE' : E ≠ 0 := h3.ne'
  field_simp
  rw [← hq, ← hE]
  ring

theorem trap_ratsim : RatSimDiss X.R.Δ (convexHull ℝ {pt (sm X.ρ (F3g_G X.s X.c)), pt (sm X.ρ (F3g_E X.s X.c)),
    pt (sm X.ρ (F3g_B X.s X.c)), pt (sm X.ρ (F3g_A X.s X.c))}) := by
  have hW := X.W_pos
  have hD := X.Dd_pos
  have hwn : ‖pt (sm X.ρ (F3g_E X.s X.c)) - pt (sm X.ρ (F3g_G X.s X.c))‖ = (((X.R.a * l3g_GE X.k : ℚ)) : ℝ) := by
    rw [← dist_eq_norm, dist_comm, X.dGE]; push_cast; ring
  have hdn : ‖pt (sm X.ρ (F3g_A X.s X.c)) - pt (sm X.ρ (F3g_G X.s X.c))‖ = (((X.R.a * l3g_AG X.k : ℚ)) : ℝ) := by
    rw [← dist_eq_norm, X.dAG]; push_cast; ring
  have hτ := X.hτ_I
  have hτpos : 0 < tTauI X.R.sw01.a X.R.sw01.b X.R.sw01.c (X.R.a * l3g_GE X.k) (X.R.a * l3g_AG X.k) := by
    rw [hτ]; have := X.q_pos; have := X.e8_pos; positivity
  have hC : pt (sm X.ρ (F3g_B X.s X.c)) - pt (sm X.ρ (F3g_A X.s X.c)) =
      ((tTauI X.R.sw01.a X.R.sw01.b X.R.sw01.c (X.R.a * l3g_GE X.k) (X.R.a * l3g_AG X.k) : ℚ) : ℝ) •
        (pt (sm X.ρ (F3g_E X.s X.c)) - pt (sm X.ρ (F3g_G X.s X.c))) := by
    rw [hτ]
    push_cast
    have hks := X.hks
    have h2e8 : (2 * (8 * (X.k : ℝ) ^ 4 - 4 * (X.k : ℝ) ^ 2 + 1)) ≠ 0 := by
      have : (0 : ℝ) < 8 * (X.k : ℝ) ^ 4 - 4 * (X.k : ℝ) ^ 2 + 1 := by exact_mod_cast X.e8_pos
      positivity
    have hτK : (((4 * (X.k : ℝ) ^ 2 - 1) ^ 2 / (2 * (8 * (X.k : ℝ) ^ 4 - 4 * (X.k : ℝ) ^ 2 + 1)))) * (2 * (8 * (X.k : ℝ) ^ 4 - 4 * (X.k : ℝ) ^ 2 + 1)) = (4 * (X.k : ℝ) ^ 2 - 1) ^ 2 :=
      div_mul_cancel₀ _ h2e8
    apply vec_smul3
    · simp only [Erdos634.L95C.sm, F3g_B, F3g_A, F3g_E, F3g_G]
      rw [← hks] at hτK h2e8 ⊢
      apply mul_left_cancel₀ h2e8
      linear_combination (-(X.ρ * X.c * (1024*X.s^11 - 2560*X.s^9 + 2432*X.s^7 - 1088*X.s^5 + 232*X.s^3 - 20*X.s))) * hτK + (2 * (8 * (1 - 2 * X.s ^ 2) ^ 4 - 4 * (1 - 2 * X.s ^ 2) ^ 2 + 1)) * 0
    · simp only [Erdos634.L95C.sm, F3g_B, F3g_A, F3g_E, F3g_G]; ring
  have key := lemma22_iii_vert X.R.sw01 (pt (sm X.ρ (F3g_G X.s X.c))) (pt (sm X.ρ (F3g_E X.s X.c))) (pt (sm X.ρ (F3g_B X.s X.c)))
    (pt (sm X.ρ (F3g_A X.s X.c))) (X.R.a * l3g_GE X.k) (X.R.a * l3g_AG X.k) hW hD hwn hdn X.hang_EGA hτpos hC
  exact RatSimDiss.relabel (Δ := X.R.Δ) (Equiv.swap 0 1) key

noncomputable def cs (i : Fin 6) : Set Plane :=
  (fun z : Plane => X.ρ • z) '' (F3g_tl X.s X.c X.hs' X.s_lt X.c_pos X.hN' i).carrier

theorem cs_cover_disj :
    (⋃ i, X.cs i) = (fun z : Plane => X.ρ • z) '' (F3g_T X.s X.c X.hs' X.s_lt X.c_pos X.hN').carrier ∧
    Pairwise fun i j => Disjoint (interior (X.cs i)) (interior (X.cs j)) := by
  obtain ⟨hc, hd⟩ := F3g_tiling X.s X.c X.hs' X.s_lt X.c_pos X.hN'
  exact tiling_smul X.ρ_pos.ne' _ _ hc hd

theorem cs_closed (i : Fin 6) : IsClosed (X.cs i) := by
  unfold cs
  have : IsCompact ((fun z : Plane => X.ρ • z) '' (F3g_tl X.s X.c X.hs' X.s_lt X.c_pos X.hN' i).carrier) :=
    (F3g_tl X.s X.c X.hs' X.s_lt X.c_pos X.hN' i).isCompact.image (continuous_const_smul X.ρ)
  exact this.isClosed

theorem cs_trap : X.cs 4 ∪ X.cs 5 = convexHull ℝ {pt (sm X.ρ (F3g_G X.s X.c)), pt (sm X.ρ (F3g_E X.s X.c)),
    pt (sm X.ρ (F3g_B X.s X.c)), pt (sm X.ρ (F3g_A X.s X.c))} := by
  have hq := hull_quad_eq (F3g_pos X.s X.c X.hs' X.s_lt X.c_pos X.hN' 4) (F3g_pos X.s X.c X.hs' X.s_lt X.c_pos X.hN' 5)
    (F3g_hB X.s X.c X.hs' X.s_lt X.c_pos X.hN') (F3g_hC X.s X.c X.hs' X.s_lt X.c_pos X.hN')
  have e : ({pt (sm X.ρ (F3g_G X.s X.c)), pt (sm X.ρ (F3g_E X.s X.c)), pt (sm X.ρ (F3g_B X.s X.c)), pt (sm X.ρ (F3g_A X.s X.c))} : Set Plane)
      = (fun z : Plane => X.ρ • z) '' ({pt (F3g_G X.s X.c), pt (F3g_E X.s X.c), pt (F3g_B X.s X.c), pt (F3g_A X.s X.c)} : Set Plane) := by
    simp only [Set.image_insert_eq, Set.image_singleton, Erdos634.L95C.pt_sm]
  have hq2 : convexHull ℝ ({pt (F3g_G X.s X.c), pt (F3g_E X.s X.c), pt (F3g_B X.s X.c), pt (F3g_A X.s X.c)} : Set Plane) =
      (F3g_tl X.s X.c X.hs' X.s_lt X.c_pos X.hN' 4).carrier ∪ (F3g_tl X.s X.c X.hs' X.s_lt X.c_pos X.hN' 5).carrier := hq
  rw [e, Erdos634.L95C.F4.hull_smul, hq2, Set.image_union]
  rfl

theorem dj (i j : Fin 6) (h : i ≠ j) : Disjoint (interior (X.cs i)) (interior (X.cs j)) := X.cs_cover_disj.2 h

theorem dUadd {S : Set Plane} (hS : IsClosed S) {l k : Fin 6} (hl : l ≠ k) (h : Disjoint (interior S) (interior (X.cs k))) :
    Disjoint (interior (S ∪ X.cs l)) (interior (X.cs k)) :=
  disjoint_interior_union' hS h (X.dj l k hl)

theorem cs_tile0 : X.cs 0 = (tri (sm X.ρ (F3g_A X.s X.c)) (sm X.ρ (F3g_B X.s X.c)) (sm X.ρ (F3g_C X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F3g_pos X.s X.c X.hs' X.s_lt X.c_pos X.hN' 0))).carrier :=
  (carrier_tri_sm X.ρ_pos.ne' (F3g_pos X.s X.c X.hs' X.s_lt X.c_pos X.hN' 0)).symm
theorem cs_tile1 : X.cs 1 = (tri (sm X.ρ (F3g_B X.s X.c)) (sm X.ρ (F3g_D X.s X.c)) (sm X.ρ (F3g_C X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F3g_pos X.s X.c X.hs' X.s_lt X.c_pos X.hN' 1))).carrier :=
  (carrier_tri_sm X.ρ_pos.ne' (F3g_pos X.s X.c X.hs' X.s_lt X.c_pos X.hN' 1)).symm
theorem cs_tile2 : X.cs 2 = (tri (sm X.ρ (F3g_B X.s X.c)) (sm X.ρ (F3g_E X.s X.c)) (sm X.ρ (F3g_D X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F3g_pos X.s X.c X.hs' X.s_lt X.c_pos X.hN' 2))).carrier :=
  (carrier_tri_sm X.ρ_pos.ne' (F3g_pos X.s X.c X.hs' X.s_lt X.c_pos X.hN' 2)).symm
theorem cs_tile3 : X.cs 3 = (tri (sm X.ρ (F3g_D X.s X.c)) (sm X.ρ (F3g_E X.s X.c)) (sm X.ρ (F3g_F X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F3g_pos X.s X.c X.hs' X.s_lt X.c_pos X.hN' 3))).carrier :=
  (carrier_tri_sm X.ρ_pos.ne' (F3g_pos X.s X.c X.hs' X.s_lt X.c_pos X.hN' 3)).symm

theorem ratsim_all : RatSimDiss X.R.Δ (((((X.cs 4 ∪ X.cs 5) ∪ X.cs 0) ∪ X.cs 1) ∪ X.cs 2) ∪ X.cs 3) := by
  have H : RatSimDiss X.R.Δ (X.cs 4 ∪ X.cs 5) := by rw [X.cs_trap]; exact X.trap_ratsim
  have t0 : RatSimDiss X.R.Δ (X.cs 0) := by rw [X.cs_tile0]; exact ratSimDiss_single3 _ X.tile0
  have t1 : RatSimDiss X.R.Δ (X.cs 1) := by rw [X.cs_tile1]; exact ratSimDiss_single3 _ X.tile1
  have t2 : RatSimDiss X.R.Δ (X.cs 2) := by rw [X.cs_tile2]; exact ratSimDiss_single3 _ X.tile2
  have t3 : RatSimDiss X.R.Δ (X.cs 3) := by rw [X.cs_tile3]; exact ratSimDiss_single3 _ X.tile3
  have c45 : IsClosed (X.cs 4 ∪ X.cs 5) := (X.cs_closed 4).union (X.cs_closed 5)
  have A0 : ∀ k : Fin 6, k ≠ 4 → k ≠ 5 → Disjoint (interior (X.cs 4 ∪ X.cs 5)) (interior (X.cs k)) :=
    fun k h4 h5 => disjoint_interior_union' (X.cs_closed 4) (X.dj 4 k (Ne.symm h4)) (X.dj 5 k (Ne.symm h5))
  have c0 := c45.union (X.cs_closed 0)
  have A1 : ∀ k : Fin 6, k ≠ 4 → k ≠ 5 → k ≠ 0 → Disjoint (interior ((X.cs 4 ∪ X.cs 5) ∪ X.cs 0)) (interior (X.cs k)) :=
    fun k h4 h5 h0 => X.dUadd c45 (Ne.symm h0) (A0 k h4 h5)
  have c1 := c0.union (X.cs_closed 1)
  have A2 : ∀ k : Fin 6, k ≠ 4 → k ≠ 5 → k ≠ 0 → k ≠ 1 →
      Disjoint (interior (((X.cs 4 ∪ X.cs 5) ∪ X.cs 0) ∪ X.cs 1)) (interior (X.cs k)) :=
    fun k h4 h5 h0 h1 => X.dUadd c0 (Ne.symm h1) (A1 k h4 h5 h0)
  have c2 := c1.union (X.cs_closed 2)
  have A3 : ∀ k : Fin 6, k ≠ 4 → k ≠ 5 → k ≠ 0 → k ≠ 1 → k ≠ 2 →
      Disjoint (interior ((((X.cs 4 ∪ X.cs 5) ∪ X.cs 0) ∪ X.cs 1) ∪ X.cs 2)) (interior (X.cs k)) :=
    fun k h4 h5 h0 h1 h2 => X.dUadd c1 (Ne.symm h2) (A2 k h4 h5 h0 h1)
  have s1 := RatSimDiss.union H t0 (A0 0 (by decide) (by decide))
  have s2 := RatSimDiss.union s1 t1 (A1 1 (by decide) (by decide) (by decide))
  have s3 := RatSimDiss.union s2 t2 (A2 2 (by decide) (by decide) (by decide) (by decide))
  exact RatSimDiss.union s3 t3 (A3 3 (by decide) (by decide) (by decide) (by decide) (by decide))

noncomputable def T0 : Tri :=
  tri (sm X.ρ (F3g_G X.s X.c)) (sm X.ρ (F3g_F X.s X.c)) (sm X.ρ (F3g_C X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F3g_posT X.s X.c X.hs' X.s_lt X.c_pos X.hN'))

theorem T0_carrier : X.T0.carrier = (fun z : Plane => X.ρ • z) '' (F3g_T X.s X.c X.hs' X.s_lt X.c_pos X.hN').carrier :=
  carrier_tri_sm X.ρ_pos.ne' (F3g_posT X.s X.c X.hs' X.s_lt X.c_pos X.hN')

theorem T0_pts0 : X.T0.pts 0 = pt (sm X.ρ (F3g_G X.s X.c)) := rfl
theorem T0_pts1 : X.T0.pts 1 = pt (sm X.ρ (F3g_F X.s X.c)) := rfl
theorem T0_pts2 : X.T0.pts 2 = pt (sm X.ρ (F3g_C X.s X.c)) := rfl

theorem union_eq : (((((X.cs 4 ∪ X.cs 5) ∪ X.cs 0) ∪ X.cs 1) ∪ X.cs 2) ∪ X.cs 3) = X.T0.carrier := by
  rw [T0_carrier, ← X.cs_cover_disj.1]
  ext x
  simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
  try simp [Fin.exists_fin_succ]
  try tauto

theorem T0_ratsim : RatSimDiss X.R.Δ X.T0.carrier := by
  rw [← X.union_eq]; exact X.ratsim_all

theorem cosA3 : Real.cos (vang X.R.Δ 0) = (X.k : ℝ) := by
  rw [RTri.cos_vang0]
  have hB' : (X.R.b : ℝ) = 2 * X.k * X.R.a := by exact_mod_cast X.hB
  have hC' : (X.R.c : ℝ) = (4 * (X.k : ℝ) ^ 2 - 1) * X.R.a := by exact_mod_cast X.hC
  have har : (0 : ℝ) < X.R.a := by exact_mod_cast X.R.pa
  have hkr : (0 : ℝ) < X.k := by exact_mod_cast X.k_pos
  have hqr : (0 : ℝ) < 4 * (X.k : ℝ) ^ 2 - 1 := by exact_mod_cast X.q_pos
  rw [hB', hC', eq_comm, eq_div_iff (ne_of_gt (by positivity))]
  ring

theorem dGF : dist (pt (sm X.ρ (F3g_G X.s X.c))) (pt (sm X.ρ (F3g_F X.s X.c))) = (X.R.a : ℝ) * (l3g_GF X.k : ℝ) :=
  dist_of_dsq3 _ _ _ (mul_nonneg (by exact_mod_cast X.R.pa.le) (by exact_mod_cast (by have := X.k_pos; have := X.e16_pos; unfold l3g_GF; positivity : (0 : ℚ) ≤ l3g_GF X.k))) X.dsqX_GF
theorem dFC : dist (pt (sm X.ρ (F3g_F X.s X.c))) (pt (sm X.ρ (F3g_C X.s X.c))) = (X.R.a : ℝ) * (l3g_FC X.k : ℝ) :=
  dist_of_dsq3 _ _ _ (mul_nonneg (by exact_mod_cast X.R.pa.le) (by exact_mod_cast (by have := X.k_pos; have := X.e16_pos; unfold l3g_FC; positivity : (0 : ℚ) ≤ l3g_FC X.k))) X.dsqX_FC
theorem dCG : dist (pt (sm X.ρ (F3g_C X.s X.c))) (pt (sm X.ρ (F3g_G X.s X.c))) = (X.R.a : ℝ) * (l3g_CG X.k : ℝ) :=
  dist_of_dsq3 _ _ _ (mul_nonneg (by exact_mod_cast X.R.pa.le) (by exact_mod_cast (by have := X.k_pos; have := X.e16_pos; unfold l3g_CG; positivity : (0 : ℚ) ≤ l3g_CG X.k))) X.dsqX_CG

theorem keyk (cs' : ℝ) (h : ((X.R.a : ℝ) * (l3g_FC X.k : ℝ)) ^ 2 = ((X.R.a : ℝ) * (l3g_GF X.k : ℝ)) ^ 2 + ((X.R.a : ℝ) * (l3g_CG X.k : ℝ)) ^ 2 -
      2 * ((X.R.a : ℝ) * (l3g_GF X.k : ℝ)) * ((X.R.a : ℝ) * (l3g_CG X.k : ℝ)) * cs') : cs' = X.k := by
  unfold l3g_FC l3g_GF l3g_CG at h
  push_cast at h
  have hk := X.k_pos
  have he := X.e16_pos
  have hkr : (0 : ℝ) < X.k := by exact_mod_cast hk
  have her : (0 : ℝ) < 16 * (X.k : ℝ) ^ 4 - 4 * (X.k : ℝ) ^ 2 + 1 := by exact_mod_cast he
  have har : (0 : ℝ) < X.R.a := by exact_mod_cast X.R.pa
  have hpos : 0 < (X.R.a : ℝ) ^ 2 * (X.k : ℝ) * (16 * (X.k : ℝ) ^ 4 - 4 * (X.k : ℝ) ^ 2 + 1) ^ 2 := by positivity
  have key : ((X.R.a : ℝ) ^ 2 * (X.k : ℝ) * (16 * (X.k : ℝ) ^ 4 - 4 * (X.k : ℝ) ^ 2 + 1) ^ 2) * cs' =
      ((X.R.a : ℝ) ^ 2 * (X.k : ℝ) * (16 * (X.k : ℝ) ^ 4 - 4 * (X.k : ℝ) ^ 2 + 1) ^ 2) * X.k := by
    linear_combination h
  exact mul_left_cancel₀ hpos.ne' key

theorem keyk2 (cs' : ℝ) (h : ((X.R.a : ℝ) * (l3g_CG X.k : ℝ)) ^ 2 = ((X.R.a : ℝ) * (l3g_FC X.k : ℝ)) ^ 2 + ((X.R.a : ℝ) * (l3g_GF X.k : ℝ)) ^ 2 -
      2 * ((X.R.a : ℝ) * (l3g_FC X.k : ℝ)) * ((X.R.a : ℝ) * (l3g_GF X.k : ℝ)) * cs') : cs' = X.k := by
  unfold l3g_FC l3g_GF l3g_CG at h
  push_cast at h
  have hk := X.k_pos
  have he := X.e16_pos
  have hkr : (0 : ℝ) < X.k := by exact_mod_cast hk
  have her : (0 : ℝ) < 16 * (X.k : ℝ) ^ 4 - 4 * (X.k : ℝ) ^ 2 + 1 := by exact_mod_cast he
  have har : (0 : ℝ) < X.R.a := by exact_mod_cast X.R.pa
  have hpos : 0 < (X.R.a : ℝ) ^ 2 * (X.k : ℝ) * (16 * (X.k : ℝ) ^ 4 - 4 * (X.k : ℝ) ^ 2 + 1) ^ 2 := by positivity
  have key : ((X.R.a : ℝ) ^ 2 * (X.k : ℝ) * (16 * (X.k : ℝ) ^ 4 - 4 * (X.k : ℝ) ^ 2 + 1) ^ 2) * cs' =
      ((X.R.a : ℝ) ^ 2 * (X.k : ℝ) * (16 * (X.k : ℝ) ^ 4 - 4 * (X.k : ℝ) ^ 2 + 1) ^ 2) * X.k := by
    linear_combination h
  exact mul_left_cancel₀ hpos.ne' key

theorem T0_angle0 : cornerAngle (X.T0.pts 1) (X.T0.pts 0) (X.T0.pts 2) =
    cornerAngle (X.R.Δ.pts 1) (X.R.Δ.pts 0) (X.R.Δ.pts 2) := by
  have h1 : cornerAngle (X.R.Δ.pts 1) (X.R.Δ.pts 0) (X.R.Δ.pts 2) = vang X.R.Δ 0 := rfl
  rw [h1]
  show ∠ (X.T0.pts 1) (X.T0.pts 0) (X.T0.pts 2) = vang X.R.Δ 0
  apply LaczL35.angle_eq_of_cos (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)
    (by unfold vang; exact EuclideanGeometry.angle_nonneg _ _ _) (by unfold vang; exact EuclideanGeometry.angle_le_pi _ _ _)
  rw [X.cosA3]
  have law := law_cos (X.T0.pts 1) (X.T0.pts 0) (X.T0.pts 2)
  rw [T0_pts0, T0_pts1, T0_pts2] at law ⊢
  simp only [← sq] at law
  have hGF : dist (pt (sm X.ρ (F3g_F X.s X.c))) (pt (sm X.ρ (F3g_G X.s X.c))) = (X.R.a : ℝ) * (l3g_GF X.k : ℝ) := by rw [dist_comm]; exact X.dGF
  rw [X.dFC, hGF, X.dCG] at law
  exact X.keyk _ law

theorem T0_angle1 : cornerAngle (X.T0.pts 2) (X.T0.pts 1) (X.T0.pts 0) =
    cornerAngle (X.R.Δ.pts 1) (X.R.Δ.pts 0) (X.R.Δ.pts 2) := by
  have h1 : cornerAngle (X.R.Δ.pts 1) (X.R.Δ.pts 0) (X.R.Δ.pts 2) = vang X.R.Δ 0 := rfl
  rw [h1]
  show ∠ (X.T0.pts 2) (X.T0.pts 1) (X.T0.pts 0) = vang X.R.Δ 0
  apply LaczL35.angle_eq_of_cos (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)
    (by unfold vang; exact EuclideanGeometry.angle_nonneg _ _ _) (by unfold vang; exact EuclideanGeometry.angle_le_pi _ _ _)
  rw [X.cosA3]
  have law := law_cos (X.T0.pts 2) (X.T0.pts 1) (X.T0.pts 0)
  rw [T0_pts0, T0_pts1, T0_pts2] at law ⊢
  simp only [← sq] at law
  have hCF : dist (pt (sm X.ρ (F3g_C X.s X.c))) (pt (sm X.ρ (F3g_F X.s X.c))) = (X.R.a : ℝ) * (l3g_FC X.k : ℝ) := by rw [dist_comm]; exact X.dFC
  have hGF : dist (pt (sm X.ρ (F3g_G X.s X.c))) (pt (sm X.ρ (F3g_F X.s X.c))) = (X.R.a : ℝ) * (l3g_GF X.k : ℝ) := X.dGF
  rw [X.dCG, hCF, hGF] at law
  exact X.keyk2 _ law

end Ctx

end Erdos634.L95C.F3g
