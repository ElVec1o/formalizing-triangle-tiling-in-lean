import Erdos634.Draft.L95CFig6Br2
import Erdos634.PlacementCompletenessR

/-!
# L95C Fig6Br3: assembly and `fig6_bridge`, the printed Theorem 2.5 (first triple) from the picture (Stage C3 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.5, Fig. 6), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
`fig6_bridge` has EXACTLY the statement and hypothesis of `LaczL25.thm25_first` (rational tile `R` with `a^2 + ab + b^2 = c^2`): the explicit triangle `T`
(angle `alpha` at `T.pts 0 = D`, `pi/3` at `T.pts 1 = E`) is a region dissection into congruent tiles similar to `R.Δ`.  `T` is the scaled target `E D B` of the picture
(`fig6_all_angles`: cover and interior-disjointness; tile `A B C`; trapezoids by the rational Lemma 2.2 in vertex form).
-/

namespace Erdos634.L95C.F6

open Erdos634.Geometry Erdos634.CertCoord Erdos634.L95C.Gen Erdos634.LaczL22 Erdos634.LaczL21 Erdos634.LaczL35 Erdos634.LaczL25 EuclideanGeometry

theorem ratSimDiss_single6 {Δ : Tri} (T : Tri) (h : RatSimTile Δ T) : RatSimDiss Δ T.carrier :=
  ⟨Unit, inferInstance, fun _ => T, Set.iUnion_const _, fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => h⟩

namespace Ctx

variable (X : Ctx)

noncomputable def cs (i : Fin 5) : Set Plane :=
  (fun z : Plane => X.ρ • z) '' (F6_tl X.P i).carrier

theorem cs_cover_disj :
    (⋃ i, X.cs i) = (fun z : Plane => X.ρ • z) '' (F6_T X.P).carrier ∧
    Pairwise fun i j => Disjoint (interior (X.cs i)) (interior (X.cs j)) := by
  obtain ⟨hc, hd⟩ := F6_tiling X.P
  exact tiling_smul X.ρ_pos.ne' _ _ hc hd

theorem cs_closed (i : Fin 5) : IsClosed (X.cs i) := by
  unfold cs
  have : IsCompact ((fun z : Plane => X.ρ • z) '' (F6_tl X.P i).carrier) :=
    (F6_tl X.P i).isCompact.image (continuous_const_smul X.ρ)
  exact this.isClosed

theorem cs_tile0 : X.cs 0 = (tri (sm X.ρ (F6_A X.P)) (sm X.ρ (F6_B X.P)) (sm X.ρ (F6_C X.P))
    (tri_sm_pos X.ρ_pos.ne' (F6_pos X.P 0))).carrier :=
  (carrier_tri_sm X.ρ_pos.ne' (F6_pos X.P 0)).symm

theorem cs_trapB : X.cs 1 ∪ X.cs 2 = convexHull ℝ {pt (sm X.ρ (F6_F X.P)), pt (sm X.ρ (F6_C X.P)),
    pt (sm X.ρ (F6_B X.P)), pt (sm X.ρ (F6_E X.P))} := by
  have hq := hull_quad_eq (F6_pos X.P 1) (F6_pos X.P 2) (F6_hB1 X.P) (F6_hC1 X.P)
  have e : ({pt (sm X.ρ (F6_F X.P)), pt (sm X.ρ (F6_C X.P)), pt (sm X.ρ (F6_B X.P)), pt (sm X.ρ (F6_E X.P))} : Set Plane)
      = (fun z : Plane => X.ρ • z) '' ({pt (F6_F X.P), pt (F6_C X.P), pt (F6_B X.P), pt (F6_E X.P)} : Set Plane) := by
    simp only [Set.image_insert_eq, Set.image_singleton, pt_sm]
  have e2 : ({pt (F6_F X.P), pt (F6_C X.P), pt (F6_B X.P), pt (F6_E X.P)} : Set Plane) =
      {pt (F6_B X.P), pt (F6_E X.P), pt (F6_F X.P), pt (F6_C X.P)} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto
  have hq2 : convexHull ℝ ({pt (F6_B X.P), pt (F6_E X.P), pt (F6_F X.P), pt (F6_C X.P)} : Set Plane) =
      (F6_tl X.P 1).carrier ∪ (F6_tl X.P 2).carrier := hq
  rw [e, Erdos634.L95C.F4.hull_smul, e2, hq2, Set.image_union]
  rfl

theorem cs_trapD : X.cs 3 ∪ X.cs 4 = convexHull ℝ {pt (sm X.ρ (F6_D X.P)), pt (sm X.ρ (F6_F X.P)),
    pt (sm X.ρ (F6_C X.P)), pt (sm X.ρ (F6_A X.P))} := by
  have hq := hull_quad_eq (F6_pos X.P 3) (F6_pos X.P 4) (F6_hB2 X.P) (F6_hC2 X.P)
  have e : ({pt (sm X.ρ (F6_D X.P)), pt (sm X.ρ (F6_F X.P)), pt (sm X.ρ (F6_C X.P)), pt (sm X.ρ (F6_A X.P))} : Set Plane)
      = (fun z : Plane => X.ρ • z) '' ({pt (F6_D X.P), pt (F6_F X.P), pt (F6_C X.P), pt (F6_A X.P)} : Set Plane) := by
    simp only [Set.image_insert_eq, Set.image_singleton, pt_sm]
  have e2 : ({pt (F6_D X.P), pt (F6_F X.P), pt (F6_C X.P), pt (F6_A X.P)} : Set Plane) =
      {pt (F6_F X.P), pt (F6_D X.P), pt (F6_A X.P), pt (F6_C X.P)} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto
  have hq2 : convexHull ℝ ({pt (F6_F X.P), pt (F6_D X.P), pt (F6_A X.P), pt (F6_C X.P)} : Set Plane) =
      (F6_tl X.P 3).carrier ∪ (F6_tl X.P 4).carrier := hq
  rw [e, Erdos634.L95C.F4.hull_smul, e2, hq2, Set.image_union]
  rfl

theorem dj (i j : Fin 5) (h : i ≠ j) : Disjoint (interior (X.cs i)) (interior (X.cs j)) := X.cs_cover_disj.2 h

theorem dU2 (i j k : Fin 5) (hi : i ≠ k) (hj : j ≠ k) : Disjoint (interior (X.cs i ∪ X.cs j)) (interior (X.cs k)) :=
  disjoint_interior_union' (X.cs_closed i) (X.dj i k hi) (X.dj j k hj)

theorem dU22 (i j k l : Fin 5) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Disjoint (interior (X.cs i ∪ X.cs j)) (interior (X.cs k ∪ X.cs l)) :=
  disjoint_interior_union' (X.cs_closed i) (X.dU2 k l i hik.symm hil.symm).symm (X.dU2 k l j hjk.symm hjl.symm).symm

theorem ratsim_all : RatSimDiss X.R.Δ (((X.cs 1 ∪ X.cs 2) ∪ X.cs 0) ∪ (X.cs 3 ∪ X.cs 4)) := by
  have H1 : RatSimDiss X.R.Δ (X.cs 1 ∪ X.cs 2) := by rw [X.cs_trapB]; exact X.trapB
  have H2 : RatSimDiss X.R.Δ (X.cs 3 ∪ X.cs 4) := by rw [X.cs_trapD]; exact X.trapD
  have t0 : RatSimDiss X.R.Δ (X.cs 0) := by
    rw [X.cs_tile0]; exact ratSimDiss_single6 _ X.tile0
  have s1 := RatSimDiss.union H1 t0 (X.dU2 1 2 0 (by decide) (by decide))
  refine RatSimDiss.union s1 H2 ?_
  exact disjoint_interior_union' ((X.cs_closed 1).union (X.cs_closed 2))
    (X.dU22 1 2 3 4 (by decide) (by decide) (by decide) (by decide)) (X.dU2 3 4 0 (by decide) (by decide)).symm

/-- The target `E D B` of the picture, labelled as in `thm25_first`: `T.pts 0 = D` (angle `alpha`), `T.pts 1 = E` (angle `pi/3`), `T.pts 2 = B`. -/
noncomputable def T0 : Tri :=
  (tri (sm X.ρ (F6_E X.P)) (sm X.ρ (F6_D X.P)) (sm X.ρ (F6_B X.P))
    (tri_sm_pos X.ρ_pos.ne' (F6_posT X.P))).relabel (Equiv.swap 0 1)

theorem T0_carrier : X.T0.carrier = (fun z : Plane => X.ρ • z) '' (F6_T X.P).carrier := by
  unfold T0
  rw [Erdos634.PlacementCompletenessR.relabel_carrier]
  exact carrier_tri_sm X.ρ_pos.ne' (F6_posT X.P)

theorem T0_pts0 : X.T0.pts 0 = pt (sm X.ρ (F6_D X.P)) := rfl
theorem T0_pts1 : X.T0.pts 1 = pt (sm X.ρ (F6_E X.P)) := rfl
theorem T0_pts2 : X.T0.pts 2 = pt (sm X.ρ (F6_B X.P)) := rfl

theorem union_eq : (((X.cs 1 ∪ X.cs 2) ∪ X.cs 0) ∪ (X.cs 3 ∪ X.cs 4)) = X.T0.carrier := by
  rw [T0_carrier, ← X.cs_cover_disj.1]
  ext x
  simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
  try simp [Fin.exists_fin_succ]
  try tauto

theorem T0_ratsim : RatSimDiss X.R.Δ X.T0.carrier := by
  rw [← X.union_eq]; exact X.ratsim_all

theorem dED : dist (pt (sm X.ρ (F6_E X.P))) (pt (sm X.ρ (F6_D X.P))) = X.c * (2 * (X.u + X.v)) :=
  dist_of_dsq6 _ _ _ (by have := X.c_pos; have := X.u_pos; have := X.v_pos; positivity) X.dsq_ED
theorem dEB : dist (pt (sm X.ρ (F6_E X.P))) (pt (sm X.ρ (F6_B X.P))) = X.c * (2 * X.u) :=
  dist_of_dsq6 _ _ _ (by have := X.c_pos; have := X.u_pos; positivity) X.dsq_EB
theorem dDB : dist (pt (sm X.ρ (F6_D X.P))) (pt (sm X.ρ (F6_B X.P))) = X.c * 2 :=
  dist_of_dsq6 _ _ _ (by have := X.c_pos; positivity) X.dsq_DB

theorem T0_angleD : cornerAngle (X.T0.pts 1) (X.T0.pts 0) (X.T0.pts 2) =
    cornerAngle (X.R.Δ.pts 1) (X.R.Δ.pts 0) (X.R.Δ.pts 2) := by
  have h1 : cornerAngle (X.R.Δ.pts 1) (X.R.Δ.pts 0) (X.R.Δ.pts 2) = vang X.R.Δ 0 := rfl
  rw [h1]
  show ∠ (X.T0.pts 1) (X.T0.pts 0) (X.T0.pts 2) = vang X.R.Δ 0
  apply LaczL35.angle_eq_of_cos (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)
    (by unfold vang; exact EuclideanGeometry.angle_nonneg _ _ _) (by unfold vang; exact EuclideanGeometry.angle_le_pi _ _ _)
  rw [RTri.cos_vang0]
  have law := law_cos (X.T0.pts 1) (X.T0.pts 0) (X.T0.pts 2)
  rw [T0_pts0, T0_pts1, T0_pts2] at law ⊢
  have hBD : dist (pt (sm X.ρ (F6_B X.P))) (pt (sm X.ρ (F6_D X.P))) = X.c * 2 := by rw [dist_comm]; exact X.dDB
  rw [X.dED, X.dEB, hBD] at law
  set cs' := Real.cos (∠ (pt (sm X.ρ (F6_E X.P))) (pt (sm X.ρ (F6_D X.P))) (pt (sm X.ρ (F6_B X.P)))) with hcs'
  have hc := X.c_pos
  have hu := X.u_pos
  have hv := X.v_pos
  have hpos : 0 < X.c ^ 2 * (X.u + X.v) := by positivity
  have key : (X.c ^ 2 * (X.u + X.v)) * (2 * cs') = (X.c ^ 2 * (X.u + X.v)) * (X.u + 2 * X.v) := by
    linear_combination (1 / 4 : ℝ) * law - X.c ^ 2 * X.huv
  have h2 := mul_left_cancel₀ hpos.ne' key
  have e : cs' = (X.u + 2 * X.v) / 2 := by linarith
  rw [e]
  have hcc : ((X.R.c : ℚ) : ℝ) = X.c := rfl
  rw [X.ha, X.hb, hcc]
  have hh : X.c ^ 2 * (X.u ^ 2 + X.u * X.v + X.v ^ 2) = X.c ^ 2 := by rw [X.huv]; ring
  field_simp
  nlinarith [hh]

theorem T0_angleE : cornerAngle (X.T0.pts 2) (X.T0.pts 1) (X.T0.pts 0) = Real.pi / 3 := by
  show ∠ (X.T0.pts 2) (X.T0.pts 1) (X.T0.pts 0) = Real.pi / 3
  apply LaczL35.angle_eq_of_cos (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)
    (by positivity) (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_three]
  have law := law_cos (X.T0.pts 2) (X.T0.pts 1) (X.T0.pts 0)
  rw [T0_pts0, T0_pts1, T0_pts2] at law ⊢
  have hBE : dist (pt (sm X.ρ (F6_B X.P))) (pt (sm X.ρ (F6_E X.P))) = X.c * (2 * X.u) := by rw [dist_comm]; exact X.dEB
  have hDE : dist (pt (sm X.ρ (F6_D X.P))) (pt (sm X.ρ (F6_E X.P))) = X.c * (2 * (X.u + X.v)) := by rw [dist_comm]; exact X.dED
  have hBD' : dist (pt (sm X.ρ (F6_B X.P))) (pt (sm X.ρ (F6_D X.P))) = X.c * 2 := by rw [dist_comm]; exact X.dDB
  rw [hBD', hBE, hDE] at law
  set cs' := Real.cos (∠ (pt (sm X.ρ (F6_B X.P))) (pt (sm X.ρ (F6_E X.P))) (pt (sm X.ρ (F6_D X.P)))) with hcs'
  have hc := X.c_pos
  have hu := X.u_pos
  have hv := X.v_pos
  have hpos : 0 < X.c ^ 2 * (X.u * (X.u + X.v)) := by positivity
  have key : (X.c ^ 2 * (X.u * (X.u + X.v))) * (2 * cs') = (X.c ^ 2 * (X.u * (X.u + X.v))) * 1 := by
    linear_combination (1 / 4 : ℝ) * law + X.c ^ 2 * X.huv
  have h2 := mul_left_cancel₀ hpos.ne' key
  linarith

end Ctx

open Erdos634.Realizable in
/-- The conclusion of `LaczL25.thm25_first`, as a proposition. -/
def Thm25First (R : RTri) : Prop :=
  ∃ (T : Tri) (q : ℕ) (hq : 0 < q) (M : ℕ)
    (C : Erdos634.RegionDissection.CongruentRegionDissection M),
    C.region = T.carrier ∧
    C.model = scaleTri (1 / (q : ℝ)) (one_div_pos.mpr (Nat.cast_pos.mpr hq)).ne' R.Δ ∧
    cornerAngle (T.pts 1) (T.pts 0) (T.pts 2) = cornerAngle (R.Δ.pts 1) (R.Δ.pts 0) (R.Δ.pts 2) ∧
    cornerAngle (T.pts 2) (T.pts 1) (T.pts 0) = Real.pi / 3

/-- **Theorem 2.5 (first triple `(alpha, alpha + beta, alpha + 2 beta)`) from the picture of Fig. 6**: same statement and hypothesis as `LaczL25.thm25_first`. -/
theorem fig6_bridge (R : RTri) (hγ : R.a ^ 2 + R.a * R.b + R.b ^ 2 = R.c ^ 2) : Thm25First R := by
  let X : Ctx := ⟨R, hγ⟩
  obtain ⟨q, hq, M, C, hC1, hC2⟩ := RatSimDiss.toCongruent R.rational X.T0_ratsim
  exact ⟨X.T0, q, hq, M, C, hC1, hC2, X.T0_angleD, X.T0_angleE⟩

theorem fig6_agrees (R : RTri) (hγ : R.a ^ 2 + R.a * R.b + R.b ^ 2 = R.c ^ 2) : Thm25First R :=
  Erdos634.LaczL25.thm25_first R hγ

end Erdos634.L95C.F6
#print axioms Erdos634.L95C.F6.fig6_bridge
