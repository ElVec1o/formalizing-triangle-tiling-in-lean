import Erdos634.Draft.L95CFig4Br4
import Erdos634.PlacementCompletenessR

/-!
# L95C Fig4Br5: `fig4_bridge`, the printed Theorem 2.4 (first triple) from the picture (Stage C2 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.4, Fig. 4), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
`fig4_bridge` has EXACTLY the statement and hypotheses of `LaczL24.thm24_first` (rational tile `R` with `R.a = a0 R.c`, `R.b = (1-a0^2) R.c`, `0 < a0 < 1`, i.e. `sin(alpha/2) = a0/2` rational):
the explicit isosceles triangle `T` (apex `T.pts 1`, angle `alpha` at `T.pts 0`) is a region dissection into congruent tiles similar to `R.Δ`.  Here `T` is the scaled target `G B E` of the Fig. 4 picture,
the dissection is the scaled picture (cover and interior-disjointness: `fig4_all_angles`; tiles: `tile0..tile3`; trapezoid: rational Lemma 2.2(ii) in vertex form), and the isosceles / angle facts are computed from
the picture's coordinates.  `fig4_any` then transports to every triangle of the shape, as `thm24_first_any` does.
-/

namespace Erdos634.L95C.F4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.L95C.Gen Erdos634.LaczL22 Erdos634.LaczL21 Erdos634.LaczL35 EuclideanGeometry

namespace Ctx

variable (X : Ctx)

theorem dQ_BE : dist (pt (sm X.ρ (F4_B X.s X.c))) (pt (sm X.ρ (F4_E X.s X.c))) = X.R.c * (lBE X.a0 : ℝ) :=
  X.dist_Q _ _ _ (lpos_BE X) (dsqX_BE X)

theorem dQ_GE : dist (pt (sm X.ρ (F4_G X.s X.c))) (pt (sm X.ρ (F4_E X.s X.c))) = X.R.c * (lGE X.a0 : ℝ) :=
  X.dist_Q _ _ _ (lpos_GE X) (dsqX_GE X)

/-- The target of the picture, labelled as in `thm24_first`: `T.pts 0 = G` (angle `alpha`), `T.pts 1 = B` (apex), `T.pts 2 = E`. -/
noncomputable def T0 : Tri :=
  (tri (sm X.ρ (F4_G X.s X.c)) (sm X.ρ (F4_E X.s X.c)) (sm X.ρ (F4_B X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F4_posT X.s X.c X.s_pos X.s_lt X.c_pos))).relabel (Equiv.swap 1 2)

theorem T0_carrier : X.T0.carrier = (fun z : Plane => X.ρ • z) '' (F4_T X.s X.c X.s_pos X.s_lt X.c_pos).carrier := by
  unfold T0
  rw [Erdos634.PlacementCompletenessR.relabel_carrier]
  exact carrier_tri_sm X.ρ_pos.ne' (F4_posT X.s X.c X.s_pos X.s_lt X.c_pos)

theorem T0_pts0 : X.T0.pts 0 = pt (sm X.ρ (F4_G X.s X.c)) := rfl
theorem T0_pts1 : X.T0.pts 1 = pt (sm X.ρ (F4_B X.s X.c)) := rfl
theorem T0_pts2 : X.T0.pts 2 = pt (sm X.ρ (F4_E X.s X.c)) := rfl

theorem union_eq : ((((((X.cs 4 ∪ X.cs 5) ∪ X.cs 0) ∪ X.cs 1) ∪ X.cs 2) ∪ X.cs 3)) = X.T0.carrier := by
  rw [T0_carrier, ← X.cs_cover_disj.1]
  ext x
  simp only [Set.mem_iUnion, Set.mem_union, Fin.exists_fin_succ]
  try simp [Fin.exists_fin_succ]
  try tauto

theorem T0_ratsim : RatSimDiss X.R.Δ X.T0.carrier := by
  rw [← X.union_eq]; exact X.ratsim_all

theorem T0_iso : dist (X.T0.pts 1) (X.T0.pts 0) = dist (X.T0.pts 1) (X.T0.pts 2) := by
  rw [T0_pts0, T0_pts1, T0_pts2, X.dQ_GB, X.dQ_BE]
  unfold lGB lBE
  rfl

theorem T0_angle : cornerAngle (X.T0.pts 1) (X.T0.pts 0) (X.T0.pts 2) =
    cornerAngle (X.R.Δ.pts 1) (X.R.Δ.pts 0) (X.R.Δ.pts 2) := by
  have h1 : cornerAngle (X.R.Δ.pts 1) (X.R.Δ.pts 0) (X.R.Δ.pts 2) = vang X.R.Δ 0 := rfl
  rw [h1]
  show ∠ (X.T0.pts 1) (X.T0.pts 0) (X.T0.pts 2) = vang X.R.Δ 0
  apply LaczL35.angle_eq_of_cos (EuclideanGeometry.angle_nonneg _ _ _) (EuclideanGeometry.angle_le_pi _ _ _)
    (by unfold vang; exact EuclideanGeometry.angle_nonneg _ _ _) (by unfold vang; exact EuclideanGeometry.angle_le_pi _ _ _)
  rw [RTri.cos_vang0]
  have law := law_cos (X.T0.pts 1) (X.T0.pts 0) (X.T0.pts 2)
  rw [T0_pts0, T0_pts1, T0_pts2] at law ⊢
  have hBE : dist (pt (sm X.ρ (F4_B X.s X.c))) (pt (sm X.ρ (F4_E X.s X.c))) = X.R.c * (lBE X.a0 : ℝ) := X.dQ_BE
  have hBG : dist (pt (sm X.ρ (F4_B X.s X.c))) (pt (sm X.ρ (F4_G X.s X.c))) = X.R.c * (lGB X.a0 : ℝ) := X.dQ_GB
  have hEG : dist (pt (sm X.ρ (F4_E X.s X.c))) (pt (sm X.ρ (F4_G X.s X.c))) = X.R.c * (lGE X.a0 : ℝ) := by
    rw [dist_comm]; exact X.dQ_GE
  simp only [← sq] at law
  rw [hBE, hBG, hEG] at law
  have hRc : (0 : ℝ) < X.R.c := by exact_mod_cast X.R.pc
  have ha0 : (0 : ℝ) < X.a0 := by exact_mod_cast X.ha0q
  have ha1 : (X.a0 : ℝ) < 1 := by exact_mod_cast X.ha1q
  have hb0 : 0 < 1 - (X.a0 : ℝ) ^ 2 := by nlinarith
  have hA' : (X.R.a : ℝ) = X.a0 * X.R.c := by exact_mod_cast X.hA
  have hB' : (X.R.b : ℝ) = (1 - (X.a0 : ℝ) ^ 2) * X.R.c := by exact_mod_cast X.hB
  have hgb : (lGB X.a0 : ℝ) = ((X.a0 : ℝ) ^ 4 - (X.a0 : ℝ) ^ 2 + 1) / (X.a0 : ℝ) ^ 2 := by unfold lGB; push_cast; ring
  have hbe : (lBE X.a0 : ℝ) = ((X.a0 : ℝ) ^ 4 - (X.a0 : ℝ) ^ 2 + 1) / (X.a0 : ℝ) ^ 2 := by unfold lBE; push_cast; ring
  have hge : (lGE X.a0 : ℝ) = (-(X.a0 : ℝ) ^ 6 + 3 * (X.a0 : ℝ) ^ 4 - 3 * (X.a0 : ℝ) ^ 2 + 2) / (X.a0 : ℝ) ^ 2 := by
    unfold lGE; push_cast; ring
  have hM : (lGE X.a0 : ℝ) = (2 - (X.a0 : ℝ) ^ 2) * (lGB X.a0 : ℝ) := by
    rw [hge, hgb]; field_simp; ring
  have hEL : (lBE X.a0 : ℝ) = (lGB X.a0 : ℝ) := by rw [hgb, hbe]
  rw [hEL] at law
  have hLpos : 0 < (lGB X.a0 : ℝ) := by
    rw [hgb]; exact div_pos (by nlinarith [sq_nonneg ((X.a0 : ℝ) ^ 2 - 1 / 2)]) (by positivity)
  have hMpos : 0 < (lGE X.a0 : ℝ) := by
    rw [hM]; apply mul_pos _ hLpos; nlinarith
  set cs' := Real.cos (∠ (pt (sm X.ρ (F4_B X.s X.c))) (pt (sm X.ρ (F4_G X.s X.c))) (pt (sm X.ρ (F4_E X.s X.c)))) with hcs'
  have key : ((X.R.c : ℝ) * lGE X.a0) * ((X.R.c : ℝ) * lGE X.a0 - 2 * ((X.R.c : ℝ) * lGB X.a0) * cs') = 0 := by
    nlinarith [law]
  have hne : ((X.R.c : ℝ) * lGE X.a0) ≠ 0 := (mul_pos hRc hMpos).ne'
  have key2 : (X.R.c : ℝ) * lGE X.a0 - 2 * ((X.R.c : ℝ) * lGB X.a0) * cs' = 0 := by
    rcases mul_eq_zero.mp key with h | h
    · exact absurd h hne
    · exact h
  rw [hM] at key2
  have hu : 0 < (X.R.c : ℝ) * lGB X.a0 := mul_pos hRc hLpos
  have hcs2 : cs' = (2 - (X.a0 : ℝ) ^ 2) / 2 := by
    have : ((X.R.c : ℝ) * lGB X.a0) * (2 * cs') = ((X.R.c : ℝ) * lGB X.a0) * (2 - (X.a0 : ℝ) ^ 2) := by nlinarith [key2]
    have := mul_left_cancel₀ hu.ne' this
    linarith
  rw [hcs2, hA', hB']
  field_simp
  ring

end Ctx

end Erdos634.L95C.F4
