import Erdos634.Draft.L95CFig4Br3
import Erdos634.Draft.LaczFormalTransportCor

/-!
# L95C Fig4Br4: assembly: the scaled Fig. 4 is a rational similar dissection of the isosceles target (Stage C2 bridge, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.4, Fig. 4), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
The scaled six pieces (`fig4_all_angles` for the cover and the interior-disjointness, `tiling_smul`/`carrier_tri_sm` for the scaling) are glued by `RatSimDiss.union`:
four tiles (`tile0`..`tile3`) and the trapezoid (`trap_ratsim`).  `fig4_bridge` has the conclusion of `LaczL24.thm24_first` (the printed Theorem 2.4, first triple), obtained from the picture.
-/

namespace Erdos634.L95C.F4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.L95C.Gen Erdos634.LaczL22 Erdos634.LaczL21 Erdos634.LaczL35 EuclideanGeometry

theorem hull_smul (ρ : ℝ) (S : Set Plane) :
    convexHull ℝ ((fun z : Plane => ρ • z) '' S) = (fun z : Plane => ρ • z) '' convexHull ℝ S := by
  set f : Plane →ᵃ[ℝ] Plane := (ρ • (LinearMap.id : Plane →ₗ[ℝ] Plane)).toAffineMap with hfdef
  have hf : ∀ z, f z = ρ • z := fun z => by simp [hfdef]
  have h := AffineMap.image_convexHull f S
  have e1 : (fun z : Plane => ρ • z) '' convexHull ℝ S = f '' convexHull ℝ S := by congr 1
  have e2 : (fun z : Plane => ρ • z) '' S = f '' S := by congr 1
  rw [e1, e2, h]

namespace Ctx

variable (X : Ctx)

/-- Scaled carrier of piece `i`. -/
noncomputable def cs (i : Fin 6) : Set Plane :=
  (fun z : Plane => X.ρ • z) '' (F4_tl X.s X.c X.s_pos X.s_lt X.c_pos i).carrier

theorem cs_cover_disj :
    (⋃ i, X.cs i) = (fun z : Plane => X.ρ • z) '' (F4_T X.s X.c X.s_pos X.s_lt X.c_pos).carrier ∧
    Pairwise fun i j => Disjoint (interior (X.cs i)) (interior (X.cs j)) := by
  obtain ⟨hc, hd⟩ := F4_tiling X.s X.c X.s_pos X.s_lt X.c_pos
  exact tiling_smul X.ρ_pos.ne' _ _ hc hd

theorem cs_closed (i : Fin 6) : IsClosed (X.cs i) := by
  unfold cs
  have : IsCompact ((fun z : Plane => X.ρ • z) '' (F4_tl X.s X.c X.s_pos X.s_lt X.c_pos i).carrier) :=
    (F4_tl X.s X.c X.s_pos X.s_lt X.c_pos i).isCompact.image (continuous_const_smul X.ρ)
  exact this.isClosed

theorem cs_tile0 : X.cs 0 = (tri (sm X.ρ (F4_A X.s X.c)) (sm X.ρ (F4_B X.s X.c)) (sm X.ρ (F4_C X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F4_pos X.s X.c X.s_pos X.s_lt X.c_pos 0))).carrier := by
  exact (carrier_tri_sm X.ρ_pos.ne' (F4_pos X.s X.c X.s_pos X.s_lt X.c_pos 0)).symm

theorem cs_tile1 : X.cs 1 = (tri (sm X.ρ (F4_A X.s X.c)) (sm X.ρ (F4_C X.s X.c)) (sm X.ρ (F4_D X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F4_pos X.s X.c X.s_pos X.s_lt X.c_pos 1))).carrier := by
  exact (carrier_tri_sm X.ρ_pos.ne' (F4_pos X.s X.c X.s_pos X.s_lt X.c_pos 1)).symm

theorem cs_tile2 : X.cs 2 = (tri (sm X.ρ (F4_A X.s X.c)) (sm X.ρ (F4_D X.s X.c)) (sm X.ρ (F4_E X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F4_pos X.s X.c X.s_pos X.s_lt X.c_pos 2))).carrier := by
  exact (carrier_tri_sm X.ρ_pos.ne' (F4_pos X.s X.c X.s_pos X.s_lt X.c_pos 2)).symm

theorem cs_tile3 : X.cs 3 = (tri (sm X.ρ (F4_C X.s X.c)) (sm X.ρ (F4_F X.s X.c)) (sm X.ρ (F4_D X.s X.c))
    (tri_sm_pos X.ρ_pos.ne' (F4_pos X.s X.c X.s_pos X.s_lt X.c_pos 3))).carrier := by
  exact (carrier_tri_sm X.ρ_pos.ne' (F4_pos X.s X.c X.s_pos X.s_lt X.c_pos 3)).symm

/-- The trapezoid hull is the union of the two scaled half-pieces. -/
theorem cs_trap : X.cs 4 ∪ X.cs 5 = convexHull ℝ {pt (sm X.ρ (F4_G X.s X.c)), pt (sm X.ρ (F4_B X.s X.c)),
    pt (sm X.ρ (F4_C X.s X.c)), pt (sm X.ρ (F4_F X.s X.c))} := by
  have hq := hull_quad_eq (F4_pos X.s X.c X.s_pos X.s_lt X.c_pos 4) (F4_pos X.s X.c X.s_pos X.s_lt X.c_pos 5)
    (F4_hB X.s X.c X.s_pos X.s_lt X.c_pos) (F4_hC X.s X.c X.s_pos X.s_lt X.c_pos)
  have e : ({pt (sm X.ρ (F4_G X.s X.c)), pt (sm X.ρ (F4_B X.s X.c)), pt (sm X.ρ (F4_C X.s X.c)), pt (sm X.ρ (F4_F X.s X.c))} : Set Plane)
      = (fun z : Plane => X.ρ • z) '' ({pt (F4_G X.s X.c), pt (F4_B X.s X.c), pt (F4_C X.s X.c), pt (F4_F X.s X.c)} : Set Plane) := by
    simp only [Set.image_insert_eq, Set.image_singleton, pt_sm]
  have e2 : ({pt (F4_G X.s X.c), pt (F4_B X.s X.c), pt (F4_C X.s X.c), pt (F4_F X.s X.c)} : Set Plane) =
      {pt (F4_G X.s X.c), pt (F4_F X.s X.c), pt (F4_C X.s X.c), pt (F4_B X.s X.c)} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] <;> tauto
  have hq2 : convexHull ℝ ({pt (F4_G X.s X.c), pt (F4_F X.s X.c), pt (F4_C X.s X.c), pt (F4_B X.s X.c)} : Set Plane) =
      (F4_tl X.s X.c X.s_pos X.s_lt X.c_pos 4).carrier ∪ (F4_tl X.s X.c X.s_pos X.s_lt X.c_pos 5).carrier := hq
  rw [e, hull_smul, e2, hq2, Set.image_union]
  rfl


theorem ratSimDiss_single {Δ : Tri} (T : Tri) (h : RatSimTile Δ T) : RatSimDiss Δ T.carrier :=
  ⟨Unit, inferInstance, fun _ => T, Set.iUnion_const _, fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => h⟩

theorem dj (i j : Fin 6) (h : i ≠ j) : Disjoint (interior (X.cs i)) (interior (X.cs j)) := X.cs_cover_disj.2 h

theorem dU2 (i j k : Fin 6) (hi : i ≠ k) (hj : j ≠ k) : Disjoint (interior (X.cs i ∪ X.cs j)) (interior (X.cs k)) :=
  disjoint_interior_union' (X.cs_closed i) (X.dj i k hi) (X.dj j k hj)

theorem dU3 (i j l k : Fin 6) (hi : i ≠ k) (hj : j ≠ k) (hl : l ≠ k) :
    Disjoint (interior ((X.cs i ∪ X.cs j) ∪ X.cs l)) (interior (X.cs k)) :=
  disjoint_interior_union' ((X.cs_closed i).union (X.cs_closed j)) (X.dU2 i j k hi hj) (X.dj l k hl)

theorem dU4 (i j l m k : Fin 6) (hi : i ≠ k) (hj : j ≠ k) (hl : l ≠ k) (hm : m ≠ k) :
    Disjoint (interior (((X.cs i ∪ X.cs j) ∪ X.cs l) ∪ X.cs m)) (interior (X.cs k)) :=
  disjoint_interior_union' (((X.cs_closed i).union (X.cs_closed j)).union (X.cs_closed l)) (X.dU3 i j l k hi hj hl) (X.dj m k hm)

theorem ratsim_all : RatSimDiss X.R.Δ ((((((X.cs 4 ∪ X.cs 5) ∪ X.cs 0) ∪ X.cs 1) ∪ X.cs 2) ∪ X.cs 3)) := by
  have H : RatSimDiss X.R.Δ (X.cs 4 ∪ X.cs 5) := by rw [X.cs_trap]; exact X.trap_ratsim
  have t0 : RatSimDiss X.R.Δ (X.cs 0) := by rw [X.cs_tile0]; exact ratSimDiss_single _ X.tile0
  have t1 : RatSimDiss X.R.Δ (X.cs 1) := by rw [X.cs_tile1]; exact ratSimDiss_single _ X.tile1
  have t2 : RatSimDiss X.R.Δ (X.cs 2) := by rw [X.cs_tile2]; exact ratSimDiss_single _ X.tile2
  have t3 : RatSimDiss X.R.Δ (X.cs 3) := by rw [X.cs_tile3]; exact ratSimDiss_single _ X.tile3
  have s1 := RatSimDiss.union H t0 (X.dU2 4 5 0 (by decide) (by decide))
  have s2 := RatSimDiss.union s1 t1 (X.dU3 4 5 0 1 (by decide) (by decide) (by decide))
  have s3 := RatSimDiss.union s2 t2 (X.dU4 4 5 0 1 2 (by decide) (by decide) (by decide) (by decide))
  refine RatSimDiss.union s3 t3 ?_
  exact disjoint_interior_union' ((((X.cs_closed 4).union (X.cs_closed 5)).union (X.cs_closed 0)).union (X.cs_closed 1))
    (X.dU4 4 5 0 1 3 (by decide) (by decide) (by decide) (by decide)) (X.dj 2 3 (by decide))

end Ctx

end Erdos634.L95C.F4
