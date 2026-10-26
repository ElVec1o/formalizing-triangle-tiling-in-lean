import Erdos634.Draft.L95CFig3Gen
import Erdos634.Draft.L95CFig3Gt
import Erdos634.Draft.L95CFig3Eq

/-!
# L95C Fig3All: Fig. 3 (Laczkovich Thm 2.3) tiles the isosceles triangle for EVERY alpha in (0, pi/3) (Stage C6, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.3, Fig. 3), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
The three regimes `alpha < pi/4` (`L95CFig3Gen.fig3_all_angles`), `alpha = pi/4` (`L95CFig3Eq.fig3e_pi_over_4`), `pi/4 < alpha < pi/3` (`L95CFig3Gt.fig3g_all_angles`) differ only in the
orientation of some pieces (and in the tile-shape / incidence facts, which are in the regime theorems).  Here (restated 2026-10-26 after audit G1/F8: the earlier conclusion `exists S T, union S = T and disjoint` was satisfied by the empty family): for every alpha in (0, pi/3) there are seven points `A..G` such that the six hulls
`ABC, BDC, BED, DEF, GEB, GBA` cover the target hull `G F C`, are pairwise interior-disjoint, FOUR of them (`ABC, CBD, DEB, FDE`) are copies of the tile `(sin a, sin 2a, sin(pi-3a))` (`SimTo`) and `G F C` has the shape `(sin a, sin a, sin(pi-2a))`; the other two are the triangles of the trapezoid `G E B A`.  (old text:) six pieces cover a target and are
pairwise interior-disjoint, the target being a triangle `G F C`.
-/

open Real

open Erdos634.Geometry

namespace Erdos634.L95C


open Real Erdos634.CertCoord Erdos634.L95C.Gen

/-- The six pieces of Fig. 3 as hulls. -/
noncomputable def f3piece (A B C D E F G : P2) : Fin 6 → Set Plane
  | 0 => convexHull ℝ {pt A, pt B, pt C}
  | 1 => convexHull ℝ {pt B, pt D, pt C}
  | 2 => convexHull ℝ {pt B, pt E, pt D}
  | 3 => convexHull ℝ {pt D, pt E, pt F}
  | 4 => convexHull ℝ {pt G, pt E, pt B}
  | 5 => convexHull ℝ {pt G, pt B, pt A}

theorem fig3_all_alpha_tiling (α : ℝ) (h0 : 0 < α) (h1 : α < π / 3) :
    ∃ A B C D E F G : P2,
      ((⋃ i, f3piece A B C D E F G i) = convexHull ℝ {pt G, pt F, pt C} ∧
        Pairwise fun i j => Disjoint (interior (f3piece A B C D E F G i)) (interior (f3piece A B C D E F G j))) ∧
      SimTo (sin α ^ 2) (sin (2 * α) ^ 2) (sin (π - 3 * α) ^ 2) A B C ∧
      SimTo (sin α ^ 2) (sin (2 * α) ^ 2) (sin (π - 3 * α) ^ 2) C B D ∧
      SimTo (sin α ^ 2) (sin (2 * α) ^ 2) (sin (π - 3 * α) ^ 2) D E B ∧
      SimTo (sin α ^ 2) (sin (2 * α) ^ 2) (sin (π - 3 * α) ^ 2) F D E ∧
      SimTo (sin α ^ 2) (sin α ^ 2) (sin (π - 2 * α) ^ 2) G F C := by
  rcases lt_trichotomy α (π / 4) with h | h | h
  · obtain ⟨hs, hs2, hc, hN, ⟨hcov, hd⟩, s1, s2, s3, s4, s5, -⟩ := F3.fig3_all_angles α (sin (α / 2)) (cos (α / 2)) h0 h rfl rfl
    refine ⟨_, _, _, _, _, _, _, ⟨?_, ?_⟩, s1, s2, s3, s4, s5⟩
    · have hp : ∀ i, f3piece (F3.F3_A (sin (α / 2)) (cos (α / 2))) (F3.F3_B (sin (α / 2)) (cos (α / 2))) (F3.F3_C (sin (α / 2)) (cos (α / 2))) (F3.F3_D (sin (α / 2)) (cos (α / 2))) (F3.F3_E (sin (α / 2)) (cos (α / 2))) (F3.F3_F (sin (α / 2)) (cos (α / 2))) (F3.F3_G (sin (α / 2)) (cos (α / 2))) i = (F3.F3_tl _ _ hs hs2 hc hN i).carrier := by
        intro i; fin_cases i <;> exact (carrier_tri _ _ _ _).symm
      simp only [hp]; rw [hcov]; exact carrier_tri _ _ _ _
    · intro i j hij
      have hp : ∀ i, f3piece (F3.F3_A (sin (α / 2)) (cos (α / 2))) (F3.F3_B (sin (α / 2)) (cos (α / 2))) (F3.F3_C (sin (α / 2)) (cos (α / 2))) (F3.F3_D (sin (α / 2)) (cos (α / 2))) (F3.F3_E (sin (α / 2)) (cos (α / 2))) (F3.F3_F (sin (α / 2)) (cos (α / 2))) (F3.F3_G (sin (α / 2)) (cos (α / 2))) i = (F3.F3_tl _ _ hs hs2 hc hN i).carrier := by
        intro i; fin_cases i <;> exact (carrier_tri _ _ _ _).symm
      rw [hp, hp]; exact hd hij
  · obtain ⟨hs, hs2, hc, hN, ⟨hcov, hd⟩, s1, s2, s3, s4, s5, -⟩ := F3.fig3e_pi_over_4 α (sin (α / 2)) (cos (α / 2)) h h1 rfl rfl
    refine ⟨_, _, _, _, _, _, _, ⟨?_, ?_⟩, s1, s2, s3, s4, s5⟩
    · have hp : ∀ i, f3piece (F3.F3e_A (sin (α / 2)) (cos (α / 2))) (F3.F3e_B (sin (α / 2)) (cos (α / 2))) (F3.F3e_C (sin (α / 2)) (cos (α / 2))) (F3.F3e_D (sin (α / 2)) (cos (α / 2))) (F3.F3e_E (sin (α / 2)) (cos (α / 2))) (F3.F3e_F (sin (α / 2)) (cos (α / 2))) (F3.F3e_G (sin (α / 2)) (cos (α / 2))) i = (F3.F3e_tl _ _ hs hs2 hc hN i).carrier := by
        intro i; fin_cases i <;> exact (carrier_tri _ _ _ _).symm
      simp only [hp]; rw [hcov]; exact carrier_tri _ _ _ _
    · intro i j hij
      have hp : ∀ i, f3piece (F3.F3e_A (sin (α / 2)) (cos (α / 2))) (F3.F3e_B (sin (α / 2)) (cos (α / 2))) (F3.F3e_C (sin (α / 2)) (cos (α / 2))) (F3.F3e_D (sin (α / 2)) (cos (α / 2))) (F3.F3e_E (sin (α / 2)) (cos (α / 2))) (F3.F3e_F (sin (α / 2)) (cos (α / 2))) (F3.F3e_G (sin (α / 2)) (cos (α / 2))) i = (F3.F3e_tl _ _ hs hs2 hc hN i).carrier := by
        intro i; fin_cases i <;> exact (carrier_tri _ _ _ _).symm
      rw [hp, hp]; exact hd hij
  · obtain ⟨hs, hs2, hc, hN, ⟨hcov, hd⟩, s1, s2, s3, s4, s5, -⟩ := F3.fig3g_all_angles α (sin (α / 2)) (cos (α / 2)) h h1 rfl rfl
    refine ⟨_, _, _, _, _, _, _, ⟨?_, ?_⟩, s1, s2, s3, s4, s5⟩
    · have hp : ∀ i, f3piece (F3.F3g_A (sin (α / 2)) (cos (α / 2))) (F3.F3g_B (sin (α / 2)) (cos (α / 2))) (F3.F3g_C (sin (α / 2)) (cos (α / 2))) (F3.F3g_D (sin (α / 2)) (cos (α / 2))) (F3.F3g_E (sin (α / 2)) (cos (α / 2))) (F3.F3g_F (sin (α / 2)) (cos (α / 2))) (F3.F3g_G (sin (α / 2)) (cos (α / 2))) i = (F3.F3g_tl _ _ hs hs2 hc hN i).carrier := by
        intro i; fin_cases i <;> exact (carrier_tri _ _ _ _).symm
      simp only [hp]; rw [hcov]; exact carrier_tri _ _ _ _
    · intro i j hij
      have hp : ∀ i, f3piece (F3.F3g_A (sin (α / 2)) (cos (α / 2))) (F3.F3g_B (sin (α / 2)) (cos (α / 2))) (F3.F3g_C (sin (α / 2)) (cos (α / 2))) (F3.F3g_D (sin (α / 2)) (cos (α / 2))) (F3.F3g_E (sin (α / 2)) (cos (α / 2))) (F3.F3g_F (sin (α / 2)) (cos (α / 2))) (F3.F3g_G (sin (α / 2)) (cos (α / 2))) i = (F3.F3g_tl _ _ hs hs2 hc hN i).carrier := by
        intro i; fin_cases i <;> exact (carrier_tri _ _ _ _).symm
      rw [hp, hp]; exact hd hij

end Erdos634.L95C
#print axioms Erdos634.L95C.fig3_all_alpha_tiling
