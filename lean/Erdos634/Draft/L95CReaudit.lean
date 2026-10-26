import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Erdos634.Draft.L95CFig3All
import Erdos634.Draft.L95CBoundSim2
import Erdos634.Draft.L95CFig5Cev
import Erdos634.Draft.L95CFig7Cev1
import Erdos634.Draft.L95CFig7Cev3
import Erdos634.Draft.L95CMirrorIso
import Erdos634.Draft.L95CWitAudit

/-!
# L95C Reaudit: residuals R1-R10 of the 2026-10-26 re-audit (new file, no old module edited)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
* R1: `par0_nonempty` (alpha = beta = pi/6, p = 3, q = 1), `b7par_nonempty` (a = 1, r = sqrt 3), `L22B_K_eq` (`L22B_K` is the quadrilateral of Lemma 2.2(ii) with `m = p sin alpha sin beta`).
* R8: `example`s instantiating `fig5_cevian_closing` (alpha = 2 arcsin(9/20)), `fig7p1_closing` (alpha = pi/4, l = 1), `fig7s_cevian_closing` (a = 2, b = 1), `lemma22ii_rat_iso` on the tile (2,3,4) with a genuine reflection.
* R10: `fig3_all_alpha_tiling_nd` = `fig3_all_alpha_tiling` + `0 < D3 G E B`, `0 < D3 G B A` (non-degeneracy of the two trapezoid triangles).
* R4 (naming; applies to the docstrings of `L95CFig7Cev3`, NOTE_FOR_BEESON and PAPER_MAP): in the printed layout of Fig. 7 the middle-LEFT picture, target `(alpha, 2 beta, 2 alpha + beta)`, is the THIRD picture and the middle-RIGHT picture,
  target `(alpha, 2 alpha, pi - 3 alpha)`, is the FOURTH.  In `L95CFig7Cev3` the docstring says "third picture, target `(alpha, 2 alpha, pi - 3 alpha)`" and "fourth picture, target `(alpha, 2 beta, 2 alpha + beta)`": READ THEM SWAPPED
  (`S7c_Q3`, `g3`, `t3` is the printed FOURTH; `S7c_Q4`, `g4`, `t4` is the printed THIRD).  The statements themselves are unaffected.
* R7: `L95CFig5Cev`, `L95CFig7Cev1`, `L95CFig7Cev3` (and `L95CCevian`, `L95CCevian2`) are REAL-ANGLE geometry only: cover, interior-disjointness and SimTo shapes.  They are not bridged to `RatSimDiss`; for rational tiles the
  rational conclusions are `thm24_printed` / `thm25_printed` (and `fig5_bridge`, `fig7_t5_any` ...).
* R9: `fig5_negative_witness` and `fig5_boundary_witness` (`L95CWitAudit`) use `c = 1`, which is an AFFINE image of the Euclidean picture (`c^2 + s^2 = 1` is not imposed there); the `iff` of `L95CFig5Iff` holds for all `c > 0`, so the witnesses are valid, but they are not the Euclidean picture at that `s`.
* R6: `L95CFig3Gen` header: see `L95CFig3Eq`, `L95CFig3Gt`, `L95CFig3All` for `alpha >= pi/4`; `L95CFig7SGen` lines 1136-1140: the pasted text belongs to the first picture, the second-picture text is in `L95CFig7SGen`'s module header and `fig7s_closing_shape`; `L95CMirror`: topological only, see `L95CMirrorIso`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom Erdos634.AreaDet Erdos634.L95C.Gen Real

namespace Erdos634.L95C

theorem par0_nonempty : Nonempty L22B.Par0 := by
  have h : sin (π / 6 + 2 * (π / 6)) = 1 := by
    rw [show π / 6 + 2 * (π / 6) = π / 2 by ring, sin_pi_div_two]
  obtain ⟨P, -⟩ := L22B.par0_of_angles (π / 6) (π / 6) 3 1 (by linarith [pi_pos]) (by linarith [pi_pos])
    (by linarith [pi_pos]) (by norm_num) (by norm_num)
    (by rw [h, sin_pi_div_six]; norm_num)
  exact ⟨P⟩

theorem b7par_nonempty : Nonempty B7.Par :=
  ⟨⟨1, Real.sqrt 3, one_pos, Real.sqrt_pos.mpr (by norm_num), by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩⟩

theorem L22B_K_eq (α β p q : ℝ) (P : L22B.Par0) (h1 : P.sa = sin α) (h2 : P.ca = cos α) (h3 : P.sb = sin β)
    (h4 : P.cb = cos β) (h5 : P.q = q) (h6 : P.m = p * sin α * sin β) :
    L22B.L22B_K P = QuadSet (0, 0) (p * sin α * sin β, 0)
      (p * sin α * sin β - q * (sin α * sin β * cos (α + β)), q * (sin α * sin β * sin (α + β)))
      (sin α * q * sin (α + β) * cos β, q * (sin α * sin β * sin (α + β))) := by
  have hC : L22B.L22B_C P = (p * sin α * sin β - q * (sin α * sin β * cos (α + β)), q * (sin α * sin β * sin (α + β))) := by
    simp only [L22B.L22B_C, h1, h2, h3, h4, h5, h6, sin_add, cos_add]
    ext <;> simp <;> ring
  have hD : L22B.L22B_D P = (sin α * q * sin (α + β) * cos β, q * (sin α * sin β * sin (α + β))) := by
    simp only [L22B.L22B_D, h1, h2, h3, h4, h5, sin_add]
    ext <;> simp <;> ring
  have hB : L22B.L22B_B P = (p * sin α * sin β, 0) := by simp only [L22B.L22B_B, h6]
  have hA : L22B.L22B_A P = (0, 0) := rfl
  show QuadSet (L22B.L22B_A P) (L22B.L22B_B P) (L22B.L22B_C P) (L22B.L22B_D P) = _
  rw [hA, hB, hC, hD]

/-! R8: instances of the new headline statements. -/

example : ∃ w : ℝ, 0 < w := by
  have hsv : sin (2 * arcsin (9 / 20) / 2) = 9 / 20 := by
    rw [show 2 * arcsin (9 / 20) / 2 = arcsin (9 / 20) by ring, sin_arcsin (by norm_num) (by norm_num)]
  have h0 : 0 < 2 * arcsin (9 / 20) := by
    have := arcsin_pos.mpr (show (0 : ℝ) < 9 / 20 by norm_num); linarith
  have h1 : 2 * arcsin (9 / 20) < π / 3 := by
    by_contra hc
    push Not at hc
    have h6 : π / 6 ≤ arcsin (9 / 20) := by linarith
    have := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (arcsin_le_pi_div_two _) h6
    rw [sin_pi_div_six, sin_arcsin (by norm_num) (by norm_num)] at this
    norm_num at this
  obtain ⟨-, -, -, -, w, hw, -⟩ := F5.fig5_cevian_closing (2 * arcsin (9 / 20)) (sin (2 * arcsin (9 / 20) / 2))
    (cos (2 * arcsin (9 / 20) / 2)) h0 h1 rfl rfl (by rw [hsv]; norm_num)
  exact ⟨w, hw⟩

example : ∃ w : ℝ, 0 < w := by
  obtain ⟨-, w, -, -, -, -, hw, -⟩ := F6.fig7p1_closing (π / 4) 1 (by linarith [pi_pos]) (by linarith [pi_pos]) one_pos
  exact ⟨w, hw⟩

example : ∃ w : ℝ, 0 < w := by
  obtain ⟨-, w, -, -, -, hw, -⟩ := S7.fig7s_cevian_closing 2 1 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨w, hw⟩

example : ∃ φ : Plane ≃ᵢ Plane, (∃ x : Plane, φ x ≠ x) ∧
    ∃ S : Set Plane, Erdos634.LaczL22.RatSimDiss Erdos634.LaczL24.R234.Δ S := by
  refine ⟨(Submodule.reflection (ℝ ∙ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))ᗮ).toIsometryEquiv, ?_, ?_⟩
  · refine ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), ?_⟩
    show Submodule.reflection (ℝ ∙ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))ᗮ _ ≠ _
    rw [Submodule.reflection_orthogonalComplement_singleton_eq_neg]
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    simp at this
    linarith
  · refine ⟨_, Strips.lemma22ii_rat_iso Erdos634.LaczL24.R234 100 1 (by norm_num) (by norm_num) ?_
      (Submodule.reflection (ℝ ∙ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))ᗮ).toIsometryEquiv⟩
    have h1 := Real.sin_le_one (Erdos634.LaczL35.vang Erdos634.LaczL24.R234.Δ 0 + 2 * Erdos634.LaczL35.vang Erdos634.LaczL24.R234.Δ 1)
    have h2 := Strips.wit_sinB
    push_cast
    nlinarith

end Erdos634.L95C

namespace Erdos634.L95C

open Erdos634.L95C

theorem fig3_all_alpha_tiling_nd (α : ℝ) (h0 : 0 < α) (h1 : α < π / 3) :
    ∃ A B C D E F G : P2,
      ((⋃ i, f3piece A B C D E F G i) = convexHull ℝ {pt G, pt F, pt C} ∧
        Pairwise fun i j => Disjoint (interior (f3piece A B C D E F G i)) (interior (f3piece A B C D E F G j))) ∧
      SimTo (sin α ^ 2) (sin (2 * α) ^ 2) (sin (π - 3 * α) ^ 2) A B C ∧
      SimTo (sin α ^ 2) (sin (2 * α) ^ 2) (sin (π - 3 * α) ^ 2) C B D ∧
      SimTo (sin α ^ 2) (sin (2 * α) ^ 2) (sin (π - 3 * α) ^ 2) D E B ∧
      SimTo (sin α ^ 2) (sin (2 * α) ^ 2) (sin (π - 3 * α) ^ 2) F D E ∧
      SimTo (sin α ^ 2) (sin α ^ 2) (sin (π - 2 * α) ^ 2) G F C ∧
      0 < D3 G E B ∧ 0 < D3 G B A := by
  rcases lt_trichotomy α (π / 4) with h | h | h
  · obtain ⟨hs, hs2, hc, hN, ⟨hcov, hd⟩, s1, s2, s3, s4, s5, -⟩ := F3.fig3_all_angles α (sin (α / 2)) (cos (α / 2)) h0 h rfl rfl
    refine ⟨_, _, _, _, _, _, _, ⟨?_, ?_⟩, s1, s2, s3, s4, s5, F3.F3_pos _ _ hs hs2 hc hN 4, F3.F3_pos _ _ hs hs2 hc hN 5⟩
    · have hp : ∀ i, f3piece (F3.F3_A (sin (α / 2)) (cos (α / 2))) (F3.F3_B (sin (α / 2)) (cos (α / 2))) (F3.F3_C (sin (α / 2)) (cos (α / 2))) (F3.F3_D (sin (α / 2)) (cos (α / 2))) (F3.F3_E (sin (α / 2)) (cos (α / 2))) (F3.F3_F (sin (α / 2)) (cos (α / 2))) (F3.F3_G (sin (α / 2)) (cos (α / 2))) i = (F3.F3_tl _ _ hs hs2 hc hN i).carrier := by
        intro i; fin_cases i <;> exact (carrier_tri _ _ _ _).symm
      simp only [hp]; rw [hcov]; exact carrier_tri _ _ _ _
    · intro i j hij
      have hp : ∀ i, f3piece (F3.F3_A (sin (α / 2)) (cos (α / 2))) (F3.F3_B (sin (α / 2)) (cos (α / 2))) (F3.F3_C (sin (α / 2)) (cos (α / 2))) (F3.F3_D (sin (α / 2)) (cos (α / 2))) (F3.F3_E (sin (α / 2)) (cos (α / 2))) (F3.F3_F (sin (α / 2)) (cos (α / 2))) (F3.F3_G (sin (α / 2)) (cos (α / 2))) i = (F3.F3_tl _ _ hs hs2 hc hN i).carrier := by
        intro i; fin_cases i <;> exact (carrier_tri _ _ _ _).symm
      rw [hp, hp]; exact hd hij
  · obtain ⟨hs, hs2, hc, hN, ⟨hcov, hd⟩, s1, s2, s3, s4, s5, -⟩ := F3.fig3e_pi_over_4 α (sin (α / 2)) (cos (α / 2)) h h1 rfl rfl
    refine ⟨_, _, _, _, _, _, _, ⟨?_, ?_⟩, s1, s2, s3, s4, s5, F3.F3e_pos _ _ hs hs2 hc hN 4, F3.F3e_pos _ _ hs hs2 hc hN 5⟩
    · have hp : ∀ i, f3piece (F3.F3e_A (sin (α / 2)) (cos (α / 2))) (F3.F3e_B (sin (α / 2)) (cos (α / 2))) (F3.F3e_C (sin (α / 2)) (cos (α / 2))) (F3.F3e_D (sin (α / 2)) (cos (α / 2))) (F3.F3e_E (sin (α / 2)) (cos (α / 2))) (F3.F3e_F (sin (α / 2)) (cos (α / 2))) (F3.F3e_G (sin (α / 2)) (cos (α / 2))) i = (F3.F3e_tl _ _ hs hs2 hc hN i).carrier := by
        intro i; fin_cases i <;> exact (carrier_tri _ _ _ _).symm
      simp only [hp]; rw [hcov]; exact carrier_tri _ _ _ _
    · intro i j hij
      have hp : ∀ i, f3piece (F3.F3e_A (sin (α / 2)) (cos (α / 2))) (F3.F3e_B (sin (α / 2)) (cos (α / 2))) (F3.F3e_C (sin (α / 2)) (cos (α / 2))) (F3.F3e_D (sin (α / 2)) (cos (α / 2))) (F3.F3e_E (sin (α / 2)) (cos (α / 2))) (F3.F3e_F (sin (α / 2)) (cos (α / 2))) (F3.F3e_G (sin (α / 2)) (cos (α / 2))) i = (F3.F3e_tl _ _ hs hs2 hc hN i).carrier := by
        intro i; fin_cases i <;> exact (carrier_tri _ _ _ _).symm
      rw [hp, hp]; exact hd hij
  · obtain ⟨hs, hs2, hc, hN, ⟨hcov, hd⟩, s1, s2, s3, s4, s5, -⟩ := F3.fig3g_all_angles α (sin (α / 2)) (cos (α / 2)) h h1 rfl rfl
    refine ⟨_, _, _, _, _, _, _, ⟨?_, ?_⟩, s1, s2, s3, s4, s5, F3.F3g_pos _ _ hs hs2 hc hN 4, F3.F3g_pos _ _ hs hs2 hc hN 5⟩
    · have hp : ∀ i, f3piece (F3.F3g_A (sin (α / 2)) (cos (α / 2))) (F3.F3g_B (sin (α / 2)) (cos (α / 2))) (F3.F3g_C (sin (α / 2)) (cos (α / 2))) (F3.F3g_D (sin (α / 2)) (cos (α / 2))) (F3.F3g_E (sin (α / 2)) (cos (α / 2))) (F3.F3g_F (sin (α / 2)) (cos (α / 2))) (F3.F3g_G (sin (α / 2)) (cos (α / 2))) i = (F3.F3g_tl _ _ hs hs2 hc hN i).carrier := by
        intro i; fin_cases i <;> exact (carrier_tri _ _ _ _).symm
      simp only [hp]; rw [hcov]; exact carrier_tri _ _ _ _
    · intro i j hij
      have hp : ∀ i, f3piece (F3.F3g_A (sin (α / 2)) (cos (α / 2))) (F3.F3g_B (sin (α / 2)) (cos (α / 2))) (F3.F3g_C (sin (α / 2)) (cos (α / 2))) (F3.F3g_D (sin (α / 2)) (cos (α / 2))) (F3.F3g_E (sin (α / 2)) (cos (α / 2))) (F3.F3g_F (sin (α / 2)) (cos (α / 2))) (F3.F3g_G (sin (α / 2)) (cos (α / 2))) i = (F3.F3g_tl _ _ hs hs2 hc hN i).carrier := by
        intro i; fin_cases i <;> exact (carrier_tri _ _ _ _).symm
      rw [hp, hp]; exact hd hij

end Erdos634.L95C

#print axioms Erdos634.L95C.fig3_all_alpha_tiling_nd
#print axioms Erdos634.L95C.L22B_K_eq
