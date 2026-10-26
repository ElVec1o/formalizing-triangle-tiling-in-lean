import Erdos634.Draft.L95CWit24

/-!
# L95C Wit24b: witnesses for ALL FIVE triples of the printed Theorem 2.4 (audit batch 2026-10-26: second witness, s = 9/20)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.4), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt.
At `alpha = 2 arcsin (9/20)` (`sin(alpha/2) = 9/20` rational, `a0 = 9/10`, `N(a0) > 0`: the printed-picture branch, a second parameter beside `1/4`; `0 < alpha < pi/3`), `beta = (pi - 3 alpha)/2`, `gamma = (pi + alpha)/2`, each of
the five angle triples of the printed theorem is realised by a CONSTRUCTED triangle and `thm24_printed` gives `PrintedConcl`.  (`wit24_printed` covers only the third triple.)
-/

open scoped Classical
open Erdos634.Geometry Erdos634.LaczL35

namespace Erdos634.L95C

theorem l95c_thm24_all_five_s920 :
    ∃ α β γ : ℝ, 0 < α ∧ α < Real.pi / 3 ∧ (∃ q : ℚ, Real.sin (α / 2) = q) ∧ β = (Real.pi - 3 * α) / 2 ∧
      γ = (Real.pi + α) / 2 ∧
      (∃ T : Tri, HasAngles T α α (Real.pi - 2 * α) ∧ PrintedConcl T α β γ) ∧
      (∃ T : Tri, HasAngles T α (α + β) (α + β) ∧ PrintedConcl T α β γ) ∧
      (∃ T : Tri, HasAngles T β β (3 * α) ∧ PrintedConcl T α β γ) ∧
      (∃ T : Tri, HasAngles T α (2 * α) (2 * β) ∧ PrintedConcl T α β γ) ∧
      (∃ T : Tri, HasAngles T β (2 * α) (α + β) ∧ PrintedConcl T α β γ) := by
  have hpi := Real.pi_pos
  set α : ℝ := 2 * Real.arcsin (9 / 20) with hα
  have hsin : Real.sin (α / 2) = ((9 / 20 : ℚ) : ℝ) := by
    rw [hα, show 2 * Real.arcsin (9 / 20) / 2 = Real.arcsin (9 / 20) by ring,
      Real.sin_arcsin (by norm_num) (by norm_num)]
    norm_num
  have h0 : 0 < α := by
    rw [hα]; have := Real.arcsin_pos.mpr (show (0 : ℝ) < 9 / 20 by norm_num); linarith
  have h1 : α < Real.pi / 3 := by
    rw [hα]
    by_contra hc
    push Not at hc
    have h6 : Real.pi / 6 ≤ Real.arcsin (9 / 20) := by linarith
    have := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (Real.arcsin_le_pi_div_two _) h6
    rw [Real.sin_pi_div_six, Real.sin_arcsin (by norm_num) (by norm_num)] at this
    norm_num at this
  set β : ℝ := (Real.pi - 3 * α) / 2 with hβ
  set γ : ℝ := (Real.pi + α) / 2 with hγ
  have hb : 0 < β := by rw [hβ]; linarith
  have P : ∀ T : Tri, (HasAngles T α α (Real.pi - 2 * α) ∨ HasAngles T α (α + β) (α + β) ∨ HasAngles T β β (3 * α) ∨
      HasAngles T α (2 * α) (2 * β) ∨ HasAngles T β (2 * α) (α + β)) → PrintedConcl T α β γ :=
    fun T hT => thm24_printed α β γ h0 h1 ⟨9 / 20, hsin⟩ hβ hγ T hT
  refine ⟨α, β, γ, h0, h1, ⟨9 / 20, hsin⟩, hβ, hγ, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨T, hT⟩ := tri_with_angles α α (Real.pi - 2 * α) h0 h0 (by linarith) (by ring)
    exact ⟨T, hT, P T (Or.inl hT)⟩
  · obtain ⟨T, hT⟩ := tri_with_angles α (α + β) (α + β) h0 (by linarith) (by linarith) (by rw [hβ]; ring)
    exact ⟨T, hT, P T (Or.inr (Or.inl hT))⟩
  · obtain ⟨T, hT⟩ := tri_with_angles β β (3 * α) hb hb (by linarith) (by rw [hβ]; ring)
    exact ⟨T, hT, P T (Or.inr (Or.inr (Or.inl hT)))⟩
  · obtain ⟨T, hT⟩ := tri_with_angles α (2 * α) (2 * β) h0 (by linarith) (by linarith) (by rw [hβ]; ring)
    exact ⟨T, hT, P T (Or.inr (Or.inr (Or.inr (Or.inl hT))))⟩
  · obtain ⟨T, hT⟩ := tri_with_angles β (2 * α) (α + β) hb (by linarith) (by linarith) (by rw [hβ]; ring)
    exact ⟨T, hT, P T (Or.inr (Or.inr (Or.inr (Or.inr hT))))⟩

end Erdos634.L95C

#print axioms Erdos634.L95C.l95c_thm24_all_five_s920
