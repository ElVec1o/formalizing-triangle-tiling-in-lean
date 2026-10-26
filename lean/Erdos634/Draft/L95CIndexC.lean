import Erdos634.Draft.L95CFig4Gen
import Erdos634.Draft.L95CL22Gen
import Erdos634.Draft.L95CFig6Gen
import Erdos634.Draft.L95CThm31Pinwheel
import Erdos634.Draft.L95CFig5Gen
import Erdos634.Draft.L95CFig5Neg
import Erdos634.Draft.L95CFig7EGen
import Erdos634.Draft.L95CFig7ENeg
import Erdos634.Draft.L95CFig7SGen
import Erdos634.Draft.L95CFig7SNeg

/-!
# L95C IndexC: axioms and witnesses for the Stage C generic theorems (2026-10-26)
NOTE / UNAUDITED.  Credit: Laczkovich, Beeson, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
-/
open Real

/-- Witness, Fig. 4: `alpha = pi/4` is in range, so the hypotheses of `fig4_all_angles` are satisfiable. -/
example : ∃ (hs : 0 < Real.sin (π / 4 / 2)) (hs2 : Real.sin (π / 4 / 2) < 1 / 2) (hc : 0 < Real.cos (π / 4 / 2)), True := by
  obtain ⟨hs, hs2, hc, _⟩ := Erdos634.L95C.F4.fig4_all_angles (π / 4) _ _ (by linarith [pi_pos]) (by linarith [pi_pos]) rfl rfl
  exact ⟨hs, hs2, hc, trivial⟩

/-- Witness, Lemma 2.2(ii): `alpha = beta = pi/6`, `p = 10`, `q = 1`. -/
example : ∃ P : Erdos634.L95C.L22.Par, P.sa = Real.sin (π / 6) := by
  have h : (1 : ℝ) * Real.sin (π / 6) / Real.sin (π / 6) <
      10 - 1 * Real.sin (π / 6 + 2 * (π / 6)) / Real.sin (π / 6) := by
    rw [show π / 6 + 2 * (π / 6) = π / 2 by ring, Real.sin_pi_div_six, Real.sin_pi_div_two]
    norm_num
  obtain ⟨P, h1, -⟩ := Erdos634.L95C.L22.lemma22ii_all_angles (π / 6) (π / 6) 10 1 (by positivity) (by positivity)
    (by linarith [pi_pos]) (by norm_num) (by norm_num) h
  exact ⟨P, h1⟩

/-- Witness, Fig. 5(1): `alpha = 2 arcsin(9/20)` (`s = 9/20`, `N = 0.649... > 0`). -/
example : ∃ (hs : 0 < (9 / 20 : ℝ)) (hs2 : (9 / 20 : ℝ) < 1 / 2) (hc : 0 < Real.cos (Real.arcsin (9 / 20))) (hN' : 0 < Erdos634.L95C.F5.F5__FN (9 / 20)), True := by
  have hlt : Real.arcsin (9 / 20) < π / 6 := by
    by_contra hge
    push Not at hge
    have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (Real.arcsin_le_pi_div_two (9 / 20)) hge
    rw [Real.sin_pi_div_six, Real.sin_arcsin (by norm_num) (by norm_num)] at h1
    norm_num at h1
  have hpos : 0 < Real.arcsin (9 / 20) := Real.arcsin_pos.mpr (by norm_num)
  have hsd : (9 / 20 : ℝ) = Real.sin (2 * Real.arcsin (9 / 20) / 2) := by
    rw [mul_div_cancel_left₀ _ (two_ne_zero), Real.sin_arcsin (by norm_num) (by norm_num)]
  obtain ⟨a, b, c, d, -⟩ := Erdos634.L95C.F5.fig5_closing (2 * Real.arcsin (9 / 20)) (9 / 20) (Real.cos (Real.arcsin (9 / 20)))
    (by linarith) (by linarith [pi_pos]) hsd (by rw [mul_div_cancel_left₀ _ (two_ne_zero)]) (by norm_num)
  exact ⟨a, b, c, d, trivial⟩

/-- Witness, Fig. 7 (fifth and second pictures, closing range): `a = 2 > b = 1`. -/
example : (∃ P : Erdos634.L95C.E7.Par7, P.a = 2) ∧ (∃ P : Erdos634.L95C.S7.Par7, P.a = 2) := by
  obtain ⟨P, h, -⟩ := Erdos634.L95C.E7.fig7e_closing 2 1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Q, h', -⟩ := Erdos634.L95C.S7.fig7s_closing 2 1 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨P, h⟩, ⟨Q, h'⟩⟩

/-- Witness, pinwheel: no hypotheses; the conclusion is non-vacuous (it supplies the structure). -/
example : ∃ P : Erdos634.L95C.PW.Par3, P.r = Real.sqrt 3 := by
  obtain ⟨P, h, -⟩ := Erdos634.L95C.PW.thm31_pinwheel
  exact ⟨P, h⟩

#print axioms Erdos634.L95C.F4.fig4_all_angles
#print axioms Erdos634.L95C.L22.lemma22ii_all_angles
#print axioms Erdos634.L95C.L22.lemma22iii_all_angles
#print axioms Erdos634.L95C.F6.fig6_all_angles
#print axioms Erdos634.L95C.PW.thm31_pinwheel
#print axioms Erdos634.L95C.F5.fig5_closing
#print axioms Erdos634.L95C.F5n.fig5_overlap_angle
#print axioms Erdos634.L95C.E7.fig7e_closing
#print axioms Erdos634.L95C.E7n.fig7e_overlap
#print axioms Erdos634.L95C.S7.fig7s_closing
#print axioms Erdos634.L95C.S7n.fig7s_overlap
