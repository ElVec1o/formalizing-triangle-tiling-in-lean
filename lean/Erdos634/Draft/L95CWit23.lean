import Erdos634.Draft.LaczFormal9u

/-!
# L95C Wit23: a witness for the PRINTED statement of Laczkovich DM 140 (1995), Theorem 2.3 (Stage A, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) Thm 2.3), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt.
Formalization debt, not /goal progress.  The existing `wit_thm23_first` instantiates the inner theorem `thm23_first`; here
`thm23_printed` itself is applied at `alpha = arccos (3/4)` (`0 < alpha < pi/3`, `cos alpha = 3/4` rational) to an isosceles triangle `T` with
angles `(alpha, alpha, pi - 2 alpha)` that is constructed (not assumed), and the printed conclusion (`PrintedConcl`) is obtained.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.LaczL35 EuclideanGeometry Erdos634.Laczkovich9u

namespace Erdos634.L95C

theorem l95c_thm23_printed_instance :
    ∃ α : ℝ, 0 < α ∧ α < Real.pi / 3 ∧ (∃ q : ℚ, Real.cos α = q) ∧
      ∃ T : Tri, HasAngles T α α (Real.pi - 2 * α) ∧ PrintedConcl T α (2 * α) (Real.pi - 3 * α) := by
  set α : ℝ := Real.arccos (3 / 4) with hα
  have hcos : Real.cos α = ((3 / 4 : ℚ) : ℝ) := by
    rw [hα, Real.cos_arccos (by norm_num) (by norm_num)]; norm_num
  have h0 : 0 < α := by rw [hα]; exact Real.arccos_pos.mpr (by norm_num)
  have h1 : α < Real.pi / 3 := by
    by_contra hc
    push_neg at hc
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (Real.arccos_le_pi _) hc
    rw [Real.cos_pi_div_three, ← hα, hcos] at this
    norm_num at this
  obtain ⟨R, k, hk1, hk2, hB, hC, r0, r1, r2⟩ := tile23 α h0 h1 (3 / 4) hcos
  obtain ⟨T, q', hq', M, C, -, -, ha0, ha1⟩ := Erdos634.Laczkovich9t.thm23_first R k hk1 hk2 hB hC
  have v0 : vang T 0 = α := ha0.trans r0
  have v1 : vang T 1 = α := ha1.trans r0
  have v2 : vang T 2 = Real.pi - 2 * α := by have := vang_sum T; linarith
  have hH : HasAngles T α α (Real.pi - 2 * α) := ⟨1, by simpa using v0, by simpa using v1, by simpa using v2⟩
  exact ⟨α, h0, h1, ⟨3 / 4, hcos⟩, T, hH, thm23_printed α h0 h1 ⟨3 / 4, hcos⟩ T hH⟩

end Erdos634.L95C

#print axioms Erdos634.L95C.l95c_thm23_printed_instance
