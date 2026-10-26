import Erdos634.Draft.LaczFormalL9Wit
import Erdos634.Draft.LaczFormalL35Print
import Erdos634.Draft.LaczFormalL28All

/-!
# L95C Wit25: witnesses for ALL SIX triples of the printed Theorem 2.5 (Stage A-fix4, 2026-10-26)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94, Thm 2.5), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
For `alpha = arccos (13/14)` (tile `(3, 5, 7)`: `cos alpha = 13/14`, `sqrt 3 sin alpha = 9/14`, both rational, `0 < alpha < pi/3`), `beta = pi/3 - alpha`,
`gamma = 2 pi/3`, each of the six angle triples of the printed theorem is realised by a CONSTRUCTED triangle `T` and `thm25_printed` gives
`PrintedConcl T alpha beta gamma` (T is a union of congruent copies of a triangle with angles `(alpha, beta, gamma)`).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.LaczL35 Erdos634.Draft.LaczFormal

namespace Erdos634.L95C

theorem exists_vang_tri (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x + y < Real.pi) :
    ∃ T : Tri, vang T 0 = x ∧ vang T 1 = y ∧ vang T 2 = Real.pi - x - y := by
  obtain ⟨T, h0, h1⟩ := exists_tri_angles hx hy hxy
  have h0' : vang T 0 = x := h0
  have h1' : vang T 1 = y := h1
  refine ⟨T, h0', h1', ?_⟩
  have := vang_sum T
  linarith

theorem hasAngles_of_vang {T : Tri} {x y z : ℝ} (h0 : vang T 0 = x) (h1 : vang T 1 = y) (h2 : vang T 2 = z) :
    HasAngles T x y z := ⟨1, by simpa using h0, by simpa using h1, by simpa using h2⟩

theorem tri_with_angles (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hs : x + y + z = Real.pi) :
    ∃ T : Tri, HasAngles T x y z := by
  obtain ⟨T, h0, h1, h2⟩ := exists_vang_tri x y hx hy (by linarith)
  exact ⟨T, hasAngles_of_vang h0 h1 (by rw [h2]; linarith)⟩

theorem l95c_thm25_all_six :
    ∃ α β γ : ℝ, 0 < α ∧ α < Real.pi / 3 ∧ (∃ u : ℚ, Real.sqrt 3 * Real.sin α = u) ∧ (∃ v : ℚ, Real.cos α = v) ∧
      β = Real.pi / 3 - α ∧ γ = 2 * Real.pi / 3 ∧
      (∃ T : Tri, HasAngles T α α (Real.pi - 2 * α) ∧ PrintedConcl T α β γ) ∧
      (∃ T : Tri, HasAngles T α (2 * α) (Real.pi - 3 * α) ∧ PrintedConcl T α β γ) ∧
      (∃ T : Tri, HasAngles T α (2 * β) (2 * α + β) ∧ PrintedConcl T α β γ) ∧
      (∃ T : Tri, HasAngles T α (α + β) (α + 2 * β) ∧ PrintedConcl T α β γ) ∧
      (∃ T : Tri, HasAngles T (2 * α) (2 * β) (α + β) ∧ PrintedConcl T α β γ) ∧
      (∃ T : Tri, HasAngles T (α + β) (α + β) (α + β) ∧ PrintedConcl T α β γ) := by
  have hpi := Real.pi_pos
  set α : ℝ := Real.arccos (13 / 14) with hα
  have hcos : Real.cos α = ((13 / 14 : ℚ) : ℝ) := by
    rw [hα, Real.cos_arccos (by norm_num) (by norm_num)]; norm_num
  have h0 : 0 < α := by rw [hα]; exact Real.arccos_pos.mpr (by norm_num)
  have h1 : α < Real.pi / 3 := by
    by_contra hc
    push Not at hc
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (Real.arccos_le_pi _) hc
    rw [Real.cos_pi_div_three, ← hα, hcos] at this
    norm_num at this
  have hu : Real.sqrt 3 * Real.sin α = ((9 / 14 : ℚ) : ℝ) := by
    rw [hα, Real.sin_arccos, ← Real.sqrt_mul (by norm_num)]
    have : (3 : ℝ) * (1 - (13 / 14) ^ 2) = (9 / 14) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]; norm_num
  have hv : ∃ v : ℚ, Real.cos α = v := ⟨13 / 14, hcos⟩
  set β : ℝ := Real.pi / 3 - α with hβ
  set γ : ℝ := 2 * Real.pi / 3 with hγ
  have hb : 0 < β := by rw [hβ]; linarith
  have P : ∀ T : Tri, (HasAngles T α α (Real.pi - 2 * α) ∨ HasAngles T α (2 * α) (Real.pi - 3 * α) ∨
      HasAngles T α (2 * β) (2 * α + β) ∨ HasAngles T α (α + β) (α + 2 * β) ∨
      HasAngles T (2 * α) (2 * β) (α + β) ∨ HasAngles T (α + β) (α + β) (α + β)) → PrintedConcl T α β γ :=
    fun T hT => thm25_printed α β γ h0 h1 ⟨9 / 14, hu⟩ hv hβ hγ T hT
  refine ⟨α, β, γ, h0, h1, ⟨9 / 14, hu⟩, hv, hβ, hγ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨T, hT⟩ := tri_with_angles α α (Real.pi - 2 * α) h0 h0 (by linarith) (by ring)
    exact ⟨T, hT, P T (Or.inl hT)⟩
  · obtain ⟨T, hT⟩ := tri_with_angles α (2 * α) (Real.pi - 3 * α) h0 (by linarith) (by linarith) (by ring)
    exact ⟨T, hT, P T (Or.inr (Or.inl hT))⟩
  · obtain ⟨T, hT⟩ := tri_with_angles α (2 * β) (2 * α + β) h0 (by linarith) (by linarith) (by rw [hβ]; ring)
    exact ⟨T, hT, P T (Or.inr (Or.inr (Or.inl hT)))⟩
  · obtain ⟨T, hT⟩ := tri_with_angles α (α + β) (α + 2 * β) h0 (by linarith) (by linarith) (by rw [hβ]; ring)
    exact ⟨T, hT, P T (Or.inr (Or.inr (Or.inr (Or.inl hT))))⟩
  · obtain ⟨T, hT⟩ := tri_with_angles (2 * α) (2 * β) (α + β) (by linarith) (by linarith) (by linarith) (by rw [hβ]; ring)
    exact ⟨T, hT, P T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hT)))))⟩
  · obtain ⟨T, hT⟩ := tri_with_angles (α + β) (α + β) (α + β) (by linarith) (by linarith) (by linarith) (by rw [hβ]; ring)
    exact ⟨T, hT, P T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hT)))))⟩

end Erdos634.L95C

#print axioms Erdos634.L95C.l95c_thm25_all_six
