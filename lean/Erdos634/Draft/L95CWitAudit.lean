import Erdos634.Draft.L95CWit23
import Erdos634.Draft.L95CWit25
import Erdos634.Draft.L95CFig5Iff
import Erdos634.Draft.L95CFig5Neg
import Erdos634.Draft.L95CFig7EIff
import Erdos634.Draft.L95CFig7SIff

/-!
# L95C WitAudit: the witnesses asked for by the 2026-10-26 audit (G3, F3)

NOTE / UNAUDITED.  Credit: Laczkovich (Discrete Math. 140 (1995) 79-94), Beeson, Beeson-Zhang, Zhang, Roșu, Paliy, Herdt, Mihaletzky.
* `fig5_negative_witness`: the failure branch of `fig5_iff` is non-vacuous: `s = 1/4` (`N = 64/4096 - 32/256 + 12/16 - 1 = -23/64 < 0`) is a real parameter at which the pieces are NOT pairwise interior-disjoint;.
* `fig5_boundary_witness`: there is `s` in `(0, 1/2)` with `N(s) = 0` (intermediate value theorem, `N(0) = -1`, `N(1/2) = 1`), and the pieces are pairwise interior-disjoint there (boundary branch non-vacuous).
* `fig7e_negative_witness`, `fig7s_negative_witness`: `a = 1`, `b = 2` (`a < b`): the pieces overlap.
* `l95c_thm23_printed_instance_gt`: Thm 2.3 at `cos alpha = 3/5` (tile `(25, 30, 11)`, the regime `2 k^2 < 1`, `alpha > pi/4`).
* `l95c_thm25_all_six_ge`: Thm 2.5 at `cos alpha = 11/14` (`sqrt 3 sin alpha = 15/14`, tile `(5, 3, 7)`, `a > b`, `alpha >= pi/6`: the closing range of Fig. 7).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.LaczL35 Erdos634.Draft.LaczFormal Erdos634.L95C.Gen Erdos634.Laczkovich9u EuclideanGeometry

namespace Erdos634.L95C

theorem fig5_negative_witness :
    ¬ (Pairwise fun i j => Disjoint (interior (F5iff.S (1 / 4) 1 i)) (interior (F5iff.S (1 / 4) 1 j))) := by
  intro h
  have := (F5iff.fig5_iff (1 / 4) 1 (by norm_num) (by norm_num) (by norm_num)).mp h
  norm_num at this

theorem fig7e_negative_witness :
    ¬ (Pairwise fun i j => Disjoint (interior (E7iff.S 1 2 i)) (interior (E7iff.S 1 2 j))) := by
  intro h
  have := (E7iff.fig7e_iff 1 2 (by norm_num) (by norm_num)).mp h
  norm_num at this

theorem fig7s_negative_witness :
    ¬ (Pairwise fun i j => Disjoint (interior (S7iff.S 1 2 i)) (interior (S7iff.S 1 2 j))) := by
  intro h
  have := (S7iff.fig7s_iff 1 2 (by norm_num) (by norm_num)).mp h
  norm_num at this

theorem fig5_boundary_witness :
    ∃ s : ℝ, 0 < s ∧ s < 1 / 2 ∧ 64 * s ^ 6 - 32 * s ^ 4 + 12 * s ^ 2 - 1 = 0 ∧
      (Pairwise fun i j => Disjoint (interior (F5iff.S s 1 i)) (interior (F5iff.S s 1 j))) := by
  have hc : ContinuousOn (fun s : ℝ => 64 * s ^ 6 - 32 * s ^ 4 + 12 * s ^ 2 - 1) (Set.Icc 0 (1 / 2)) := by fun_prop
  have h0 : (fun s : ℝ => 64 * s ^ 6 - 32 * s ^ 4 + 12 * s ^ 2 - 1) 0 ≤ 0 := by norm_num
  have h1 : 0 ≤ (fun s : ℝ => 64 * s ^ 6 - 32 * s ^ 4 + 12 * s ^ 2 - 1) (1 / 2) := by norm_num
  obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hc ⟨h0, h1⟩
  have hs' : 64 * s ^ 6 - 32 * s ^ 4 + 12 * s ^ 2 - 1 = 0 := hs
  have hpos : 0 < s := by
    rcases eq_or_lt_of_le hs0 with h | h
    · subst h; norm_num at hs'
    · exact h
  have hlt : s < 1 / 2 := by
    rcases eq_or_lt_of_le hs1 with h | h
    · subst h; norm_num at hs'
    · exact h
  exact ⟨s, hpos, hlt, hs', (F5iff.fig5_iff s 1 hpos hlt (by norm_num)).mpr hs'.ge⟩

theorem l95c_thm23_printed_instance_gt :
    ∃ α : ℝ, 0 < α ∧ α < Real.pi / 3 ∧ (∃ q : ℚ, Real.cos α = q) ∧
      ∃ T : Tri, HasAngles T α α (Real.pi - 2 * α) ∧ PrintedConcl T α (2 * α) (Real.pi - 3 * α) := by
  set α : ℝ := Real.arccos (3 / 5) with hα
  have hcos : Real.cos α = ((3 / 5 : ℚ) : ℝ) := by
    rw [hα, Real.cos_arccos (by norm_num) (by norm_num)]; norm_num
  have h0 : 0 < α := by rw [hα]; exact Real.arccos_pos.mpr (by norm_num)
  have h1 : α < Real.pi / 3 := by
    by_contra hc
    push_neg at hc
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (Real.arccos_le_pi _) hc
    rw [Real.cos_pi_div_three, ← hα, hcos] at this
    norm_num at this
  obtain ⟨R, k, hk1, hk2, hB, hC, r0, r1, r2⟩ := tile23 α h0 h1 (3 / 5) hcos
  obtain ⟨T, q', hq', M, C, -, -, ha0, ha1⟩ := Erdos634.Laczkovich9t.thm23_first R k hk1 hk2 hB hC
  have v0 : vang T 0 = α := ha0.trans r0
  have v1 : vang T 1 = α := ha1.trans r0
  have v2 : vang T 2 = Real.pi - 2 * α := by have := vang_sum T; linarith
  have hH : HasAngles T α α (Real.pi - 2 * α) := ⟨1, by simpa using v0, by simpa using v1, by simpa using v2⟩
  exact ⟨α, h0, h1, ⟨3 / 5, hcos⟩, T, hH, thm23_printed α h0 h1 ⟨3 / 5, hcos⟩ T hH⟩


theorem l95c_thm25_all_six_ge :
    ∃ α β γ : ℝ, 0 < α ∧ α < Real.pi / 3 ∧ (∃ u : ℚ, Real.sqrt 3 * Real.sin α = u) ∧ (∃ v : ℚ, Real.cos α = v) ∧
      β = Real.pi / 3 - α ∧ γ = 2 * Real.pi / 3 ∧
      (∃ T : Tri, HasAngles T α α (Real.pi - 2 * α) ∧ PrintedConcl T α β γ) ∧
      (∃ T : Tri, HasAngles T α (2 * α) (Real.pi - 3 * α) ∧ PrintedConcl T α β γ) ∧
      (∃ T : Tri, HasAngles T α (2 * β) (2 * α + β) ∧ PrintedConcl T α β γ) ∧
      (∃ T : Tri, HasAngles T α (α + β) (α + 2 * β) ∧ PrintedConcl T α β γ) ∧
      (∃ T : Tri, HasAngles T (2 * α) (2 * β) (α + β) ∧ PrintedConcl T α β γ) ∧
      (∃ T : Tri, HasAngles T (α + β) (α + β) (α + β) ∧ PrintedConcl T α β γ) := by
  have hpi := Real.pi_pos
  set α : ℝ := Real.arccos (11 / 14) with hα
  have hcos : Real.cos α = ((11 / 14 : ℚ) : ℝ) := by
    rw [hα, Real.cos_arccos (by norm_num) (by norm_num)]; norm_num
  have h0 : 0 < α := by rw [hα]; exact Real.arccos_pos.mpr (by norm_num)
  have h1 : α < Real.pi / 3 := by
    by_contra hc
    push Not at hc
    have := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (Real.arccos_le_pi _) hc
    rw [Real.cos_pi_div_three, ← hα, hcos] at this
    norm_num at this
  have hu : Real.sqrt 3 * Real.sin α = ((15 / 14 : ℚ) : ℝ) := by
    rw [hα, Real.sin_arccos, ← Real.sqrt_mul (by norm_num)]
    have : (3 : ℝ) * (1 - (11 / 14) ^ 2) = (15 / 14) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]; norm_num
  have hv : ∃ v : ℚ, Real.cos α = v := ⟨11 / 14, hcos⟩
  set β : ℝ := Real.pi / 3 - α with hβ
  set γ : ℝ := 2 * Real.pi / 3 with hγ
  have hb : 0 < β := by rw [hβ]; linarith
  have P : ∀ T : Tri, (HasAngles T α α (Real.pi - 2 * α) ∨ HasAngles T α (2 * α) (Real.pi - 3 * α) ∨
      HasAngles T α (2 * β) (2 * α + β) ∨ HasAngles T α (α + β) (α + 2 * β) ∨
      HasAngles T (2 * α) (2 * β) (α + β) ∨ HasAngles T (α + β) (α + β) (α + β)) → PrintedConcl T α β γ :=
    fun T hT => thm25_printed α β γ h0 h1 ⟨15 / 14, hu⟩ hv hβ hγ T hT
  refine ⟨α, β, γ, h0, h1, ⟨15 / 14, hu⟩, hv, hβ, hγ, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
#print axioms Erdos634.L95C.fig5_negative_witness
#print axioms Erdos634.L95C.fig5_boundary_witness
#print axioms Erdos634.L95C.fig7e_negative_witness
#print axioms Erdos634.L95C.fig7s_negative_witness
#print axioms Erdos634.L95C.l95c_thm23_printed_instance_gt
#print axioms Erdos634.L95C.l95c_thm25_all_six_ge
