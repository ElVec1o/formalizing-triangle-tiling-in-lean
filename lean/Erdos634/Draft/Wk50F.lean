import Erdos634.Draft.Wk50E7
import Erdos634.Draft.Wk49E

/-!
# Wk50F: `RedOK` for large `m`, the witness on the skew L-hexagon, and a negative control (DCG 19 Lemma 7, atoms R2/R3 closed)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
* `redOK_of_large`: the two clearance inequalities of `RedOK` (`b < |V_0 - V_{N-1}|`, `b - 2 l cos gamma < |V_2 - V_1|`, `b = l (sin gamma + 2 |cos gamma|)`, `l = |V_1 - V_0| / m`) hold for all large `m`
  (this is the print's "choose `m` large enough"; the other, geometric, clearance of atom R5 is separate).
* `lskew_reduction`: witness.  `Wk49E.lskewA` (skew L-hexagon, `cl = 0 1 0 1 0 1`, a reflex vertex) has `cl = false :: true :: false :: [true, false, true]`; for large `m` all hypotheses of `RedOK` hold and
  the reduced vertex function has the four angle values, the sequence `(1 0)^m ++ [0, 1, 0, 1]` and `half`.
* `ray_control`: the positivity of the ray factor of `intAngle3_ray` cannot be dropped: reflecting an end point through the vertex (factor `-1`) changes the angle (`pi/2` versus `3 pi / 2`).
-/

namespace Erdos634.Draft.Wk50

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49

theorem redOK_of_large {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} (hS : Std γ δ) (hcl : B.cl = false :: true :: y :: t) :
    ∃ m0 : ℕ, 1 ≤ m0 ∧ ∀ m, m0 ≤ m → RedOK B y t m := by
  obtain ⟨hγ, hδ, hsum, hne⟩ := hS
  have hp : B.P.v (0 - 1) ≠ B.P.v 0 := by
    have := side_ne_B B (0 - 1)
    rw [sub_add_cancel] at this
    exact this.symm
  have h12 : B.P.v (1 + 1) ≠ B.P.v 1 := side_ne_B B 1
  have hl0 : 0 < ‖B.P.v 0 - B.P.v (0 - 1)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp.symm)
  have hl1 : 0 < ‖B.P.v (1 + 1) - B.P.v 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
  set c := min ‖B.P.v 0 - B.P.v (0 - 1)‖ ‖B.P.v (1 + 1) - B.P.v 1‖ with hc
  have hcpos : 0 < c := lt_min hl0 hl1
  obtain ⟨m0, hm0⟩ := exists_nat_gt (5 * ‖eB B‖ / c)
  refine ⟨max m0 1, le_max_right _ _, fun m hm => ⟨⟨hγ, hδ, hsum, hne⟩, hcl, le_trans (le_max_right _ _) hm, ?_, ?_⟩⟩
  all_goals
    have hmR : (m0 : ℝ) ≤ m := by exact_mod_cast le_trans (le_max_left _ _) hm
    have hm1 : (0 : ℝ) < m := by
      have : 1 ≤ m := le_trans (le_max_right _ _) hm
      exact_mod_cast this
    have hL := norm_nonneg (eB B)
    have h5 : 5 * (‖eB B‖ / m) < c := by
      have : 5 * ‖eB B‖ / c < m := lt_of_lt_of_le hm0 hmR
      rw [div_lt_iff₀ hcpos] at this
      rw [← mul_div_assoc, div_lt_iff₀ hm1]
      linarith
    have hs : Real.sin γ ≤ 1 := Real.sin_le_one γ
    have hcs : |Real.cos γ| ≤ 1 := Real.abs_cos_le_one γ
    have hcab : Real.cos γ ≤ |Real.cos γ| := le_abs_self _
    have hcab' : -Real.cos γ ≤ |Real.cos γ| := neg_le_abs _
    have hℓ : 0 ≤ ‖eB B‖ / m := div_nonneg hL hm1.le
    have hmin0 : c ≤ ‖B.P.v 0 - B.P.v (0 - 1)‖ := min_le_left _ _
    have hmin1 : c ≤ ‖B.P.v (1 + 1) - B.P.v 1‖ := min_le_right _ _
    unfold bq
  · intro _
    have k1 : Real.sin γ + 2 * |Real.cos γ| ≤ 5 := by linarith
    have k2 := mul_le_mul_of_nonneg_left k1 hℓ
    linarith
  · intro _
    have k1 : Real.sin γ + 2 * |Real.cos γ| - 2 * Real.cos γ ≤ 5 := by linarith
    have k2 := mul_le_mul_of_nonneg_left k1 hℓ
    have k3 : ‖eB B‖ / m * (Real.sin γ + 2 * |Real.cos γ|) - 2 * (‖eB B‖ / m) * Real.cos γ = ‖eB B‖ / m * (Real.sin γ + 2 * |Real.cos γ| - 2 * Real.cos γ) := by ring
    have k4 : ‖eB B‖ / m * (Real.sin γ + 2 * |Real.cos γ|) - 2 * (‖eB B‖ / m) * Real.cos γ ≤ ‖eB B‖ / m * 5 := by rw [k3]; exact k2
    have k5 := lt_of_lt_of_le h5 hmin1
    exact lt_of_le_of_lt k4 (by linarith)

theorem lskew_cl' : Wk49.lskewA.cl = false :: true :: false :: [true, false, true] := by
  rw [Wk49.lskew_cl]

/-- witness: the skew L-hexagon reduces along its side `(V_0, V_1)` for every large `m` -/
theorem lskew_reduction : ∃ m, 1 ≤ m ∧ RedOK Wk49.lskewA false [true, false, true] m ∧
    List.ofFn (cls Wk49.dL (newVF Wk49.lskewA m)) = blk false m ++ [false, true, false, true] ∧
    (∀ j, Four Wk49.gL Wk49.dL (intAngle (newVF Wk49.lskewA m) j)) ∧
    (Finset.univ.filter fun j => cls Wk49.dL (newVF Wk49.lskewA m) j = false).card * 2 = nn Wk49.lskewA m := by
  obtain ⟨m0, hm0, h⟩ := redOK_of_large (B := Wk49.lskewA) (y := false) (t := [true, false, true]) Wk49.std_L lskew_cl'
  exact ⟨m0, hm0, h m0 le_rfl, cl_newVF (h m0 le_rfl), fun j => (newVF_ang (h m0 le_rfl) j).1, half_newVF (h m0 le_rfl)⟩

/-- negative control: reflecting an end point of a corner through its vertex (ray factor `-1`) changes the interior angle -/
theorem ray_control : intAngle3 !₂[-1, 0] !₂[0, 0] !₂[0, -1] ≠ intAngle3 !₂[-1, 0] !₂[0, 0] !₂[0, 1] ∧
    (!₂[0, -1] : Plane) - !₂[0, 0] = (-1 : ℝ) • ((!₂[0, 1] : Plane) - !₂[0, 0]) := by
  refine ⟨(intAngle3_left_ne_right).symm, ?_⟩
  ext i; fin_cases i <;> simp

end Erdos634.Draft.Wk50
