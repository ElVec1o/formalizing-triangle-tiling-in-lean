import Erdos634.Draft.Wk51E

/-!
# Wk51F: R4b + R4c, the winding identity of one reduction (DCG 19 Lemma 7)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
**`wind_strip`**: for the reduction `H : RedOK B y t m` of the side `V_0 V_1` and every point `z` off the edges of `A`, of the reduced polygon `A'` (`newVF B m`) and of the
`m` trapezoids `T_1, ..., T_m` (`trapB H j`, `j < m`):
`windP A z = windP A' z + sum_{j < m} windP T_j z`.
This is the print's "the boundary of `A'` is that of `A` with `V_{i-1}V_i, V_iV_{i+1}, V_{i+1}V_{i+2}` replaced by the zig-zag" together with the strip decomposition,
at the level of winding numbers; no loop surgery is needed, the identity is the telescoping of the `SP` steps (`Wk51B`) and the two collinear triples `V_{N-1}, V_0, U_1` and `V_1, U_2, V_2`
(`frame_data`, `c3`, `c4`).  The hypothesis "`z` off the edges" cannot be dropped (`Wk51A.SP_antisymm_fails`).
-/

namespace Erdos634.Draft.Wk51

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49 Erdos634.Draft.Wk50
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

section
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool}

/-- **R4b + R4c: the winding identity of one reduction.** -/
theorem wind_strip {m : ℕ} (H : RedOK B y t m) {z : Plane} (hA : z ∉ edgeSetP B.P.v) (hA' : z ∉ edgeSetP (newVF B m))
    (hT : ∀ j, j < m → z ∉ edgeSetP (trapB H j).v) :
    windP B.P.v z = windP (newVF B m) z + ∑ j ∈ Finset.range m, windP (trapB H j).v z := by
  obtain ⟨M, hN⟩ : ∃ M, B.N = M + 3 := ⟨B.N - 3, by have := four_le B; omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by have := H.hm; omega⟩
  obtain ⟨ρ0, hρ0, hc3⟩ := (frame_data H).2.2.1
  obtain ⟨ρ1, hρ1, hc4⟩ := (frame_data H).2.2.2
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hTe := fun j (hj : j < q + 1) => trapB_edges H j (hT j hj)
  have hTs : ∑ j ∈ Finset.range (q + 1), 2 * Real.pi * windP (trapB H j).v z =
      ∑ j ∈ Finset.range (q + 1), (SP z (zP (B.P.v 0) (uB B γ) (‖eB B‖ / ((q + 1 : ℕ) : ℝ)) γ j)
        (zP (B.P.v 0) (uB B γ) (‖eB B‖ / ((q + 1 : ℕ) : ℝ)) γ (j + 1)) +
          EE z (B.P.v 0) (uB B γ) (‖eB B‖ / ((q + 1 : ℕ) : ℝ)) γ j) :=
    Finset.sum_congr rfl (fun j _ => windP_trapB H j z)
  have eA0 := notin_edge hA 0
  have eA1 := notin_edge hA 1
  have eAn := notin_edge hA (0 - 1)
  rw [zero_add] at eA0
  rw [sub_add_cancel] at eAn
  have hv1 : vN B 1 = B.P.v 1 := vN_one B
  have hv2 : vN B 2 = B.P.v (1 + 1) := vN_two B
  have hvp := vN_pred B hN
  have hP : z ∉ segment ℝ (zP (B.P.v 0) (uB B γ) (‖eB B‖ / ((q + 1 : ℕ) : ℝ)) γ 0)
      (zP (B.P.v 0) (uB B γ) (‖eB B‖ / ((q + 1 : ℕ) : ℝ)) γ (q + 1)) := by
    rw [zP_zero, zP_m H]; exact eA0
  have SF := strip_frame (B.P.v 0) (uB B γ) (‖eB B‖ / ((q + 1 : ℕ) : ℝ)) γ (ell_pos H) H.std.1 (gamma_lt_pi H) z q hP
    (fun j hj => (hTe j (by omega)).2.1) (fun j hj => (hTe j (by omega)).2.2.1) (fun j hj => (hTe j (by omega)).2.2.2)
    (fun j h1 hj => by
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h := seg_lt z hA' (k := 2 * j' + 1) (by omega)
      have e1 : zig (B.P.v 0) (uB B γ) (‖eB B‖ / ((q + 1 : ℕ) : ℝ)) γ (2 * j' + 1) =
          zW (B.P.v 0) (uB B γ) (‖eB B‖ / ((q + 1 : ℕ) : ℝ)) γ (j' + 1) := zig_odd _ _ _ _ j'
      have e2 : zig (B.P.v 0) (uB B γ) (‖eB B‖ / ((q + 1 : ℕ) : ℝ)) γ (2 * j' + 1 + 1) =
          zX (B.P.v 0) (uB B γ) (‖eB B‖ / ((q + 1 : ℕ) : ℝ)) γ (j' + 1) := by
        have := zig_even (B.P.v 0) (uB B γ) (‖eB B‖ / ((q + 1 : ℕ) : ℝ)) γ (j' + 1)
        rwa [show 2 * (j' + 1) = 2 * j' + 1 + 1 by ring] at this
      rw [e1, e2] at h
      exact h)
  rw [zP_m H, zP_zero] at SF
  have t1 : SP z (vN B (M + 2)) (B.P.v 0) + SP z (B.P.v 0) (zX (B.P.v 0) (uB B γ) (‖eB B‖ / ((q + 1 : ℕ) : ℝ)) γ 0) +
      SP z (zX (B.P.v 0) (uB B γ) (‖eB B‖ / ((q + 1 : ℕ) : ℝ)) γ 0) (vN B (M + 2)) = 0 := by
    rw [hvp]
    refine SP_tri_line' (a := B.P.v (0 - 1)) (d := B.P.v 0 - B.P.v (0 - 1)) (r0 := 0) (s0 := 1) (t0 := ρ0) (by simp) (by simp)
      (by rw [← hc3]; abel) ?_ ?_ ?_
    · exact eAn
    · rw [segment_symm]
      have h := (hTe 0 (by omega)).2.2.2
      rwa [zP_zero] at h
    · rw [← hvp, segment_symm]; exact seg_last z hA' H.hm hN
  have t2 : SP z (B.P.v (1 + 1)) (B.P.v 1) + SP z (B.P.v 1) (zW (B.P.v 0) (uB B γ) (‖eB B‖ / ((q + 1 : ℕ) : ℝ)) γ (q + 1)) +
      SP z (zW (B.P.v 0) (uB B γ) (‖eB B‖ / ((q + 1 : ℕ) : ℝ)) γ (q + 1)) (B.P.v (1 + 1)) = 0 := by
    refine SP_tri_line' (a := B.P.v (1 + 1)) (d := B.P.v 1 - B.P.v (1 + 1)) (r0 := 0) (s0 := 1) (t0 := ρ1) (by simp) (by simp)
      (by rw [← hc4]; abel) ?_ ?_ ?_
    · rw [segment_symm]; exact eA1
    · have h := (hTe q (by omega)).2.1
      rw [zP_m H] at h; exact h
    · rw [← hv2]; exact seg_mid z hA' rfl
  have a1 : SP z (B.P.v 1) (B.P.v (1 + 1)) + SP z (B.P.v (1 + 1)) (B.P.v 1) = 0 := SP_antisymm eA1
  have a2 : SP z (B.P.v 0) (zX (B.P.v 0) (uB B γ) (‖eB B‖ / ((q + 1 : ℕ) : ℝ)) γ 0) +
      SP z (zX (B.P.v 0) (uB B γ) (‖eB B‖ / ((q + 1 : ℕ) : ℝ)) γ 0) (B.P.v 0) = 0 := by
    apply SP_antisymm'
    have h := (hTe 0 (by omega)).2.2.2
    rwa [zP_zero] at h
  have a3 : SP z (vN B (M + 2)) (zX (B.P.v 0) (uB B γ) (‖eB B‖ / ((q + 1 : ℕ) : ℝ)) γ 0) +
      SP z (zX (B.P.v 0) (uB B γ) (‖eB B‖ / ((q + 1 : ℕ) : ℝ)) γ 0) (vN B (M + 2)) = 0 :=
    SP_antisymm (seg_last z hA' H.hm hN)
  have sA := sumA (B := B) z hN
  have sA' := sumA' H z hN rfl
  rw [vN_zero', hv1, hv2] at sA
  rw [hv2] at sA'
  have key : 2 * Real.pi * windP B.P.v z = 2 * Real.pi * (windP (newVF B (q + 1)) z + ∑ j ∈ Finset.range (q + 1), windP (trapB H j).v z) := by
    rw [mul_add, Finset.mul_sum, hTs]
    linear_combination sA - sA' - SF + a1 - t2 + t1 - a2 - a3
  exact mul_left_cancel₀ hpi key

end

end Erdos634.Draft.Wk51
