import Erdos634.Draft.Wk51D
import Erdos634.Draft.Wk50E3

/-!
# Wk51E: R4b + R4c, the winding identity of the reduction (DCG 19 Lemma 7)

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
variable {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ}

theorem notin_newV (z : Plane) (hz : z ∉ edgeSetP (newVF B m)) (k : ℕ) (hk : k < nn B m) :
    z ∉ segment ℝ (newV B m k) (newV B m (if k + 1 < nn B m then k + 1 else 0)) := by
  have h2 : 2 ≤ nn B m := by have := nn_ge B m; omega
  have := notin_edge hz ⟨k, hk⟩
  unfold newVF at this
  rw [fin_nx h2] at this
  exact this

theorem seg_lt (z : Plane) (hz : z ∉ edgeSetP (newVF B m)) {k : ℕ} (hk : k + 1 < 2 * m) :
    z ∉ segment ℝ (zig (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ k) (zig (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ (k + 1)) := by
  have := nn_ge B m
  have h := notin_newV z hz k (by omega)
  rw [if_pos (by omega), newV_lt B (by omega), newV_lt B hk] at h
  exact h

theorem seg_mid (z : Plane) (hz : z ∉ edgeSetP (newVF B m)) {q : ℕ} (hm : m = q + 1) :
    z ∉ segment ℝ (zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ m) (vN B 2) := by
  have := nn_ge B m
  have h := notin_newV z hz (2 * q + 1) (by omega)
  rw [if_pos (by omega), newV_lt B (by omega), newV_ge B (by omega)] at h
  have e1 : zig (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ (2 * q + 1) = zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ (q + 1) :=
    zig_odd _ _ _ _ q
  have e2 : 2 * q + 1 + 1 + 2 - 2 * m = 2 := by omega
  rw [e1, e2, ← hm] at h
  exact h

theorem seg_last (z : Plane) (hz : z ∉ edgeSetP (newVF B m)) (hm1 : 1 ≤ m) {M : ℕ} (hN : B.N = M + 3) :
    z ∉ segment ℝ (vN B (M + 2)) (zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ 0) := by
  have hn : nn B m = M + 1 + 2 * m := by unfold nn; omega
  have h := notin_newV z hz (2 * m + M) (by omega)
  rw [hn, if_neg (by omega), newV_ge B (by omega), newV_lt B (by omega), zig_zero] at h
  have e1 : 2 * m + M + 2 - 2 * m = M + 2 := by omega
  rw [e1] at h
  exact h

theorem vN_pred (B : PolyA γ δ) {M : ℕ} (hN : B.N = M + 3) : vN B (M + 2) = B.P.v (0 - 1) := by
  have := vN_N_sub_one B
  have h : B.N - 1 = M + 2 := by omega
  rwa [h] at this

end

end Erdos634.Draft.Wk51
