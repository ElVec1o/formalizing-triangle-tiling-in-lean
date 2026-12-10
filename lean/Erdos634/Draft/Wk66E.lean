import Mathlib
import Erdos634.Draft.Wk66D
import Erdos634.Draft.Wk64K

/-!
# Wk66E: DCG 19 Theorem 3, the elongation case (atom T3-6b, part 5): the interior angles of `A'` (`A` minus a small equilateral triangle on a side)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Theorem 3.
For the extended loop `g = fun j => extVL P (gW Q) j.val` of `trapDec_tri_surgery` (`n + 1 + 2` vertices, side length `l`, `gW Q 0 = (l/2, 0)`, `gW Q 1 = (0, sqrt 3 l / 2)`, `gW Q 2 = (-l/2, 0)`):
* `ang_tri0`: `intAngle g n = 2 pi / 3`; `ang_tri1`: `intAngle g (n+1) = 5 pi / 3`; `ang_tri2`: `intAngle g (n+2) = 2 pi / 3`;
  (the old vertices keep their angle: `Wk64.ang_old_gen`, the neighbours of `v_0`, `v_{n-1}` move along the same ray).
-/

namespace Erdos634.Draft.Wk66

open scoped Classical Fin.NatCast RealInnerProductSpace
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk52 (nx fin_cast_val)
open Erdos634.Draft.Wk61 (extVL extL_lt extL_chain nxL_lt nxL_last)
open Erdos634.Draft.Wk62 Erdos634.Draft.Wk64 Real

theorem c23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
theorem s23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

section
variable {n : ℕ} [NeZero n] (P : SimpleLoop n) (hn3 : 3 ≤ n) (Q : SimpleLoop 3) {u : Plane} (hu : ‖u‖ = 1) (O : Plane)
  {d l : ℝ} (hl : 0 < l) (hld : l < d) (hv0 : vNP P n = fpt O u (-d) 0) (hvn : vNP P (n - 1) = fpt O u d 0)
  (hW0 : gW Q 0 = fpt O u (l / 2) 0) (hW1 : gW Q 1 = fpt O u 0 (Real.sqrt 3 / 2 * l)) (hW2 : gW Q 2 = fpt O u (-(l / 2)) 0)
  (g : Fin (n + 1 + 2) → Plane) (hg : ∀ j : Fin (n + 1 + 2), g j = extVL P (gW Q) j.val)

include hu hn3 hl hld hvn hW0 hW1 hg in
theorem ang_tri0 : intAngle g ⟨n, by omega⟩ = 2 * Real.pi / 3 := by
  have hpi := Real.pi_pos
  rw [angL_key_gen P hn3 (gW Q) g hg n (by omega), if_neg (by omega),
    nxL_lt (N := n + 1 + 2) (k := n) (by omega), extL_lt P (gW Q) (by omega : n - 1 < n), hvn]
  have c0 : extVL P (gW Q) n = gW Q 0 := extL_chain P (gW Q) 0
  have c1 : extVL P (gW Q) (n + 1) = gW Q 1 := extL_chain P (gW Q) 1
  rw [c0, c1, hW0, hW1]
  refine ang_dir hu O (s := d - l / 2) (t := l) (a := 0) (b := 2 * Real.pi / 3) (by linarith) hl ?_ ?_ ?_ ?_
    (by positivity) (by linarith) ?_ ?_
  · rw [Real.cos_zero]; ring
  · rw [Real.sin_zero]; ring
  · rw [c23]; ring
  · rw [s23]; ring
  · rw [zero_sub, Real.cos_neg]
  · rw [sub_zero]

include hu hn3 hl hW0 hW1 hW2 hg in
theorem ang_tri1 : intAngle g ⟨n + 1, by omega⟩ = 5 * Real.pi / 3 := by
  have hpi := Real.pi_pos
  rw [angL_key_gen P hn3 (gW Q) g hg (n + 1) (by omega), if_neg (by omega), Nat.add_sub_cancel,
    nxL_lt (N := n + 1 + 2) (k := n + 1) (by omega)]
  have c0 : extVL P (gW Q) n = gW Q 0 := extL_chain P (gW Q) 0
  have c1 : extVL P (gW Q) (n + 1) = gW Q 1 := extL_chain P (gW Q) 1
  have c2 : extVL P (gW Q) (n + 1 + 1) = gW Q 2 := extL_chain P (gW Q) 2
  rw [c0, c1, c2, hW0, hW1, hW2]
  refine ang_dir hu O (s := l) (t := l) (a := -(Real.pi / 3)) (b := -(2 * Real.pi / 3)) hl hl ?_ ?_ ?_ ?_
    (by positivity) (by linarith) ?_ ?_
  · rw [Real.cos_neg, Real.cos_pi_div_three]; ring
  · rw [Real.sin_neg, Real.sin_pi_div_three]; ring
  · rw [Real.cos_neg, c23]; ring
  · rw [Real.sin_neg, s23]; ring
  · rw [show -(Real.pi / 3) - -(2 * Real.pi / 3) = Real.pi / 3 by ring, show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring,
      Real.cos_two_pi_sub]
  · rw [show -(2 * Real.pi / 3) - -(Real.pi / 3) = -(Real.pi / 3) by ring, show 5 * Real.pi / 3 = 2 * Real.pi - Real.pi / 3 by ring,
      Real.sin_two_pi_sub, Real.sin_neg]

include hu hn3 hl hld hv0 hW1 hW2 hg in
theorem ang_tri2 : intAngle g ⟨n + 2, by omega⟩ = 2 * Real.pi / 3 := by
  have hpi := Real.pi_pos
  rw [angL_key_gen P hn3 (gW Q) g hg (n + 2) (by omega), if_neg (by omega)]
  have hl' : nx (n + 1 + 2) (n + 2) = 0 := by unfold nx; rw [if_neg (by omega)]
  rw [hl', show n + 2 - 1 = n + 1 by omega, extL_chain P (gW Q) 1,
    show n + 2 = n + 2 from rfl, extL_chain P (gW Q) 2,
    extL_lt P (gW Q) (by omega : 0 < n), ← vNP_n0, hv0, hW1, hW2]
  refine ang_dir hu O (s := l) (t := d - l / 2) (a := Real.pi / 3) (b := Real.pi) hl (by linarith) ?_ ?_ ?_ ?_
    (by positivity) (by linarith) ?_ ?_
  · rw [Real.cos_pi_div_three]; ring
  · rw [Real.sin_pi_div_three]; ring
  · rw [Real.cos_pi]; ring
  · rw [Real.sin_pi]; ring
  · rw [show Real.pi / 3 - Real.pi = -(2 * Real.pi / 3) by ring, Real.cos_neg, c23]
  · rw [show Real.pi - Real.pi / 3 = 2 * Real.pi / 3 by ring]

end

end Erdos634.Draft.Wk66
