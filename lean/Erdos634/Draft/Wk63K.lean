import Erdos634.Draft.Wk63J

/-!
# Wk63K: DCG 19 Theorem 3, Case II: witness and controls for the spiral polygon `D` (atom T3-2c, part 10)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II.
* `ddWitness : DD 2 (2 pi / 5) 1 1` (`k = 5`, `gamma = 72` degrees, `l = c = 1`) and `D_loop_witness`: the hypotheses of `D_loop` are satisfiable; `D` is a `SimpleLoop 7` there;
* `control_rho_ge_one`: without a lower bound on `c` the ratio `rho = l/b` can exceed `1` (then the last leg of the spiral would not end inside the first long base; the hypothesis `l <= c` of `DD` is used);
* `control_h_one`: `h = 1` (`k = 3`, `gamma = 2 pi/3 > pi/2`) is excluded: `cos gamma < 0` there, so `DD` needs `2 <= h`.
-/

namespace Erdos634.Draft.Wk63

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk61 Real FanDat

theorem ddWitness : DD 2 (2 * Real.pi / 5) 1 1 :=
  ⟨le_rfl, by push_cast; ring, one_pos, le_rfl⟩

theorem D_loop_witness : ∃ (P : SimpleLoop 7) (u O : Plane), ‖u‖ = 1 ∧
    P.v = fun j : Fin 7 => fpt O u (vD 2 1 1 (2 * Real.pi / 5) j.val).1 (vD 2 1 1 (2 * Real.pi / 5) j.val).2 := by
  have hu : ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : Plane)‖ = 1 := by simp
  obtain ⟨P, hP⟩ := D_loop ddWitness hu 0
  exact ⟨P, _, 0, hu, hP⟩

theorem control_rho_ge_one {c l γ : ℝ} (hb : 0 < c + 2 * l * Real.cos γ) (hc : c + 2 * l * Real.cos γ ≤ l) : 1 ≤ rho c l γ := by
  unfold rho bb
  rw [le_div_iff₀ hb]; linarith

theorem control_h_one : Real.cos (2 * Real.pi / 3) < 0 := by
  have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num

end Erdos634.Draft.Wk63
