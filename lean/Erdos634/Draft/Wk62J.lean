import Erdos634.Draft.Wk62I

/-!
# Wk62J: DCG 19 Theorem 3, Case I: `shoe A' = shoe A - shoe C` for the placed fan, and the scaling `shoe C = s^2 shoe C_1` (atom T3-3d, part 2)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case I.
* `shoe_fan_surgery`: the four base points `v_{n-1} = O + d u`, `W 0 = Q`, `W (k+1) = P_2`, `v_0 = O - d u` lie on the line `O + x u`, so the collinear bracket of `shoe_extL` vanishes.
* `AA c l gamma k`: shoelace sum of the fan in frame coordinates; `shoe_CL`: `shoe (CL h hu O).v = AA c l gamma k` for every frame `(O, u)`; `AA_scale`: `AA (s c) (s l) gamma k = s^2 AA c l gamma k`.
-/

namespace Erdos634.Draft.Wk62

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk50 Erdos634.Draft.Wk51 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk25Shoe (shoe cc)
open Erdos634.Draft.Wk61 Real FanDat

section
variable {n : ℕ} [NeZero n] {k : ℕ} {γ l c : ℝ}

theorem shoe_fan_surgery (P : SimpleLoop n) (hn3 : 3 ≤ n) (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) {d : ℝ}
    (hv0 : vNP P n = fpt O u (-d) 0) (hvn : vNP P (n - 1) = fpt O u d 0)
    (g : Fin (n + k + 2) → Plane) (hg : ∀ j : Fin (n + k + 2), g j = extVL P (chainW h hu O) j.val) :
    shoe g = shoe P.v - shoe (CL h hu O).v := by
  have hW0 : chainW h hu O 0 = fpt O u (rho c l γ ^ k * bb c l γ) 0 := by
    rw [chain_pt h hu O (by omega), Nat.sub_zero, vx_last, vy_last, neg_neg]
  have hWl : chainW h hu O (k + 1) = fpt O u (-bb c l γ) 0 := by
    rw [chain_pt h hu O le_rfl, Nat.sub_self, vx_zero, vy_zero]
  have := shoe_extL hn3 P (M := k) (chainW h hu O) g hg (CL h hu O).v (fun i => CL_v h hu O i)
  rw [this, ← vNP_n0, hv0, hvn, hW0, hWl]
  simp only [cc_line]
  ring

end

/-- the shoelace sum of the fan polygon in frame coordinates (`x_i = -vx i`, `y_i = vy i`) -/
noncomputable def AA (c l γ : ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin (k + 2), ((vy c l γ k i.val - vy c l γ k 0) * ((-vx c l γ k (i + 1 : Fin (k + 2)).val) - (-vx c l γ k 0)) -
    ((-vx c l γ k i.val) - (-vx c l γ k 0)) * (vy c l γ k (i + 1 : Fin (k + 2)).val - vy c l γ k 0))

section
variable {k : ℕ} {γ l c : ℝ}

theorem shoe_CL (h : FanDat k γ l c) {u : Plane} (hu : ‖u‖ = 1) (O : Plane) : shoe (CL h hu O).v = AA c l γ k := by
  rw [Erdos634.Draft.Wk45A.shoe_fan]
  unfold AA
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have e : (CL h hu O).v = (fanC h hu O).v := rfl
  rw [e, fanC_v, fanC_v, fanC_v, oriP_fpt O u hu]
  simp

theorem AA_scale (c l γ : ℝ) {s : ℝ} (hs : 0 < s) (k : ℕ) : AA (s * c) (s * l) γ k = s ^ 2 * AA c l γ k := by
  unfold AA
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [vx_scale c l γ hs, vy_scale c l γ hs]
  ring

end

end Erdos634.Draft.Wk62
