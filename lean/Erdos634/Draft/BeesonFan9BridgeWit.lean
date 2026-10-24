import Erdos634.Draft.BeesonFan9Bridge
import Erdos634.R143TilingBridge

/-!
# FAN9 witness for `side_counts`: the hypotheses (`0 < N`, `a < b < c` for the model) hold on a real `CongruentDissection`

NOTE, UNAUDITED.  Credit: Beeson-Rosu, Zhang, Laczkovich, Paliy.  The kernel-checked 143-tiling of `(39,49,55)` by `(3,5,7)`
(model squared sides `1764, 4900, 9604`, i.e. `42, 70, 98`), model vertices relabelled by `k + 2` so that `d12 = 42 < d02 = 70 < d01 = 98`.
-/

open Erdos634.Geometry

namespace Erdos634.Draft.BeesonFan9

theorem side_counts_hyps_witness :
    ∃ D : CongruentDissection 143, 0 < (143 : ℕ) ∧
      dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2) ∧
      dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1) := by
  obtain ⟨D, -, -, -, m1, m2, m3⟩ := Erdos634.R143TilingBridge.r143_dissection_shape
  rw [dist_comm (D.model.pts 1) (D.model.pts 2)] at m2
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 < y ^ 2 → x < y := fun x y hx hy h => by
    by_contra hc; push_neg at hc
    have := pow_le_pow_left₀ hy hc 2
    linarith
  have e1 : (1 + 2 : Fin 3) = 0 := by decide
  have e2 : (2 + 2 : Fin 3) = 1 := by decide
  have e3 : (0 + 2 : Fin 3) = 2 := by decide
  refine ⟨D.relabelModel (Equiv.addRight (2 : Fin 3)), by norm_num, ?_, ?_⟩
  · show dist (D.model.pts (1 + 2)) (D.model.pts (2 + 2)) < dist (D.model.pts (0 + 2)) (D.model.pts (2 + 2))
    rw [e1, e2, e3]
    exact key _ _ dist_nonneg dist_nonneg (by rw [m1, m2]; norm_num)
  · show dist (D.model.pts (0 + 2)) (D.model.pts (2 + 2)) < dist (D.model.pts (0 + 2)) (D.model.pts (1 + 2))
    rw [e1, e2, e3]
    exact key _ _ dist_nonneg dist_nonneg (by rw [m2, m3]; norm_num)

#print axioms side_counts_hyps_witness

end Erdos634.Draft.BeesonFan9
