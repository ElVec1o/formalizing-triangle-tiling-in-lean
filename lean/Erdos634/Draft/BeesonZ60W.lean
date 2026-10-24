import Mathlib
import Erdos634.Draft.BeesonZ60C
import Erdos634.R143TilingBridge

/-!
# Beeson-Zhang bridge (3), witness: the hypotheses of `tile_phi_real` hold on the kernel-checked 143-tiling of `(39,49,55)` by `(3,5,7)`

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, Lemma 5.1), Beeson-Rosu, Laczkovich (DCG 48 (2012)), Paliy, Zhang.
Model squared sides `1764, 4900, 9604` (sides `42, 70, 98 = 14 * (3, 5, 7)`).  Labelling `x = pts 2`, `y = pts 0`, `z = pts 1`
(`sigma = addRight 2`): `|xy| = 98 = c`, `|yz| = 42 = a`, `|zx| = 70 = b`; `cos alpha = 13/14`, `cos gamma = -1/2`.
`alpha` is an irrational multiple of `pi` by Niven's theorem (Mathlib `niven_angle_eq`), so ALL hypotheses of `tile_phi_real`
(including the irrationality of `alpha`) are satisfied on a real `CongruentDissection`.
-/

namespace Erdos634.Draft.BeesonZ60

open Erdos634.Geometry Erdos634.Draft.BeesonZ51

theorem tile_phi_real_witness_143 :
    ∃ (D : CongruentDissection 143) (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi),
      ∀ i : Fin 143, ∃ (o : Bool) (ψ : Real.Angle),
        cPhi (fAlpha α hα).val ((D.tile i).pts 0) ((D.tile i).pts 1) ((D.tile i).pts 2) = tilePhi α hα 42 70 98 o ψ := by
  obtain ⟨D, -, -, -, m1, m2, m3⟩ := Erdos634.R143TilingBridge.r143_dissection_shape
  set P0 := D.model.pts 0; set P1 := D.model.pts 1; set P2 := D.model.pts 2
  have d01 : dist P0 P1 = 42 := by
    have := dist_nonneg (x := P0) (y := P1)
    nlinarith [sq_nonneg (dist P0 P1 - 42), sq_nonneg (dist P0 P1 + 42)]
  have d12 : dist P1 P2 = 70 := by
    have := dist_nonneg (x := P1) (y := P2)
    nlinarith [sq_nonneg (dist P1 P2 - 70), sq_nonneg (dist P1 P2 + 70)]
  have d20 : dist P2 P0 = 98 := by
    have := dist_nonneg (x := P2) (y := P0)
    nlinarith [sq_nonneg (dist P2 P0 - 98), sq_nonneg (dist P2 P0 + 98)]
  have d02 : dist P0 P2 = 98 := by rw [dist_comm]; exact d20
  have d21 : dist P2 P1 = 70 := by rw [dist_comm]; exact d12
  -- cos alpha = 13/14 where alpha = angle P0 P2 P1
  have lc1 := EuclideanGeometry.law_cos P0 P2 P1
  rw [d01, d02, d12] at lc1
  have cosα : Real.cos (EuclideanGeometry.angle P0 P2 P1) = 13 / 14 := by linarith
  have lc2 := EuclideanGeometry.law_cos P0 P1 P2
  rw [d02, d01, d21] at lc2
  have cosγ : Real.cos (EuclideanGeometry.angle P0 P1 P2) = -1 / 2 := by linarith
  have hγ : EuclideanGeometry.angle P0 P1 P2 = Real.pi * (2 / 3) := by
    have h23 : Real.cos (Real.pi * (2 / 3)) = -1 / 2 := by
      have := Real.cos_pi_sub (Real.pi / 3)
      rw [Real.cos_pi_div_three] at this
      rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring, this]; norm_num
    apply Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    rw [cosγ, h23]
  set α := EuclideanGeometry.angle P0 P2 P1 with hαdef
  have hne : P0 ≠ P2 := by intro h; rw [h, dist_self] at d02; norm_num at d02
  have hsum := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (p₁ := P2) (p₂ := P0) P1 hne
  have hcomm : EuclideanGeometry.angle P1 P2 P0 = α := EuclideanGeometry.angle_comm _ _ _
  have hβ : EuclideanGeometry.angle P2 P0 P1 = Real.pi / 3 - α := by
    rw [hγ, hcomm] at hsum; linarith
  have hαirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi := by
    rintro ⟨r, hr⟩
    have h := niven_angle_eq (θ := α) ⟨r, hr⟩ ⟨13 / 14, by rw [cosα]; norm_num⟩
      ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    have c3 : Real.cos (Real.pi * (2 / 3)) = -1 / 2 := by
      have := Real.cos_pi_sub (Real.pi / 3)
      rw [Real.cos_pi_div_three] at this
      rw [show Real.pi * (2 / 3) = Real.pi - Real.pi / 3 by ring, this]; norm_num
    rcases h with h | h | h | h | h <;> rw [h] at cosα <;>
      simp [Real.cos_pi_div_three, Real.cos_pi_div_two, c3] at cosα <;> norm_num at cosα
  have e1 : (1 + 2 : Fin 3) = 0 := by decide
  have e2 : (2 + 2 : Fin 3) = 1 := by decide
  have e3 : (0 + 2 : Fin 3) = 2 := by decide
  refine ⟨D, α, hαirr, fun i => ?_⟩
  refine tile_phi_real D i α hαirr 42 70 98 (Equiv.addRight (2 : Fin 3)) ?_ ?_ ?_ ?_ ?_
  · show EuclideanGeometry.angle (D.model.pts (1 + 2)) (D.model.pts (0 + 2)) (D.model.pts (2 + 2)) = α
    rw [e1, e2, e3]
  · show EuclideanGeometry.angle (D.model.pts (0 + 2)) (D.model.pts (1 + 2)) (D.model.pts (2 + 2)) = Real.pi / 3 - α
    rw [e1, e2, e3]; exact hβ
  · show dist (D.model.pts (0 + 2)) (D.model.pts (1 + 2)) = 98
    rw [e1, e3]; exact d20
  · show dist (D.model.pts (1 + 2)) (D.model.pts (2 + 2)) = 42
    rw [e1, e2]; exact d01
  · show dist (D.model.pts (2 + 2)) (D.model.pts (0 + 2)) = 70
    rw [e2, e3]; exact d12

#print axioms tile_phi_real_witness_143

end Erdos634.Draft.BeesonZ60
