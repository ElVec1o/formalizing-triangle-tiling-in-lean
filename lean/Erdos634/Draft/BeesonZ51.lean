import Mathlib
import Erdos634.Draft.BeesonMap19c
import Erdos634.Draft.BeesonCol6Phi

/-!
# Beeson-Zhang (arXiv 2604.01314v1), Lemma 5.1: the gluing step (edge directions of two tiles glued along their c-edges)

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, Lemma 5.1 and Lemma 4.1), Laczkovich (DCG 48 (2012), the invariant Phi),
Beeson-Rosu, Paliy, Zhang.  Formalization debt, not progress on the /goal outcomes.

`BeesonMap19c.phi_parallelogram`/`phi_kite` took the four edge directions of the glued quadrilateral as given.  Here they are DERIVED
from the tile: a counterclockwise tile `(a,b,c)` with angles `(alpha, beta, gamma = 2 pi/3)`, `alpha + beta = pi/3`, and its c-edge
direction `psi`, has ccw edge directions (orientation `true`, edges c, a, b) `psi, psi + pi - beta, psi + pi + alpha`, and (orientation
`false`, the mirror image, edges c, b, a) `psi, psi + pi - alpha, psi + pi + beta` (each turn is `pi` minus the interior angle between the
two edges; the total turn is `2 pi`).  `tile_pair_zero`: two tiles of ANY two orientations whose c-edges are antiparallel (the ccw
c-edge directions are `psi` and `psi + pi`, which is what "interiors on opposite sides of a common c-line" means) have
`Phi(T1) + Phi(T2) = 0`, with `Phi = fAlpha` and `Phi(tile)` the sum over its three directed edges.  Same orientation = parallelogram,
opposite orientation = kite.  With `Draft/BeesonZ41` (Lemma 4.1 pairing) this is the full local content of Lemma 5.1.
NOT here: that the ccw edge directions of a tile of a tiling are these (the tile-to-direction bookkeeping of `CongruentDissection`).
-/

namespace Erdos634.Draft.BeesonZ51

open Erdos634.Draft.BeesonMap19c Erdos634.Geometry

/-- `Phi` of a ccw tile of orientation `o` whose c-edge has direction `psi`; `beta = pi/3 - alpha` is inlined. -/
noncomputable def tilePhi (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (a b c : ℝ) (o : Bool) (ψ : Real.Angle) : ℝ :=
  c * (fAlpha α hα).val ψ +
    if o then a * (fAlpha α hα).val (ψ + ((2 * Real.pi / 3 + α : ℝ) : Real.Angle))
              + b * (fAlpha α hα).val (ψ + ((Real.pi + α : ℝ) : Real.Angle))
    else b * (fAlpha α hα).val (ψ + ((Real.pi - α : ℝ) : Real.Angle))
              + a * (fAlpha α hα).val (ψ + ((4 * Real.pi / 3 - α : ℝ) : Real.Angle))

/-- **Beeson-Zhang Lemma 5.1, derived from the gluing**: two tiles with antiparallel c-edges contribute `0` to `Phi`. -/
theorem tile_pair_zero (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (a b c : ℝ) (o₁ o₂ : Bool) (θ : Real.Angle) :
    tilePhi α hα a b c o₁ θ + tilePhi α hα a b c o₂ (θ + ((Real.pi : ℝ) : Real.Angle)) = 0 := by
  have H : ∀ (x : ℝ) (j k : ℤ), x + Real.pi = (j : ℝ) * (Real.pi / 3) + (k : ℝ) * α →
      (fAlpha α hα).val (θ + ((Real.pi : ℝ) : Real.Angle) + ((x : ℝ) : Real.Angle))
        = (if (j : ZMod 2) = 0 then 1 else -1) * (fAlpha α hα).val θ := by
    intro x j k hx
    have : θ + ((Real.pi : ℝ) : Real.Angle) + ((x : ℝ) : Real.Angle) = θ + ((x + Real.pi : ℝ) : Real.Angle) := by
      simp only [Real.Angle.coe_add]; abel
    rw [this]; exact phi_shift α hα θ j k _ hx
  have e1 : ((1 : ℤ) : ZMod 2) ≠ 0 := by decide
  have e0 : ((0 : ℤ) : ZMod 2) = 0 := by decide
  have G : ∀ (x : ℝ) (j k : ℤ), x = (j : ℝ) * (Real.pi / 3) + (k : ℝ) * α →
      (fAlpha α hα).val (θ + ((x : ℝ) : Real.Angle)) = (if (j : ZMod 2) = 0 then 1 else -1) * (fAlpha α hα).val θ :=
    fun x j k hx => phi_shift α hα θ j k x hx
  have hc := G Real.pi 3 0 (by push_cast; ring)
  have g1 := G (2 * Real.pi / 3 + α) 2 1 (by push_cast; ring)
  have g2 := G (Real.pi + α) 3 1 (by push_cast; ring)
  have g3 := G (Real.pi - α) 3 (-1) (by push_cast; ring)
  have g4 := G (4 * Real.pi / 3 - α) 4 (-1) (by push_cast; ring)
  have h1 := H (2 * Real.pi / 3 + α) 5 1 (by push_cast; ring)
  have h2 := H (Real.pi + α) 6 1 (by push_cast; ring)
  have h3 := H (Real.pi - α) 6 (-1) (by push_cast; ring)
  have h4 := H (4 * Real.pi / 3 - α) 7 (-1) (by push_cast; ring)
  have d3 : (((3 : ℤ)) : ZMod 2) ≠ 0 := by decide
  have d2 : (((2 : ℤ)) : ZMod 2) = 0 := by decide
  have d4 : (((4 : ℤ)) : ZMod 2) = 0 := by decide
  have d5 : (((5 : ℤ)) : ZMod 2) ≠ 0 := by decide
  have d6 : (((6 : ℤ)) : ZMod 2) = 0 := by decide
  have d7 : (((7 : ℤ)) : ZMod 2) ≠ 0 := by decide
  rw [if_neg d3] at hc g2 g3
  rw [if_pos d2] at g1
  rw [if_pos d4] at g4
  rw [if_neg d5] at h1
  rw [if_pos d6] at h2 h3
  rw [if_neg d7] at h4
  cases o₁ <;> cases o₂ <;> simp only [tilePhi, if_true, Bool.false_eq_true, if_false, g1, g2, g3, g4, h1, h2, h3, h4, hc] <;> ring_nf

/-- witness: `alpha = 1` satisfies the irrationality hypothesis, and all four orientation pairs occur. -/
theorem wit : (¬ ∃ r : ℚ, (1 : ℝ) = (r : ℝ) * Real.pi) ∧
    ∀ o₁ o₂ : Bool, tilePhi 1 (Erdos634.BeesonCol6.phi_wit).1 2 3 1 o₁ 0 + tilePhi 1 (Erdos634.BeesonCol6.phi_wit).1 2 3 1 o₂
      (0 + ((Real.pi : ℝ) : Real.Angle)) = 0 :=
  ⟨(Erdos634.BeesonCol6.phi_wit).1, fun o₁ o₂ => tile_pair_zero 1 _ 2 3 1 o₁ o₂ 0⟩

#print axioms tile_pair_zero
#print axioms wit
end Erdos634.Draft.BeesonZ51
