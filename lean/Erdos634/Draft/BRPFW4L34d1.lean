import Mathlib
import Erdos634.Draft.BRPFW4L34c9
import Erdos634.VertexFigureReal
import Erdos634.GammaTrapLt

/-!
Credit: Michael Beeson and Rosu (Section 11/12: the corners of a `(beta, beta, 3 alpha)` target are single beta tiles), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, Lemma 34 witnesses d1: no tile with its alpha angle at a corner of target angle beta  (NOTE/UNAUDITED)
`no_alpha_at_beta_corner`: if the target angle at `k` is `beta` (tile angles `alpha, beta, gamma = 2 alpha + beta`, `3 alpha + 2 beta = pi`, `alpha/pi` irrational) no tile has local angle `alpha` at that corner
(the corner is covered by exactly one tile with its beta angle: `VertexFigureReal.base_corner_figure` on the counts).  Used to make the printed end hypotheses of Lemma 34 hold (vacuously) at a beta corner.
-/

open scoped Classical
open Erdos634.Geometry

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

theorem no_alpha_at_beta_corner (D : CongruentDissection N) {α β γ : ℝ} (hγ : γ = 2 * α + β)
    (hrel : 3 * α + 2 * β = Real.pi) (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hα : 0 < α) (hβ : 0 < β)
    (hmodel : ∀ (i : Fin N) (j : Fin 3),
      cornerAngle ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2)) ∈ ({α, β, γ} : Finset ℝ))
    (k : Fin 3) (hk : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) = β)
    (i : Fin N) : (D.tile i).localAngle (D.target.pts k) ≠ α := by
  intro hiα
  have hpi := Real.pi_pos
  have hβlt : β < Real.pi := by linarith
  have hle : ∀ j, (D.tile j).localAngle (D.target.pts k) ≤ β := by
    intro j
    have := Erdos634.Geometry.Dissection.localAngle_le_corner D.toDissection j k
    rw [hk] at this; exact this
  have hvals : ∀ j, (D.tile j).localAngle (D.target.pts k) ∈ ({α, β, γ, 0} : Finset ℝ) := by
    intro j
    rcases Erdos634.PinPlumbing.localAngle_cases (D.tile j) (D.target.pts k) with ⟨l, -, hval⟩ | h2 | h3 | h0
    · have := hmodel j l
      rw [hval]
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      tauto
    · exfalso; have := hle j; rw [h2] at this; linarith
    · exfalso; have := hle j; rw [h3] at this; linarith
    · simp [h0]
  have hsum : ∑ j, (D.tile j).localAngle (D.target.pts k) = β := by
    rw [← hk]; exact Erdos634.VertexFigureReal.corner_angle_sum D.toDissection k
  have hαβ : α ≠ β := by
    intro h
    have : (5 : ℝ) * α + (-1 : ℤ) * Real.pi = 0 := by push_cast; linarith
    have h5 := Erdos634.Geometry.angle_indep hirr 5 (-1) (by exact_mod_cast this)
    omega
  have hαγ : α ≠ γ := by rw [hγ]; intro h; linarith
  have hβγ : β ≠ γ := by rw [hγ]; intro h; linarith
  have hγ0 : γ ≠ 0 := by rw [hγ]; intro h; linarith
  rw [Erdos634.VertexFigureReal.sum_by_value ({α, β, γ, 0} : Finset ℝ) _ hvals] at hsum
  rw [show ({α, β, γ, 0} : Finset ℝ) = insert α (insert β (insert γ {0})) from rfl] at hsum
  rw [Finset.sum_insert (by simp [hαβ, hαγ, hα.ne']), Finset.sum_insert (by simp [hβγ, hβ.ne']),
    Finset.sum_insert (by simp [hγ0]), Finset.sum_singleton] at hsum
  have hp : 1 ≤ ({j | (D.tile j).localAngle (D.target.pts k) = α} : Finset (Fin N)).card :=
    Finset.card_pos.mpr ⟨i, by simp [hiα]⟩
  have := Erdos634.VertexFigureReal.base_corner_figure hγ hrel hirr
    ({j | (D.tile j).localAngle (D.target.pts k) = α} : Finset (Fin N)).card
    ({j | (D.tile j).localAngle (D.target.pts k) = β} : Finset (Fin N)).card
    ({j | (D.tile j).localAngle (D.target.pts k) = γ} : Finset (Fin N)).card (by linarith [hsum])
  omega

end Erdos634.Draft.BRPFW4
