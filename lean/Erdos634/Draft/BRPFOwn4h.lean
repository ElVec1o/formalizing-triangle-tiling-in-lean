import Mathlib
import Erdos634.Draft.BRPFOwn4g
import Erdos634.Draft.BRPFOwn4c

/-!
# BRPFOwn4h: the vertex-figure counts at a corner of the target equal the tile cardinalities  (NOTE/UNAUDITED)
Credit: Michael Beeson and Rosu (arXiv 2607.23453 v3, Lemmas 23, 24), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
`corner_cards_eq`: at a vertex of the target with corner angle `c0 < pi`, every tile has local angle `alpha`, `beta`, `gamma` or `0` there, and the multiplicities `p`, `q`, `r` with
`p alpha + q beta + r gamma = c0` equal the cardinalities of the sets of tiles with local angle `alpha`, `beta`, `gamma` at that vertex (used by `BRPFOwn4k.unique_beta_tile`).
-/

open scoped Classical
open Erdos634.Geometry

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

theorem corner_cards_eq (D : CongruentDissection N) {α β γ : ℝ} (hγ : γ = 2 * α + β)
    (hα : 0 < α) (hβ : 0 < β) (hrel : 3 * α + 2 * β = Real.pi) (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hmodel : ∀ (i : Fin N) (j : Fin 3),
      cornerAngle ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2)) ∈ ({α, β, γ} : Finset ℝ))
    (k : Fin 3) (hc0 : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) < Real.pi) :
    ∃ p q r : ℕ, (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ = cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) ∧
      p = ({j | (D.tile j).localAngle (D.target.pts k) = α} : Finset (Fin N)).card ∧
      q = ({j | (D.tile j).localAngle (D.target.pts k) = β} : Finset (Fin N)).card ∧
      r = ({j | (D.tile j).localAngle (D.target.pts k) = γ} : Finset (Fin N)).card ∧
      (∀ i, (D.tile i).localAngle (D.target.pts k) = α ∨ (D.tile i).localAngle (D.target.pts k) = β ∨
        (D.tile i).localAngle (D.target.pts k) = γ ∨ (D.tile i).localAngle (D.target.pts k) = 0) := by
  set c0 := cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) with hc0def
  have hpi := Real.pi_pos
  have hle : ∀ j, (D.tile j).localAngle (D.target.pts k) ≤ c0 := fun j =>
    Erdos634.Geometry.Dissection.localAngle_le_corner D.toDissection j k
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
  have hsum : ∑ j, (D.tile j).localAngle (D.target.pts k) = c0 :=
    Erdos634.VertexFigureReal.corner_angle_sum D.toDissection k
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
  refine ⟨({j | (D.tile j).localAngle (D.target.pts k) = α} : Finset (Fin N)).card,
    ({j | (D.tile j).localAngle (D.target.pts k) = β} : Finset (Fin N)).card,
    ({j | (D.tile j).localAngle (D.target.pts k) = γ} : Finset (Fin N)).card, by linarith [hsum], rfl, rfl, rfl, ?_⟩
  intro i
  have := hvals i
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  tauto

end Erdos634.Draft.BRPFW4
