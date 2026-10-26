import Mathlib
import Erdos634.Draft.BRPFOwn4b
import Erdos634.Draft.BRPFW4L34d1

/-!
# BRPFOwn4c: the vertex figures of the isosceles-beta triangle: no gamma at any vertex, no alpha at a beta corner  (NOTE/UNAUDITED)
Credit: Michael Beeson and Rosu (Lemmas 23, 24), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
`corner_cards`: at a vertex of the target with corner angle `c0 < pi` the local angles of the tiles are `alpha`, `beta`, `gamma` or `0`, and their counts `p, q, r` satisfy `p alpha + q beta + r gamma = c0`.
`no_gamma_vertices`: for a dissection of `(k^3, k^3, m (3k^2 - m^2))` by the tile `(km, k^2 - m^2, k^2)` no tile has its gamma angle at a vertex of the target (printed Lemma 24 for this shape).
`iso_no_alpha_base`: at a base corner (angle beta) no tile has its alpha angle (used for the vacuous end hypotheses).
-/

open scoped Classical
open Erdos634.Geometry

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

theorem corner_cards (D : CongruentDissection N) {α β γ : ℝ} (hγ : γ = 2 * α + β)
    (hα : 0 < α) (hβ : 0 < β) (hrel : 3 * α + 2 * β = Real.pi) (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hmodel : ∀ (i : Fin N) (j : Fin 3),
      cornerAngle ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2)) ∈ ({α, β, γ} : Finset ℝ))
    (k : Fin 3) (hc0 : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) < Real.pi) :
    ∃ p q r : ℕ, (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ = cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) ∧
      (∀ i, (D.tile i).localAngle (D.target.pts k) = α → 1 ≤ p) ∧
      (∀ i, (D.tile i).localAngle (D.target.pts k) = β → 1 ≤ q) ∧
      (∀ i, (D.tile i).localAngle (D.target.pts k) = γ → 1 ≤ r) := by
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
    ({j | (D.tile j).localAngle (D.target.pts k) = γ} : Finset (Fin N)).card, by linarith [hsum], ?_, ?_, ?_⟩
  · intro i hi; exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  · intro i hi; exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  · intro i hi; exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩


theorem gammaT_gen (m k : ℕ) : gammaT m k = 2 * alphaT m k + betaT m k := by
  have := rel_gen m k
  unfold gammaT; linarith

/-- **The vertex figures of the isosceles-beta triangle** (printed Lemmas 23, 24 for this shape): no tile has its gamma angle at a vertex of the target, and no tile has its alpha angle
at a base corner (the corners `tau 0`, `tau 1` of angle beta). -/
theorem iso_vertex_facts (D₀ : CongruentDissection N) (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (hT : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.target ((k : ℝ) ^ 3) ((k : ℝ) ^ 3) ((m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2))) :
    (∀ t (i : Fin 3), (D₀.tile t).pts i ∈ Set.range D₀.target.pts → (D₀.tile t).localAngle ((D₀.tile t).pts i) ≠ gammaT m k) ∧
    ∃ τ : Equiv.Perm (Fin 3), D₀.target.angleAt (τ 0) = betaT m k ∧ D₀.target.angleAt (τ 1) = betaT m k ∧
      D₀.target.angleAt (τ 2) = 3 * alphaT m k ∧
      (∀ i, (D₀.tile i).localAngle (D₀.target.pts (τ 0)) ≠ alphaT m k) ∧
      (∀ i, (D₀.tile i).localAngle (D₀.target.pts (τ 1)) ≠ alphaT m k) ∧
      dist (D₀.target.pts (τ 1)) (D₀.target.pts (τ 2)) = (k : ℝ) ^ 3 ∧ dist (D₀.target.pts (τ 2)) (D₀.target.pts (τ 0)) = (k : ℝ) ^ 3 ∧
      dist (D₀.target.pts (τ 0)) (D₀.target.pts (τ 1)) = (m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
  obtain ⟨τ, B0, B1, B2, d1, d2, d3⟩ := iso_angles D₀.target m k hm hmk hT
  have hα := alphaT_pos_gen m k hm hmk
  have hβ := betaT_pos_gen m k hm hmk
  have hrel := rel_gen m k
  have hirr := alphaT_irr m k hm hmk
  have hγ := gammaT_gen m k
  have hmodel := hmodel_gen D₀ m k hm hmk hMod
  have hpi := Real.pi_pos
  have cc := fun v (hv : D₀.target.angleAt v < Real.pi) => corner_cards D₀ (α := alphaT m k) (β := betaT m k) (γ := 2 * alphaT m k + betaT m k)
    rfl hα hβ hrel hirr hmodel v hv
  -- the three vertices
  have F0 : ∀ i, (D₀.tile i).localAngle (D₀.target.pts (τ 0)) ≠ alphaT m k ∧ (D₀.tile i).localAngle (D₀.target.pts (τ 0)) ≠ 2 * alphaT m k + betaT m k := by
    obtain ⟨p, q, r, hs, hA, hB, hG⟩ := cc (τ 0) (by rw [B0]; linarith)
    have hs' : (p : ℝ) * alphaT m k + (q : ℝ) * betaT m k + (r : ℝ) * (2 * alphaT m k + betaT m k) = ((0 : ℤ) : ℝ) * alphaT m k + ((1 : ℤ) : ℝ) * betaT m k := by
      push_cast; have h := hs; change _ = D₀.target.angleAt (τ 0) at h; rw [B0] at h; linarith
    obtain ⟨e1, e2⟩ := Erdos634.Geometry.vertex_multiplicities hrel hirr p q r 0 1 hs'
    intro i
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hA i h; omega
    · have := hG i h; omega
  have F1 : ∀ i, (D₀.tile i).localAngle (D₀.target.pts (τ 1)) ≠ alphaT m k ∧ (D₀.tile i).localAngle (D₀.target.pts (τ 1)) ≠ 2 * alphaT m k + betaT m k := by
    obtain ⟨p, q, r, hs, hA, hB, hG⟩ := cc (τ 1) (by rw [B1]; linarith)
    have hs' : (p : ℝ) * alphaT m k + (q : ℝ) * betaT m k + (r : ℝ) * (2 * alphaT m k + betaT m k) = ((0 : ℤ) : ℝ) * alphaT m k + ((1 : ℤ) : ℝ) * betaT m k := by
      push_cast; have h := hs; change _ = D₀.target.angleAt (τ 1) at h; rw [B1] at h; linarith
    obtain ⟨e1, e2⟩ := Erdos634.Geometry.vertex_multiplicities hrel hirr p q r 0 1 hs'
    intro i
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := hA i h; omega
    · have := hG i h; omega
  have F2 : ∀ i, (D₀.tile i).localAngle (D₀.target.pts (τ 2)) ≠ 2 * alphaT m k + betaT m k := by
    obtain ⟨p, q, r, hs, hA, hB, hG⟩ := cc (τ 2) (by rw [B2]; linarith)
    have hs' : (p : ℝ) * alphaT m k + (q : ℝ) * betaT m k + (r : ℝ) * (2 * alphaT m k + betaT m k) = ((3 : ℤ) : ℝ) * alphaT m k + ((0 : ℤ) : ℝ) * betaT m k := by
      push_cast; have h := hs; change _ = D₀.target.angleAt (τ 2) at h; rw [B2] at h; linarith
    obtain ⟨e1, e2⟩ := Erdos634.Geometry.vertex_multiplicities hrel hirr p q r 3 0 hs'
    intro i h
    have := hG i h; omega
  refine ⟨?_, τ, B0, B1, B2, fun i => (F0 i).1, fun i => (F1 i).1, d1, d2, d3⟩
  intro t i hmem
  obtain ⟨v, hv⟩ := hmem
  obtain ⟨l, rfl⟩ : ∃ l : Fin 3, τ l = v := ⟨τ.symm v, by simp⟩
  rw [← hv, hγ]
  fin_cases l
  · exact (F0 t).2
  · exact (F1 t).2
  · exact F2 t

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.corner_cards
#print axioms Erdos634.Draft.BRPFW4.iso_vertex_facts
