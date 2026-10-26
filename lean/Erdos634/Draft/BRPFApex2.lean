import Mathlib
import Erdos634.Draft.BRPFApex1

/-!
# BRPFApex2: exactly three tiles show alpha at the apex of the isosceles-beta triangle, all others show 0  (NOTE/UNAUDITED)
Credit: Michael Beeson and Rosu (Theorem 37 proof, "By Lemma 23, there are three tiles at vertex B, each with angle alpha at B"), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
-/

open scoped Classical
open Erdos634.Geometry

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

theorem apex_tiles (D : CongruentDissection N) (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (v : Fin 3) (hv : D.target.angleAt v = 3 * alphaT m k) :
    ∃ t1 t2 t3 : Fin N, t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 ∧
      (D.tile t1).localAngle (D.target.pts v) = alphaT m k ∧ (D.tile t2).localAngle (D.target.pts v) = alphaT m k ∧
      (D.tile t3).localAngle (D.target.pts v) = alphaT m k ∧
      ∀ i, i ≠ t1 → i ≠ t2 → i ≠ t3 → (D.tile i).localAngle (D.target.pts v) = 0 := by
  have hα := alphaT_pos_gen m k hm hmk
  have hβ := betaT_pos_gen m k hm hmk
  have hrel := rel_gen m k
  have hirr := alphaT_irr m k hm hmk
  have hγ := gammaT_gen m k
  have hmodel := hmodel_gen D m k hm hmk hMod
  have hpi := Real.pi_pos
  set α := alphaT m k with hαd
  set β := betaT m k with hβd
  set γ := 2 * alphaT m k + betaT m k with hγd
  have hc0 : D.target.angleAt v < Real.pi := by rw [hv]; linarith
  set c0 := cornerAngle (D.target.pts (v + 1)) (D.target.pts v) (D.target.pts (v + 2)) with hc0def
  have hc0v : c0 = 3 * α := hv
  have hle : ∀ j, (D.tile j).localAngle (D.target.pts v) ≤ c0 := fun j =>
    Erdos634.Geometry.Dissection.localAngle_le_corner D.toDissection j v
  have hvals : ∀ j, (D.tile j).localAngle (D.target.pts v) ∈ ({α, β, γ, 0} : Finset ℝ) := by
    intro j
    rcases Erdos634.PinPlumbing.localAngle_cases (D.tile j) (D.target.pts v) with ⟨l, -, hval⟩ | h2 | h3 | h0
    · have := hmodel j l
      rw [hval]
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      tauto
    · exfalso; have := hle j; rw [h2] at this; linarith
    · exfalso; have := hle j; rw [h3] at this; linarith
    · simp [h0]
  have hsum : ∑ j, (D.tile j).localAngle (D.target.pts v) = c0 :=
    Erdos634.VertexFigureReal.corner_angle_sum D.toDissection v
  have hαβ : α ≠ β := by
    intro h
    have : (5 : ℝ) * α + (-1 : ℤ) * Real.pi = 0 := by push_cast; linarith
    have h5 := Erdos634.Geometry.angle_indep hirr 5 (-1) (by exact_mod_cast this)
    omega
  have hαγ : α ≠ γ := by rw [hγd]; intro h; linarith
  have hβγ : β ≠ γ := by rw [hγd]; intro h; linarith
  have hγ0 : γ ≠ 0 := by rw [hγd]; intro h; linarith
  rw [Erdos634.VertexFigureReal.sum_by_value ({α, β, γ, 0} : Finset ℝ) _ hvals] at hsum
  rw [show ({α, β, γ, 0} : Finset ℝ) = insert α (insert β (insert γ {0})) from rfl] at hsum
  rw [Finset.sum_insert (by simp [hαβ, hαγ, hα.ne']), Finset.sum_insert (by simp [hβγ, hβ.ne']),
    Finset.sum_insert (by simp [hγ0]), Finset.sum_singleton] at hsum
  set p := ({j | (D.tile j).localAngle (D.target.pts v) = α} : Finset (Fin N)).card with hp
  set q := ({j | (D.tile j).localAngle (D.target.pts v) = β} : Finset (Fin N)).card with hq
  set r := ({j | (D.tile j).localAngle (D.target.pts v) = γ} : Finset (Fin N)).card with hr
  have hs' : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * (2 * alphaT m k + betaT m k) =
      ((3 : ℤ) : ℝ) * α + ((0 : ℤ) : ℝ) * β := by
    push_cast; rw [hc0v] at hsum; linarith
  obtain ⟨e1, e2⟩ := Erdos634.Geometry.vertex_multiplicities hrel hirr p q r 3 0 hs'
  have hp3 : p = 3 := by omega
  have hq0 : q = 0 := by omega
  have hr0 : r = 0 := by omega
  obtain ⟨t1, t2, t3, h12, h13, h23, hS⟩ := Finset.card_eq_three.mp hp3
  have hmem : ∀ j, (D.tile j).localAngle (D.target.pts v) = α ↔ j = t1 ∨ j = t2 ∨ j = t3 := by
    intro j
    have : j ∈ ({j | (D.tile j).localAngle (D.target.pts v) = α} : Finset (Fin N)) ↔ j ∈ ({t1, t2, t3} : Finset (Fin N)) := by
      rw [hS]
    simpa using this
  refine ⟨t1, t2, t3, h12, h13, h23, (hmem t1).2 (Or.inl rfl), (hmem t2).2 (Or.inr (Or.inl rfl)),
    (hmem t3).2 (Or.inr (Or.inr rfl)), ?_⟩
  intro i i1 i2 i3
  have hnα : (D.tile i).localAngle (D.target.pts v) ≠ α := fun h => by
    rcases (hmem i).1 h with h | h | h <;> contradiction
  have hnβ : (D.tile i).localAngle (D.target.pts v) ≠ β := fun h => by
    have hpos : 0 < q := Finset.card_pos.mpr ⟨i, by simp [h]⟩
    omega
  have hnγ : (D.tile i).localAngle (D.target.pts v) ≠ γ := fun h => by
    have hpos : 0 < r := Finset.card_pos.mpr ⟨i, by simp [h]⟩
    omega
  have := hvals i
  simp only [Finset.mem_insert, Finset.mem_singleton] at this
  tauto

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.apex_tiles
