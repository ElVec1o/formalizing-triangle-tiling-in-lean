import Mathlib
import Erdos634.Draft.Wk66F

/-!
# Wk66G: DCG 19 Theorem 3 for a counterclockwise polygon with proper corners and a regular tiling: the residual `ElongBad` CLOSED (atom T3-6b)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3 (case `gamma = pi/3, 2 pi/3`); our route (not the print's elongations):
delete `t = (R - P)/3` small equilateral triangles from a side (`Wk66F.tri_step`), then Lemma 8.
* **`elongBad_trapDec`**: for a counterclockwise `SimpleLoop (m + 3)` with proper corners and all angles multiples of `pi/3` with `sum elongP < sum elongR` (`Wk65.ElongBad`) the conclusion of Theorem 3 holds
  (an angle `theta` of `P` and `TrapDec theta (pi - theta) (loopRegion P) k`);
* **`thm3_ccw_complete`**: `Wk65.thm3_ccw_final` without the residual.
-/

namespace Erdos634.Draft.Wk66

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48
open Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk38 (TrapDec)
open Erdos634.Draft.Wk62 (PolyU)
open Erdos634.Draft.Wk65 (elongP elongR elong_sum elong_ne c_bounds ElongBad intAngle_bounds angle_sum_loop)

theorem elongBad_trapDec {m : ℕ} (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v)
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (c : Fin (m + 3) → ℕ) (hc : ∀ j, intAngle P.v j = (c j : ℝ) * (Real.pi / 3))
    (hlt : ∑ j, elongP (c j) < ∑ j, elongR (c j)) :
    ∃ (θ : ℝ) (k : ℕ), (∃ j, intAngle P.v j = θ) ∧ TrapDec θ (Real.pi - θ) (loopRegion P) k := by
  have hpi := Real.pi_pos
  have hcv : ∀ j, 0 < c j ∧ c j < 6 ∧ c j ≠ 3 := fun j => by
    obtain ⟨b0, b1, b2⟩ := intAngle_bounds P.v j (hcorner j)
    exact c_bounds (hc j) b0 b1 b2
  have hsumc : ∑ j, c j = 3 * (m + 1) := by
    have h1 := angle_sum_loop P hs hcorner
    have h2 : ∑ j, intAngle P.v j = (∑ j, (c j : ℝ)) * (Real.pi / 3) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun j _ => hc j)
    rw [h2] at h1
    have h3 : (∑ j, (c j : ℝ)) = 3 * ((m : ℝ) + 1) := by
      have : (∑ j, (c j : ℝ)) * (Real.pi / 3) = (3 * ((m : ℝ) + 1)) * (Real.pi / 3) := by rw [h1]; ring
      exact mul_right_cancel₀ (by positivity) this
    exact_mod_cast h3
  have hsum2 : 2 * ∑ j, elongP (c j) + ∑ j, elongR (c j) = 3 * (m + 1) := by
    rw [← hsumc, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => elong_sum _ (hcv j).1 (hcv j).2.1 (hcv j).2.2)
  let A : PolyU (Real.pi / 3) (Real.pi - Real.pi / 3) :=
    { N := m + 3, inst := inferInstance, P := P, ccw := hs, p := fun j => elongP (c j), r := fun j => elongR (c j),
      ang := fun j => by
        rw [hc j]
        have := elong_sum _ (hcv j).1 (hcv j).2.1 (hcv j).2.2
        have h' : (c j : ℝ) = 2 * (elongP (c j) : ℝ) + (elongR (c j) : ℝ) := by exact_mod_cast this.symm
        rw [h']; ring,
      pne := fun j => elong_ne _ (hcv j).1 (hcv j).2.1 (hcv j).2.2 }
  have hA : ∑ j, A.r j = ∑ j, A.p j + 3 * (m + 1 - ∑ j, elongP (c j)) := by
    show ∑ j, elongR (c j) = ∑ j, elongP (c j) + 3 * (m + 1 - ∑ j, elongP (c j))
    omega
  obtain ⟨k, hk⟩ := tri_induction (γ := Real.pi / 3) (δ := Real.pi - Real.pi / 3) rfl (by ring) _ A hA
  have hsmall : ∃ j, c j = 1 ∨ c j = 2 := by
    by_contra hno
    push Not at hno
    have h4 : ∀ j, 4 ≤ c j := fun j => by
      have := hcv j; have := hno j; omega
    have : ∑ _j : Fin (m + 3), 4 ≤ ∑ j, c j := Finset.sum_le_sum (fun j _ => h4 j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  obtain ⟨j, hj⟩ := hsmall
  rcases hj with h1 | h2
  · refine ⟨Real.pi / 3, k, ⟨j, ?_⟩, hk⟩
    rw [hc j, h1]; push_cast; ring
  · refine ⟨2 * Real.pi / 3, k, ⟨j, ?_⟩, ?_⟩
    · rw [hc j, h2]; push_cast; ring
    · have e1 : Real.pi - 2 * Real.pi / 3 = Real.pi / 3 := by ring
      have e2 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [e1, e2]
      exact Erdos634.Draft.Wk53.TrapDec_swap hk

theorem thm3_ccw_complete {m N : ℕ} (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v)
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (D : SimRD N) (hreg : D.region = loopRegion P)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (hirr : ¬ Irregular D idx) :
    ∃ (θ : ℝ) (k : ℕ), (∃ j, intAngle P.v j = θ) ∧ TrapDec θ (Real.pi - θ) (loopRegion P) k := by
  rcases Erdos634.Draft.Wk65.thm3_ccw_final P hs hcorner D hreg idx hidxA hirr with h | ⟨c, hc, hlt⟩
  · exact h
  · exact elongBad_trapDec P hs hcorner c hc hlt

end Erdos634.Draft.Wk66
