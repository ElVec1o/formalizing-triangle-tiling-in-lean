import Mathlib
import Erdos634.Draft.Wk65G

/-!
# Wk65H: the elongation case of DCG 19 Theorem 3, first half (atom T3-6a): polygons with all angles multiples of `pi/3` and `R <= P`

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3 (case `gamma = pi/3, 2 pi/3`).
The print handles this case by elongating the sides of `A` (cells: convex polygons with angles `pi/3, 2 pi/3`, then triangle / trapezoid / pentagon / hexagon by hand).
Here, instead (our route, not the print's): label the angle `c pi/3` of a vertex as `(p, r)` with `2 p + r = c` (`c = 1: (0,1)`, `2: (1,0)`, `4: (2,0)`, `5: (2,1)`), i.e. `gamma = pi/3`,
`delta = 2 pi/3`.  Then `2 P + R = 3 (m + 1)` (angle sum), so `P = R (mod 3)`; if `R <= P` then `P = R + 3 s` and `Wk62.caseI_induction` with `k = 3` (`k gamma = pi`, Case I of the print: three trapezoids form the pentagon)
decomposes `A`.  What this does NOT cover: `R > P` (then no vertex has angle `2 pi/3` or `4 pi/3`; only angles `pi/3`, `5 pi/3`: the equilateral triangle, a triangle with a triangular bite, ...).
* `elong_ge`: `R <= P` implies `TrapDec (pi/3) (2 pi/3) (loopRegion P) k`;
* `thm3_elong_ge`: the conclusion of Theorem 3 with `theta` an angle of `P` (`pi/3` or `2 pi/3`, both occur by the angle sum).
-/

namespace Erdos634.Draft.Wk65

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk38 (TrapDec)
open Erdos634.Draft.Wk62 (PolyU)

def elongP (c : ℕ) : ℕ := if c = 2 then 1 else if c = 4 then 2 else if c = 5 then 2 else 0
def elongR (c : ℕ) : ℕ := if c = 1 ∨ c = 5 then 1 else 0

theorem elong_sum (c : ℕ) (h1 : 0 < c) (h5 : c < 6) (h3 : c ≠ 3) : 2 * elongP c + elongR c = c := by
  interval_cases c <;> simp [elongP, elongR] <;> omega

theorem elong_ne (c : ℕ) (h1 : 0 < c) (h5 : c < 6) (h3 : c ≠ 3) : elongP c ≠ elongR c := by
  interval_cases c <;> first | exact absurd rfl h3 | simp [elongP, elongR]

theorem c_bounds {θ : ℝ} {c : ℕ} (hθ : θ = (c : ℝ) * (Real.pi / 3)) (h0 : 0 < θ) (h1 : θ < 2 * Real.pi) (h2 : θ ≠ Real.pi) :
    0 < c ∧ c < 6 ∧ c ≠ 3 := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_, ?_⟩
  · by_contra h
    have : c = 0 := by omega
    subst this; simp at hθ; linarith
  · by_contra h
    push Not at h
    have : (6 : ℝ) ≤ c := by exact_mod_cast h
    nlinarith
  · intro h
    subst h
    apply h2; rw [hθ]; push_cast; ring

theorem elong_ge {m : ℕ} (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v)
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (c : Fin (m + 3) → ℕ) (hc : ∀ j, intAngle P.v j = (c j : ℝ) * (Real.pi / 3))
    (hRP : ∑ j, elongR (c j) ≤ ∑ j, elongP (c j)) :
    ∃ k, TrapDec (Real.pi / 3) (Real.pi - Real.pi / 3) (loopRegion P) k := by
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
  obtain ⟨s, hs3⟩ : ∃ s : ℕ, ∑ j, elongP (c j) = ∑ j, elongR (c j) + s * 3 :=
    ⟨(∑ j, elongP (c j) - ∑ j, elongR (c j)) / 3, by omega⟩
  let A : PolyU (Real.pi / 3) (Real.pi - Real.pi / 3) :=
    { N := m + 3, inst := inferInstance, P := P, ccw := hs, p := fun j => elongP (c j), r := fun j => elongR (c j),
      ang := fun j => by
        rw [hc j]
        have := elong_sum _ (hcv j).1 (hcv j).2.1 (hcv j).2.2
        have h' : (c j : ℝ) = 2 * (elongP (c j) : ℝ) + (elongR (c j) : ℝ) := by exact_mod_cast this.symm
        rw [h']; ring,
      pne := fun j => elong_ne _ (hcv j).1 (hcv j).2.1 (hcv j).2.2 }
  have hne : Real.pi / 3 ≠ Real.pi / 2 := fun h => by linarith
  exact Erdos634.Draft.Wk62.caseI_induction (Real.pi / 3) (Real.pi - Real.pi / 3) (by positivity) (by linarith) (by ring) hne
    (k := 3) le_rfl (by push_cast; ring) s A hs3

theorem thm3_elong_ge {m : ℕ} (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v)
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (c : Fin (m + 3) → ℕ) (hc : ∀ j, intAngle P.v j = (c j : ℝ) * (Real.pi / 3))
    (hRP : ∑ j, elongR (c j) ≤ ∑ j, elongP (c j)) :
    ∃ (θ : ℝ) (k : ℕ), (∃ j, intAngle P.v j = θ) ∧ TrapDec θ (Real.pi - θ) (loopRegion P) k := by
  have hpi := Real.pi_pos
  obtain ⟨k, hk⟩ := elong_ge P hs hcorner c hc hRP
  have hcv : ∀ j, 0 < c j ∧ c j < 6 ∧ c j ≠ 3 := fun j => by
    obtain ⟨b0, b1, b2⟩ := intAngle_bounds P.v j (hcorner j)
    exact c_bounds (hc j) b0 b1 b2
  -- some angle is `pi/3` or `2 pi/3`
  have hsumc : ∑ j, c j = 3 * (m + 1) := by
    have h1 := angle_sum_loop P hs hcorner
    have h2 : ∑ j, intAngle P.v j = (∑ j, (c j : ℝ)) * (Real.pi / 3) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun j _ => hc j)
    rw [h2] at h1
    have h3 : (∑ j, (c j : ℝ)) = 3 * ((m : ℝ) + 1) := by
      have : (∑ j, (c j : ℝ)) * (Real.pi / 3) = (3 * ((m : ℝ) + 1)) * (Real.pi / 3) := by rw [h1]; ring
      exact mul_right_cancel₀ (by positivity) this
    exact_mod_cast h3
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

end Erdos634.Draft.Wk65

#print axioms Erdos634.Draft.Wk65.elong_ge
#print axioms Erdos634.Draft.Wk65.thm3_elong_ge
