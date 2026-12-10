import Mathlib
import Erdos634.Draft.Wk65F

/-!
# Wk65G: DCG 19 Theorem 3 for a counterclockwise polygon, except the elongation case `gamma = pi/3, 2 pi/3`

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3.
`thm3_ccw`: for a counterclockwise `SimpleLoop (m + 3)` with proper corners and a regular similar-triangle dissection `D` of `loopRegion P`
(regular = `not Irregular D idx`: two of the three counts agree at every tile vertex), EITHER there are an angle `theta` of `P` (`intAngle P.v j = theta`) and `k` with
`TrapDec theta (pi - theta) (loopRegion P) k` (the conclusion of Theorem 3), OR the tile angle `gamma` is `pi/3` or `2 pi/3` and then every interior angle of `P` is a multiple of `pi/3`
(the premise of the print's elongation paragraph, atom T3-6, not proved here).
* generic `gamma`: `Wk64.thm3_labelled_generic` fed by `Wk65.t30_data` and `Wk65.angle_sum_loop`;
* `gamma = pi/2`: every angle is `pi/2` or `3 pi/2`, `Wk64.rect_trapDec`, and an angle `pi/2` exists (angle sum).
-/

namespace Erdos634.Draft.Wk65

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48
open Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk38 (TrapDec)
open Erdos634.Draft.Wk62 (PolyU)

/-- the residual case of the print: every angle is a multiple of `pi/3` -/
def ElongResidual {n : ℕ} [NeZero n] (P : SimpleLoop n) : Prop :=
  ∃ c : Fin n → ℕ, ∀ j, intAngle P.v j = (c j : ℝ) * (Real.pi / 3)

theorem exists_angle_pi_half {m : ℕ} (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v)
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (hang : ∀ j, intAngle P.v j = Real.pi / 2 ∨ intAngle P.v j = 3 * Real.pi / 2) :
    ∃ j, intAngle P.v j = Real.pi / 2 := by
  have hpi := Real.pi_pos
  by_contra hno
  push Not at hno
  have hge : ∀ j, 3 * Real.pi / 2 ≤ intAngle P.v j := fun j => by
    rcases hang j with h | h
    · exact absurd h (hno j)
    · exact h.ge
  have h1 : ∑ _j : Fin (m + 3), 3 * Real.pi / 2 ≤ ∑ j, intAngle P.v j := Finset.sum_le_sum (fun j _ => hge j)
  rw [angle_sum_loop P hs hcorner] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1
  nlinarith

theorem thm3_ccw {m N : ℕ} (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v)
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (D : SimRD N) (hreg : D.region = loopRegion P)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (hirr : ¬ Irregular D idx) :
    (∃ (θ : ℝ) (k : ℕ), (∃ j, intAngle P.v j = θ) ∧ TrapDec θ (Real.pi - θ) (loopRegion P) k) ∨ ElongResidual P := by
  have hpi := Real.pi_pos
  have hinj : Function.Injective P.v := Erdos634.Draft.Wk47I.inj_of_corner P hcorner
  obtain ⟨γ, pA, rA, m', pp, rr, vv, hγ0, hγ1, hang, hpne, hpos, hv, heq, hbal⟩ :=
    t30_data P hs hcorner D hreg idx hidxA hirr
  by_cases h2 : γ = Real.pi / 2
  · left
    subst h2
    have hang2 : ∀ j, intAngle P.v j = Real.pi / 2 ∨ intAngle P.v j = 3 * Real.pi / 2 := by
      intro j
      obtain ⟨b0, b1, b2⟩ := intAngle_bounds P.v j (hcorner j)
      have e : intAngle P.v j = ((pA j + rA j : ℕ) : ℝ) * (Real.pi / 2) := by
        rw [hang j]; push_cast; ring
      rw [e] at b0 b1 b2 ⊢
      have a : (0 : ℝ) < ((pA j + rA j : ℕ) : ℝ) := by by_contra h; push Not at h; nlinarith
      have b : ((pA j + rA j : ℕ) : ℝ) < 4 := by by_contra h; push Not at h; nlinarith
      have a' : 0 < pA j + rA j := by exact_mod_cast a
      have b' : pA j + rA j < 4 := by exact_mod_cast b
      have c : pA j + rA j ≠ 2 := by
        intro h; rw [h] at b2; apply b2; push_cast; ring
      have : pA j + rA j = 1 ∨ pA j + rA j = 3 := by omega
      rcases this with h | h
      · left; rw [h]; push_cast; ring
      · right; rw [h]; push_cast; ring
    obtain ⟨j0, hj0⟩ := exists_angle_pi_half P hs hcorner hang2
    obtain ⟨k, hk⟩ := Erdos634.Draft.Wk64.rect_trapDec P hinj hang2
    refine ⟨Real.pi / 2, k, ⟨j0, hj0⟩, ?_⟩
    have e : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [e]; exact hk
  by_cases h3 : γ = Real.pi / 3
  · right
    refine ⟨fun j => 2 * pA j + rA j, fun j => ?_⟩
    rw [hang j, h3]; push_cast; ring
  by_cases h4 : γ = 2 * Real.pi / 3
  · right
    refine ⟨fun j => pA j + 2 * rA j, fun j => ?_⟩
    rw [hang j, h4]; push_cast; ring
  left
  let A : PolyU γ (Real.pi - γ) :=
    { N := m + 3, inst := inferInstance, P := P, ccw := hs, p := pA, r := rA, ang := hang, pne := hpne }
  have hsum : ((A.N : ℝ) - 2) * Real.pi = (∑ i, (A.p i : ℝ)) * (Real.pi - γ) + (∑ i, (A.r i : ℝ)) * γ := by
    have h1 := angle_sum_loop P hs hcorner
    have h2 : ∑ j, intAngle P.v j = (∑ i, (pA i : ℝ)) * (Real.pi - γ) + (∑ i, (rA i : ℝ)) * γ := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => hang j)
    show (((m + 3 : ℕ) : ℝ) - 2) * Real.pi = _
    rw [← h2, h1]; push_cast; ring
  exact Erdos634.Draft.Wk64.thm3_labelled_generic hγ0 hγ1 h2 h3 h4 (m := m') pp rr vv hv heq A hbal hsum hpos

end Erdos634.Draft.Wk65

#print axioms Erdos634.Draft.Wk65.thm3_ccw
