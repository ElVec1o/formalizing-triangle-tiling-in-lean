import Mathlib
import Erdos634.Draft.Wk66K
import Erdos634.Draft.Wk79F

/-!
# Wk87A: DCG 19 Theorem 3 and Corollary 5 with the missing clause `0 < theta < pi` (closing task C1 of internal notes)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425.
Copies of the chain `Wk64.thm3_labelled_generic`, `Wk65.thm3_elong_ge`, `Wk65.thm3_ccw(_final)`, `Wk66.elongBad_trapDec`, `thm3_ccw_complete`,
`thm3_proper`, `thm3_printed`, `cor5_printed`, `cor5_printed_bound` whose types carry `0 < theta` and `theta < pi`.  The proofs are the originals; the only new steps are the bounds.
-/

namespace Erdos634.Draft.Wk87

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48
open Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk38 (TrapDec)
open Erdos634.Draft.Wk49 (intAngleCW intAngle_rev)
open Erdos634.Draft.Wk47I (shoe_ne_zero_of_simple)
open Erdos634.Draft.Wk53 (RegTriples AllTriples)
open Erdos634.Draft.Wk62 (PolyU)
open Erdos634.Draft.Wk60 Erdos634.Draft.Wk64
open Erdos634.Draft.Wk65 (elongP elongR elong_sum elong_ne c_bounds elong_ge ElongBad ElongResidual intAngle_bounds angle_sum_loop t30_data exists_angle_pi_half)
open Erdos634.Draft.Wk66 (ang sA tri_induction PolyListing)
open Real

theorem thm3_labelled_generic {γ : ℝ} (h0 : 0 < γ) (h1 : γ < π) (h2 : γ ≠ π / 2) (h3 : γ ≠ π / 3) (h4 : γ ≠ 2 * π / 3)
    {m : ℕ} (pp rr vv : Fin m → ℕ) (hv : ∀ i, vv i = 1 ∨ vv i = 2)
    (heq : ∀ i, (pp i : ℝ) * (π - γ) + rr i * γ = vv i * π)
    (A : PolyU γ (π - γ))
    (hbal : ∑ i, A.p i + ∑ i, pp i = ∑ i, A.r i + ∑ i, rr i)
    (hang : ((A.N : ℝ) - 2) * π = (∑ i, (A.p i : ℝ)) * (π - γ) + (∑ i, (A.r i : ℝ)) * γ)
    (hpos : ∀ i, 1 ≤ A.p i + A.r i) :
    ∃ (θ : ℝ) (k : ℕ), (0 < θ ∧ θ < Real.pi) ∧ (∃ j, intAngle A.P.v j = θ) ∧ TrapDec θ (π - θ) (loopRegion A.P) k := by
  have hpi := Real.pi_pos
  have hδ0 : 0 < π - γ := by linarith
  have hs : γ + (π - γ) = π := by ring
  -- the corner with p_i + r_i = 1 and the decomposition for (gamma, delta)
  have key : (∃ i, A.p i + A.r i = 1) ∧ ∃ k, TrapDec γ (π - γ) (loopRegion A.P) k := by
    by_cases hPR : ∑ i, A.p i = ∑ i, A.r i
    · refine ⟨?_, ?_⟩
      · by_contra hno
        push_neg at hno
        have h2le : ∀ i, 2 ≤ A.p i + A.r i := fun i => by have := hpos i; have := hno i; omega
        have hge : 2 * A.N ≤ ∑ i, (A.p i + A.r i) := by
          calc 2 * A.N = ∑ _i : Fin A.N, 2 := by simp [mul_comm]
            _ ≤ ∑ i, (A.p i + A.r i) := Finset.sum_le_sum (fun i _ => h2le i)
        have hgeR : (2 : ℝ) * A.N ≤ (∑ i, (A.p i : ℝ)) + (∑ i, (A.r i : ℝ)) := by
          have : ((2 * A.N : ℕ) : ℝ) ≤ ((∑ i, (A.p i + A.r i) : ℕ) : ℝ) := by exact_mod_cast hge
          push_cast at this
          rw [Finset.sum_add_distrib] at this
          exact this
        have hPRR : (∑ i, (A.p i : ℝ)) = ∑ i, (A.r i : ℝ) := by exact_mod_cast hPR
        have : ((A.N : ℝ) - 2) * π = (∑ i, (A.p i : ℝ)) * π := by rw [hang, hPRR]; ring
        have h5 : (A.N : ℝ) - 2 = ∑ i, (A.p i : ℝ) := mul_right_cancel₀ hpi.ne' this
        linarith
      · exact Erdos634.Draft.Wk53.lemma8 γ (π - γ) h0 hδ0 hs h2 (A.toG hPR)
    · obtain h | h := Wk60.arith_either (γ := γ) A.p A.r pp rr vv h0 h1 h2 h3 h4 hv heq hbal hang hpos hPR
      · obtain ⟨k, s, W, hk4, hs1, hW, hkW, hγ, hsum, i, hi⟩ := h
        refine ⟨⟨i, hi⟩, ?_⟩
        have hA : ∑ j, A.p j = ∑ j, A.r j + s * k := by omega
        exact thm3_core_gt γ (π - γ) h0 hδ0 hs h2 hk4 hW hkW A hA
      · obtain ⟨k, s, W, hk4, hs1, hW, hkW, hγ, hsum, i, hi⟩ := h
        refine ⟨⟨i, hi⟩, ?_⟩
        let B : PolyU (π - γ) γ :=
          { N := A.N, inst := A.inst, P := A.P, ccw := A.ccw, p := A.r, r := A.p,
            ang := fun j => by rw [A.ang j]; ring, pne := fun j => (A.pne j).symm }
        have hA : ∑ j, B.p j = ∑ j, B.r j + s * k := by
          show ∑ j, A.r j = ∑ j, A.p j + s * k
          omega
        have hB := thm3_core_gt (π - γ) γ hδ0 h0 (by ring) (fun h => h2 (by linarith)) hk4 hW hkW B hA
        obtain ⟨j, hj⟩ := hB
        exact ⟨j, Erdos634.Draft.Wk53.TrapDec_swap hj⟩
  obtain ⟨⟨i, hi⟩, k, hk⟩ := key
  have hcase : (A.p i = 1 ∧ A.r i = 0) ∨ (A.p i = 0 ∧ A.r i = 1) := by omega
  rcases hcase with ⟨hp, hr⟩ | ⟨hp, hr⟩
  · refine ⟨π - γ, k, ⟨hδ0, by linarith⟩, ⟨i, ?_⟩, ?_⟩
    · rw [A.ang i, hp, hr]; simp
    · rw [sub_sub_cancel]; exact Erdos634.Draft.Wk53.TrapDec_swap hk
  · refine ⟨γ, k, ⟨h0, h1⟩, ⟨i, ?_⟩, hk⟩
    rw [A.ang i, hp, hr]; simp

theorem thm3_elong_ge {m : ℕ} (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v)
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (c : Fin (m + 3) → ℕ) (hc : ∀ j, intAngle P.v j = (c j : ℝ) * (Real.pi / 3))
    (hRP : ∑ j, elongR (c j) ≤ ∑ j, elongP (c j)) :
    ∃ (θ : ℝ) (k : ℕ), (0 < θ ∧ θ < Real.pi) ∧ (∃ j, intAngle P.v j = θ) ∧ TrapDec θ (Real.pi - θ) (loopRegion P) k := by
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
  · refine ⟨Real.pi / 3, k, ⟨by positivity, by linarith⟩, ⟨j, ?_⟩, hk⟩
    rw [hc j, h1]; push_cast; ring
  · refine ⟨2 * Real.pi / 3, k, ⟨by positivity, by linarith⟩, ⟨j, ?_⟩, ?_⟩
    · rw [hc j, h2]; push_cast; ring
    · have e1 : Real.pi - 2 * Real.pi / 3 = Real.pi / 3 := by ring
      have e2 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [e1, e2]
      exact Erdos634.Draft.Wk53.TrapDec_swap hk

theorem thm3_ccw {m N : ℕ} (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v)
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (D : SimRD N) (hreg : D.region = loopRegion P)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (hirr : ¬ Irregular D idx) :
    (∃ (θ : ℝ) (k : ℕ), (0 < θ ∧ θ < Real.pi) ∧ (∃ j, intAngle P.v j = θ) ∧ TrapDec θ (Real.pi - θ) (loopRegion P) k) ∨ ElongResidual P := by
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
    refine ⟨Real.pi / 2, k, ⟨by positivity, by linarith⟩, ⟨j0, hj0⟩, ?_⟩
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
  exact thm3_labelled_generic hγ0 hγ1 h2 h3 h4 (m := m') pp rr vv hv heq A hbal hsum hpos

theorem thm3_ccw_final {m N : ℕ} (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v)
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (D : SimRD N) (hreg : D.region = loopRegion P)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (hirr : ¬ Irregular D idx) :
    (∃ (θ : ℝ) (k : ℕ), (0 < θ ∧ θ < Real.pi) ∧ (∃ j, intAngle P.v j = θ) ∧ TrapDec θ (Real.pi - θ) (loopRegion P) k) ∨ ElongBad P := by
  rcases thm3_ccw P hs hcorner D hreg idx hidxA hirr with h | ⟨c, hc⟩
  · exact Or.inl h
  · by_cases hRP : ∑ j, elongR (c j) ≤ ∑ j, elongP (c j)
    · exact Or.inl (thm3_elong_ge P hs hcorner c hc hRP)
    · exact Or.inr ⟨c, hc, by omega⟩

theorem elongBad_trapDec {m : ℕ} (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v)
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (c : Fin (m + 3) → ℕ) (hc : ∀ j, intAngle P.v j = (c j : ℝ) * (Real.pi / 3))
    (hlt : ∑ j, elongP (c j) < ∑ j, elongR (c j)) :
    ∃ (θ : ℝ) (k : ℕ), (0 < θ ∧ θ < Real.pi) ∧ (∃ j, intAngle P.v j = θ) ∧ TrapDec θ (Real.pi - θ) (loopRegion P) k := by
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
  · refine ⟨Real.pi / 3, k, ⟨by positivity, by linarith⟩, ⟨j, ?_⟩, hk⟩
    rw [hc j, h1]; push_cast; ring
  · refine ⟨2 * Real.pi / 3, k, ⟨by positivity, by linarith⟩, ⟨j, ?_⟩, ?_⟩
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
    ∃ (θ : ℝ) (k : ℕ), (0 < θ ∧ θ < Real.pi) ∧ (∃ j, intAngle P.v j = θ) ∧ TrapDec θ (Real.pi - θ) (loopRegion P) k := by
  rcases thm3_ccw_final P hs hcorner D hreg idx hidxA hirr with h | ⟨c, hc, hlt⟩
  · exact h
  · exact elongBad_trapDec P hs hcorner c hc hlt

theorem thm3_proper {m N : ℕ} (P : SimpleLoop (m + 3))
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (D : SimRD N) (hreg : D.region = loopRegion P)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (hirr : ¬ Irregular D idx) :
    ∃ (θ : ℝ) (k : ℕ), (0 < θ ∧ θ < Real.pi) ∧ (∃ j, ang P j = θ) ∧ TrapDec θ (Real.pi - θ) (loopRegion P) k := by
  rcases shoe_ne_zero_of_simple P hcorner with hpos | hneg
  · obtain ⟨θ, k, hθ, ⟨j, hj⟩, hk⟩ := thm3_ccw_complete P hpos hcorner D hreg idx hidxA hirr
    exact ⟨θ, k, hθ, ⟨j, by unfold ang; rw [if_pos hpos]; exact hj⟩, hk⟩
  · have hsr : 0 < shoe (revLoop P).v := by
      have e : shoe (revLoop P).v = - shoe P.v := Erdos634.Draft.Wk25Shoe.shoe_rev P.v
      rw [e]; linarith
    have hcr : ∀ i : Fin (m + 3), oriP ((revLoop P).v (i - 1)) ((revLoop P).v i) ((revLoop P).v (i + 1)) ≠ 0 := by
      intro i
      have e1 : -(i - 1) = -i + 1 := by abel
      have e2 : -(i + 1) = -i - 1 := by abel
      show oriP (P.v (-(i - 1))) (P.v (-i)) (P.v (-(i + 1))) ≠ 0
      rw [e1, e2, oriP_swap]
      exact neg_ne_zero.mpr (hcorner (-i))
    have hreg' : D.region = loopRegion (revLoop P) := by rw [loopRegion_rev]; exact hreg
    obtain ⟨θ, k, hθ, ⟨j, hj⟩, hk⟩ := thm3_ccw_complete (revLoop P) hsr hcr D hreg' idx hidxA hirr
    refine ⟨θ, k, hθ, ⟨-j, ?_⟩, by rwa [loopRegion_rev] at hk⟩
    unfold ang
    rw [if_neg (not_lt.mpr hneg.le), ← hj, intAngle_rev]


theorem thm3_printed {k : ℕ} [NeZero k] (P : SimpleLoop k) (hinj : Function.Injective P.v)
    (hs1 : (RegTriples (loopRegion P)).Nonempty) :
    ∃ (θ : ℝ) (n : ℕ), (0 < θ ∧ θ < Real.pi) ∧ PolyListing (loopRegion P) θ ∧ TrapDec θ (Real.pi - θ) (loopRegion P) n := by
  obtain ⟨v, N, D, idx, hreg, hidxA, -, hirr⟩ := hs1
  obtain ⟨k', hk', P', hinj', hall, hreg', -⟩ := Erdos634.Draft.Wk57A.reduce_all' k P hinj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' P'.three_le
  obtain ⟨θ, n, hθ, ⟨j, hj⟩, hn⟩ := thm3_proper P' (fun i => hall i) D (by rw [hreg', hreg]) idx hidxA hirr
  exact ⟨θ, n, hθ, ⟨m + 3, hk', P', hinj', hall, hreg', j, hj⟩, by rwa [hreg'] at hn⟩


theorem cor5_printed {k : ℕ} [NeZero k] (P : SimpleLoop k) (hinj : Function.Injective P.v)
    (hinf : (sA (loopRegion P)).Infinite) :
    ∃ (θ : ℝ) (n : ℕ), (0 < θ ∧ θ < Real.pi) ∧ PolyListing (loopRegion P) θ ∧ TrapDec θ (Real.pi - θ) (loopRegion P) n :=
  Erdos634.Draft.Wk53.cor5_polygon P hinj (thm3_printed P hinj) (Set.Infinite.of_image _ hinf)

theorem cor5_printed_bound {k : ℕ} [NeZero k] (P : SimpleLoop k) (hinj : Function.Injective P.v)
    (hbig : (144 * 121 ^ 4 + 2101 ^ 4) * (nTrue P) ^ 6 < (sA (loopRegion P)).ncard) :
    ∃ (θ : ℝ) (n : ℕ), (0 < θ ∧ θ < Real.pi) ∧ PolyListing (loopRegion P) θ ∧ TrapDec θ (Real.pi - θ) (loopRegion P) n := by
  by_cases hfin : (AllTriples (loopRegion P)).Finite
  · exact Erdos634.Draft.Wk53.cor5_polygon_bound P hinj (thm3_printed P hinj)
      (lt_of_lt_of_le hbig (Set.ncard_image_le hfin))
  · exact Erdos634.Draft.Wk53.cor5_polygon P hinj (thm3_printed P hinj) hfin

end Erdos634.Draft.Wk87

#print axioms Erdos634.Draft.Wk87.thm3_printed
#print axioms Erdos634.Draft.Wk87.cor5_printed
#print axioms Erdos634.Draft.Wk87.cor5_printed_bound
