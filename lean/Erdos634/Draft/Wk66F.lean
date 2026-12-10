import Mathlib
import Erdos634.Draft.Wk66E
import Erdos634.Draft.Wk64L

/-!
# Wk66F: DCG 19 Theorem 3, the elongation case (atom T3-6b, part 6): the successor labelled polygon and the induction on `(R - P) / 3`

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Theorem 3 and Lemma 8.
* `pT, rT, pextT, rextT`: the labels `(p, r)` of the three new vertices `w_0, w_1, w_2` of `A'`: `(1,0), (2,1), (1,0)` (angles `delta = 2 pi/3`, `2 delta + gamma = 5 pi/3`, `delta`) for `gamma = pi/3`; `sum p' = sum p + 4`, `sum r' = sum r + 1`;
* **`tri_step`**: for `gamma = pi/3`, `gamma + delta = pi` and every `A : PolyU gamma delta` there is `A' : PolyU gamma delta` (`A` minus a small equilateral triangle on its side) with `sum p' = sum p + 4`, `sum r' = sum r + 1`
  and `TrapDec (loopRegion A') j -> TrapDec (loopRegion A) (j + 3)`;
* **`tri_induction`**: every `A : PolyU (pi/3) delta` with `sum r = sum p + 3 t` has a `TrapDec` (induction on `t`; base `Wk53.lemma8`).
-/

namespace Erdos634.Draft.Wk66

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk38 (TrapDec)
open Erdos634.Draft.Wk61 (extVL)
open Erdos634.Draft.Wk62 (PolyU)
open Erdos634.Draft.Wk64 (ang_old_gen gW)
open Erdos634.Draft.Wk51

noncomputable def pT (x : ℕ) : ℕ := if x = 1 then 2 else 1
noncomputable def rT (x : ℕ) : ℕ := if x = 1 then 1 else 0

noncomputable def pextT (n : ℕ) (p : Fin n → ℕ) (j : ℕ) : ℕ := if j < n then lnat p j else pT (j - n)
noncomputable def rextT (n : ℕ) (r : Fin n → ℕ) (j : ℕ) : ℕ := if j < n then lnat r j else rT (j - n)

theorem pextT_add (n : ℕ) (p : Fin n → ℕ) (x : ℕ) : pextT n p (n + x) = pT x := by
  unfold pextT; rw [if_neg (by omega), Nat.add_sub_cancel_left]
theorem rextT_add (n : ℕ) (r : Fin n → ℕ) (x : ℕ) : rextT n r (n + x) = rT x := by
  unfold rextT; rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem sum_pextT (n : ℕ) (p : Fin n → ℕ) : ∑ j : Fin (n + 1 + 2), pextT n p j.val = ∑ j : Fin n, p j + 4 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => pextT n p j) (n + 1 + 2)]
  refine (Finset.sum_range_add (fun j => pextT n p j) n (1 + 2)).trans ?_
  have h1 : ∑ x ∈ Finset.range n, pextT n p x = ∑ j : Fin n, p j := by
    rw [← sum_lnat p]
    exact Finset.sum_congr rfl (fun x hx => by unfold pextT; rw [if_pos (Finset.mem_range.mp hx)])
  have h2 : ∑ x ∈ Finset.range (1 + 2), pextT n p (n + x) = 4 := by
    simp only [pextT_add]
    simp [Finset.sum_range_succ, pT]
  rw [h1, h2]

theorem sum_rextT (n : ℕ) (r : Fin n → ℕ) : ∑ j : Fin (n + 1 + 2), rextT n r j.val = ∑ j : Fin n, r j + 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => rextT n r j) (n + 1 + 2)]
  refine (Finset.sum_range_add (fun j => rextT n r j) n (1 + 2)).trans ?_
  have h1 : ∑ x ∈ Finset.range n, rextT n r x = ∑ j : Fin n, r j := by
    rw [← sum_lnat r]
    exact Finset.sum_congr rfl (fun x hx => by unfold rextT; rw [if_pos (Finset.mem_range.mp hx)])
  have h2 : ∑ x ∈ Finset.range (1 + 2), rextT n r (n + x) = 1 := by
    simp only [rextT_add]
    simp [Finset.sum_range_succ, rT]
  rw [h1, h2]

theorem pextT_ne_rextT (n : ℕ) (p r : Fin n → ℕ) (hne : ∀ j, p j ≠ r j) {j : ℕ} :
    pextT n p j ≠ rextT n r j := by
  unfold pextT rextT
  by_cases h1 : j < n
  · rw [if_pos h1, if_pos h1, lnat_lt p h1, lnat_lt r h1]; exact hne ⟨j, h1⟩
  · rw [if_neg h1, if_neg h1]
    unfold pT rT
    split_ifs <;> omega

theorem tri_step {γ δ : ℝ} (hγ : γ = Real.pi / 3) (hs : γ + δ = Real.pi) (A : PolyU γ δ) :
    ∃ A' : PolyU γ δ, ∑ j, A'.p j = ∑ j, A.p j + 4 ∧ ∑ j, A'.r j = ∑ j, A.r j + 1 ∧
      ∀ j : ℕ, TrapDec γ δ (loopRegion A'.P) j → TrapDec γ δ (loopRegion A.P) (j + 3) := by
  have hpi := Real.pi_pos
  subst hγ
  have hn3 : 3 ≤ A.N := A.P.three_le
  have hδ : δ = 2 * Real.pi / 3 := by linarith
  obtain ⟨ℓ, hℓ, u, hu, O, d, Q, P', hd, hℓd, hv0, hvn, hQ, hP'v, hW0, hW1, hW2, hccw', hshoe, htr⟩ :=
    trapDec_tri_surgery A.P A.ccw δ
  have htr' : ∀ j : ℕ, TrapDec (Real.pi / 3) δ (Reg P'.v) j → TrapDec (Real.pi / 3) δ (Reg A.P.v) (j + 3) := htr
  have hg : ∀ j : Fin (A.N + 1 + 2), P'.v j = extVL A.P (gW Q) j.val := fun j => congrFun hP'v j
  have hang : ∀ j : Fin (A.N + 1 + 2),
      intAngle P'.v j = (pextT A.N A.p j.val : ℝ) * δ + (rextT A.N A.r j.val : ℝ) * (Real.pi / 3) := by
    rintro ⟨i, hi⟩
    show intAngle P'.v ⟨i, hi⟩ = (pextT A.N A.p i : ℝ) * δ + (rextT A.N A.r i : ℝ) * (Real.pi / 3)
    rcases (by omega : i < A.N ∨ i = A.N ∨ i = A.N + 1 ∨ i = A.N + 2) with h1 | h2 | h3 | h4
    · rw [ang_old_gen A.P hn3 (gW Q) P'.v hg O hd hv0 hvn (xb := -(ℓ / 2)) (xa := ℓ / 2) (by linarith) (by linarith) hW0
        hW2 h1, A.ang ⟨i, h1⟩]
      unfold pextT rextT
      rw [if_pos h1, if_pos h1, lnat_lt A.p h1, lnat_lt A.r h1]
    · subst h2
      rw [ang_tri0 A.P hn3 Q hu O hℓ hℓd hvn hW0 hW1 P'.v hg]
      have e1 := pextT_add A.N A.p 0
      have e2 := rextT_add A.N A.r 0
      rw [Nat.add_zero] at e1 e2
      rw [e1, e2]
      unfold pT rT
      rw [if_neg (by omega), if_neg (by omega)]
      rw [hδ]; push_cast; ring
    · subst h3
      rw [ang_tri1 A.P hn3 Q hu O hℓ hW0 hW1 hW2 P'.v hg, pextT_add A.N A.p 1, rextT_add A.N A.r 1]
      unfold pT rT
      rw [if_pos rfl, if_pos rfl]
      rw [hδ]; push_cast; ring
    · subst h4
      rw [ang_tri2 A.P hn3 Q hu O hℓ hℓd hv0 hW1 hW2 P'.v hg, pextT_add A.N A.p 2, rextT_add A.N A.r 2]
      unfold pT rT
      rw [if_neg (by omega), if_neg (by omega)]
      rw [hδ]; push_cast; ring
  let A' : PolyU (Real.pi / 3) δ :=
    { N := A.N + 1 + 2
      inst := inferInstance
      P := P'
      ccw := hccw'
      p := fun j => pextT A.N A.p j.val
      r := fun j => rextT A.N A.r j.val
      ang := hang
      pne := fun j => pextT_ne_rextT A.N A.p A.r A.pne }
  refine ⟨A', sum_pextT A.N A.p, sum_rextT A.N A.r, ?_⟩
  intro j hj
  exact htr' j hj

theorem tri_induction {γ δ : ℝ} (hγ : γ = Real.pi / 3) (hs : γ + δ = Real.pi) :
    ∀ t : ℕ, ∀ A : PolyU γ δ, ∑ j, A.r j = ∑ j, A.p j + 3 * t → ∃ j, TrapDec γ δ (loopRegion A.P) j := by
  have hpi := Real.pi_pos
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hδ0 : 0 < δ := by rw [hγ] at hs; linarith
  have hne : γ ≠ Real.pi / 2 := by rw [hγ]; intro h; linarith
  intro t
  induction t with
  | zero =>
    intro A hA
    simp only [mul_zero, add_zero] at hA
    exact Erdos634.Draft.Wk53.lemma8 γ δ hγ0 hδ0 hs hne (A.toG hA.symm)
  | succ t ih =>
    intro A hA
    obtain ⟨A', hp, hr, htr⟩ := tri_step hγ hs A
    have : ∑ j, A'.r j = ∑ j, A'.p j + 3 * t := by
      rw [hp, hr]
      have : 3 * (t + 1) = 3 * t + 3 := by ring
      rw [this] at hA
      omega
    obtain ⟨j, hj⟩ := ih A' this
    exact ⟨j + 3, htr j hj⟩

end Erdos634.Draft.Wk66
