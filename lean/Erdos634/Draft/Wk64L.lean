import Erdos634.Draft.Wk64K
import Erdos634.Draft.Wk62O

/-!
# Wk64L: DCG 19 Theorem 3, Case II (`k gamma = 2 pi`, `k = 2h+1` odd): the successor labelled polygon and the induction on `Phi / k` (atoms T3-2c-e and T3-4, Case II CLOSED)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, proof of Theorem 3, Case II.
* `pD h x`, `rD h x`: the labels of the new vertices `w_x` (`x = 0 .. k+1`): `S_1 : (0,1)`, `Q_1 : (2,1)`, `Q_{k+1} : (0,1)`, `S_3 .. S_k : (1,2)`, `S_2 : (0,1)`; `sum_pD = k`, `sum_rD = 2 k` (so `Phi' = Phi - k`);
* **`caseII_step`**: for `(2h+1) gamma = 2 pi`, `h >= 2`, `gamma + delta = pi` and every `A : PolyU gamma delta` there is `A' : PolyU gamma delta` (`A` minus a small spiral polygon `D` on its side) with
  `sum p' = sum p + k`, `sum r' = sum r + 2 k` and `TrapDec (Reg A') j -> TrapDec (Reg A) (j + k)`;
* **`caseII_induction`**: every `A : PolyU gamma delta` with `sum p = sum r + s k` has a `TrapDec` (induction on `s`; base `Wk53.lemma8`).
The angle `gamma` of this case is `2 pi / k < pi / 2`, so `gamma != pi / 2` holds.
-/

namespace Erdos634.Draft.Wk64

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk53
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk38 (TrapDec)
open Erdos634.Draft.Wk61 (extVL)
open Erdos634.Draft.Wk62 (PolyU)
open Erdos634.Draft.Wk63

noncomputable def pD (h x : ℕ) : ℕ := if x = 1 then 2 else if 3 ≤ x ∧ x ≤ 2 * h + 1 then 1 else 0
noncomputable def rD (h x : ℕ) : ℕ := if 3 ≤ x ∧ x ≤ 2 * h + 1 then 2 else 1

noncomputable def pextD (n h : ℕ) (p : Fin n → ℕ) (j : ℕ) : ℕ := if j < n then lnat p j else pD h (j - n)
noncomputable def rextD (n h : ℕ) (r : Fin n → ℕ) (j : ℕ) : ℕ := if j < n then lnat r j else rD h (j - n)

theorem pextD_add (n h : ℕ) (p : Fin n → ℕ) (x : ℕ) : pextD n h p (n + x) = pD h x := by
  unfold pextD; rw [if_neg (by omega), Nat.add_sub_cancel_left]
theorem rextD_add (n h : ℕ) (r : Fin n → ℕ) (x : ℕ) : rextD n h r (n + x) = rD h x := by
  unfold rextD; rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem sum_pD (h : ℕ) (hh : 2 ≤ h) : ∑ x ∈ Finset.range (2 * h + 3), pD h x = 2 * h + 1 := by
  have e : ∀ x, pD h x = (if x = 1 then 2 else 0) + (if 3 ≤ x ∧ x ≤ 2 * h + 1 then 1 else 0) := by
    intro x; unfold pD; split_ifs <;> omega
  simp only [e, Finset.sum_add_distrib]
  have h1 : ∑ x ∈ Finset.range (2 * h + 3), (if x = 1 then 2 else 0) = 2 := by
    rw [Finset.sum_ite_eq' (Finset.range (2 * h + 3)) 1 (fun _ => 2)]
    rw [if_pos (Finset.mem_range.2 (by omega))]
  have h2 : ∑ x ∈ Finset.range (2 * h + 3), (if 3 ≤ x ∧ x ≤ 2 * h + 1 then 1 else 0) = 2 * h - 1 := by
    rw [Finset.sum_boole]
    have : (Finset.range (2 * h + 3)).filter (fun x => 3 ≤ x ∧ x ≤ 2 * h + 1) = Finset.Icc 3 (2 * h + 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [this, Nat.card_Icc]
    simp only [Nat.cast_id]
    omega
  rw [h1, h2]; omega

theorem sum_rD (h : ℕ) (hh : 2 ≤ h) : ∑ x ∈ Finset.range (2 * h + 3), rD h x = 2 * (2 * h + 1) := by
  have e : ∀ x, rD h x = 1 + (if 3 ≤ x ∧ x ≤ 2 * h + 1 then 1 else 0) := by
    intro x; unfold rD; split_ifs <;> omega
  simp only [e, Finset.sum_add_distrib]
  have h2 : ∑ x ∈ Finset.range (2 * h + 3), (if 3 ≤ x ∧ x ≤ 2 * h + 1 then 1 else 0) = 2 * h - 1 := by
    rw [Finset.sum_boole]
    have : (Finset.range (2 * h + 3)).filter (fun x => 3 ≤ x ∧ x ≤ 2 * h + 1) = Finset.Icc 3 (2 * h + 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [this, Nat.card_Icc]
    simp only [Nat.cast_id]
    omega
  rw [h2]; simp; omega

theorem sum_pextD (n h : ℕ) (hh : 2 ≤ h) (p : Fin n → ℕ) :
    ∑ j : Fin (n + (2 * h + 1) + 2), pextD n h p j.val = ∑ j : Fin n, p j + (2 * h + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => pextD n h p j) (n + (2 * h + 1) + 2)]
  refine (Finset.sum_range_add (fun j => pextD n h p j) n (2 * h + 1 + 2)).trans ?_
  have h1 : ∑ x ∈ Finset.range n, pextD n h p x = ∑ j : Fin n, p j := by
    rw [← sum_lnat p]
    exact Finset.sum_congr rfl (fun x hx => by unfold pextD; rw [if_pos (Finset.mem_range.mp hx)])
  have h2 : ∑ x ∈ Finset.range (2 * h + 1 + 2), pextD n h p (n + x) = 2 * h + 1 := by
    rw [show 2 * h + 1 + 2 = 2 * h + 3 from rfl, ← sum_pD h hh]
    exact Finset.sum_congr rfl (fun x _ => pextD_add n h p x)
  rw [h1, h2]

theorem sum_rextD (n h : ℕ) (hh : 2 ≤ h) (r : Fin n → ℕ) :
    ∑ j : Fin (n + (2 * h + 1) + 2), rextD n h r j.val = ∑ j : Fin n, r j + 2 * (2 * h + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => rextD n h r j) (n + (2 * h + 1) + 2)]
  refine (Finset.sum_range_add (fun j => rextD n h r j) n (2 * h + 1 + 2)).trans ?_
  have h1 : ∑ x ∈ Finset.range n, rextD n h r x = ∑ j : Fin n, r j := by
    rw [← sum_lnat r]
    exact Finset.sum_congr rfl (fun x hx => by unfold rextD; rw [if_pos (Finset.mem_range.mp hx)])
  have h2 : ∑ x ∈ Finset.range (2 * h + 1 + 2), rextD n h r (n + x) = 2 * (2 * h + 1) := by
    rw [show 2 * h + 1 + 2 = 2 * h + 3 from rfl, ← sum_rD h hh]
    exact Finset.sum_congr rfl (fun x _ => rextD_add n h r x)
  rw [h1, h2]

theorem pextD_ne_rextD (n h : ℕ) (p r : Fin n → ℕ) (hne : ∀ j, p j ≠ r j) {j : ℕ} :
    pextD n h p j ≠ rextD n h r j := by
  unfold pextD rextD
  by_cases h1 : j < n
  · rw [if_pos h1, if_pos h1, lnat_lt p h1, lnat_lt r h1]; exact hne ⟨j, h1⟩
  · rw [if_neg h1, if_neg h1]
    unfold pD rD
    split_ifs <;> omega

theorem caseII_step (γ δ : ℝ) (hs : γ + δ = Real.pi) {h : ℕ} (hh : 2 ≤ h) (hkγ : ((2 * h + 1 : ℕ) : ℝ) * γ = 2 * Real.pi)
    (A : PolyU γ δ) :
    ∃ A' : PolyU γ δ, ∑ j, A'.p j = ∑ j, A.p j + (2 * h + 1) ∧ ∑ j, A'.r j = ∑ j, A.r j + 2 * (2 * h + 1) ∧
      ∀ j : ℕ, TrapDec γ δ (loopRegion A'.P) j → TrapDec γ δ (loopRegion A.P) (j + (2 * h + 1)) := by
  have H : DD h γ 1 1 := ⟨hh, hkγ, one_pos, le_rfl⟩
  have hn3 : 3 ≤ A.N := A.P.three_le
  obtain ⟨s, hs0, u, hu, O, d, Q, P', hd, hv0, hvn, hQ, hP'v, ⟨xa, xb, hxb, hxab, hxa, hW0, hWl, hxaS, hxbS⟩, hccw', hshoe, htr⟩ :=
    trapDec_D_surgery A.P A.ccw H δ
  have Hs := DD_scale H hs0
  have hg : ∀ j : Fin (A.N + (2 * h + 1) + 2), P'.v j = extVL A.P (gW Q) j.val := fun j => congrFun hP'v j
  have hsa : (Sv (s * 1) (s * 1) γ 0).1 < d := by rw [← hxaS]; exact hxa
  have hsb : -d < (Sv (s * 1) (s * 1) γ 1).1 := by rw [← hxbS]; exact hxb
  have hg0 : 0 < γ := Hs.gpos
  have hang : ∀ j : Fin (A.N + (2 * h + 1) + 2),
      intAngle P'.v j = (pextD A.N h A.p j.val : ℝ) * δ + (rextD A.N h A.r j.val : ℝ) * γ := by
    rintro ⟨i, hi⟩
    show intAngle P'.v ⟨i, hi⟩ = (pextD A.N h A.p i : ℝ) * δ + (rextD A.N h A.r i : ℝ) * γ
    rcases (by omega : i < A.N ∨ i = A.N ∨ i = A.N + 1 ∨ i = A.N + 2 ∨ (A.N + 3 ≤ i ∧ i ≤ A.N + 2 * h + 1) ∨
      i = A.N + 2 * h + 2) with h1 | h2 | h3 | h4 | ⟨h5, h6⟩ | h7
    · rw [ang_old_gen A.P hn3 (gW Q) P'.v hg O hd hv0 hvn hxb hxa hW0 hWl h1, A.ang ⟨i, h1⟩]
      unfold pextD rextD
      rw [if_pos h1, if_pos h1, lnat_lt A.p h1, lnat_lt A.r h1]
    · subst h2
      rw [ang_D_S1 Hs hu O A.P hn3 hv0 hvn Q hQ P'.v hg hsa]
      have e1 := pextD_add A.N h A.p 0
      have e2 := rextD_add A.N h A.r 0
      rw [Nat.add_zero] at e1 e2
      rw [e1, e2]
      unfold pD rD
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      push_cast; ring
    · subst h3
      rw [ang_D_Q1 Hs hu O A.P hn3 Q hQ P'.v hg, pextD_add A.N h A.p 1, rextD_add A.N h A.r 1]
      unfold pD rD
      rw [if_pos rfl, if_neg (by omega)]
      push_cast; linarith
    · subst h4
      rw [ang_D_QK Hs hu O A.P hn3 Q hQ P'.v hg, pextD_add A.N h A.p 2, rextD_add A.N h A.r 2]
      unfold pD rD
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      push_cast; ring
    · obtain ⟨j, rfl⟩ : ∃ j, i = A.N + j := ⟨i - A.N, by omega⟩
      rw [ang_D_S Hs hu O A.P hn3 Q hQ P'.v hg (j := j) (by omega) (by omega), pextD_add A.N h A.p j, rextD_add A.N h A.r j]
      unfold pD rD
      rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
      push_cast; linarith
    · subst h7
      rw [ang_D_S2 Hs hu O A.P hn3 hv0 Q hQ P'.v hg hsb, show A.N + 2 * h + 2 = A.N + (2 * h + 2) by ring,
        pextD_add A.N h A.p (2 * h + 2), rextD_add A.N h A.r (2 * h + 2)]
      unfold pD rD
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      push_cast; ring
  let A' : PolyU γ δ :=
    { N := A.N + (2 * h + 1) + 2
      inst := inferInstance
      P := P'
      ccw := hccw'
      p := fun j => pextD A.N h A.p j.val
      r := fun j => rextD A.N h A.r j.val
      ang := hang
      pne := fun j => pextD_ne_rextD A.N h A.p A.r A.pne }
  refine ⟨A', sum_pextD A.N h hh A.p, sum_rextD A.N h hh A.r, ?_⟩
  intro j hj
  exact htr j hj

theorem caseII_induction (γ δ : ℝ) (hγ0 : 0 < γ) (hδ0 : 0 < δ) (hs : γ + δ = Real.pi) {h : ℕ} (hh : 2 ≤ h)
    (hkγ : ((2 * h + 1 : ℕ) : ℝ) * γ = 2 * Real.pi) :
    ∀ s : ℕ, ∀ A : PolyU γ δ, ∑ j, A.p j = ∑ j, A.r j + s * (2 * h + 1) → ∃ j, TrapDec γ δ (loopRegion A.P) j := by
  have hne : γ ≠ Real.pi / 2 := by
    intro he
    have h2 : (2 : ℝ) ≤ h := by exact_mod_cast hh
    rw [he] at hkγ
    push_cast at hkγ
    nlinarith [Real.pi_pos]
  intro s
  induction s with
  | zero =>
    intro A hA
    simp only [zero_mul, add_zero] at hA
    exact Erdos634.Draft.Wk53.lemma8 γ δ hγ0 hδ0 hs hne (A.toG hA)
  | succ s ih =>
    intro A hA
    obtain ⟨A', hp, hr, htr⟩ := caseII_step γ δ hs hh hkγ A
    have : ∑ j, A'.p j = ∑ j, A'.r j + s * (2 * h + 1) := by
      rw [hp, hr]
      have : (s + 1) * (2 * h + 1) = s * (2 * h + 1) + (2 * h + 1) := by ring
      rw [this] at hA
      omega
    obtain ⟨j, hj⟩ := ih A' this
    exact ⟨j + (2 * h + 1), htr j hj⟩

end Erdos634.Draft.Wk64
