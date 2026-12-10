import Mathlib
import Erdos634.Draft.Wk25W01Aux

/-!
# Positive shoelace sum implies winding values in `{0,1}`  (the orientation sign of a simple loop is the sign of its signed area)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3; DCG 19 (1998), Thm 4), Beeson-Zhang.

`shoe_pos_of_W01`: for an injective `SimpleLoop` whose winding number takes only the values `0, 1` off the polygon, the shoelace sum
`∑ (x_i y_{i+1} - x_{i+1} y_i)` is POSITIVE.  Proof: strong induction on the number of vertices along the ear/diagonal machinery of the corpus
(`ear_or_split`): normalise the lexicographic minimum to index `0`; empty ear: `shoe P = shoe Q + oriP ear` and the cut loop `Q` again has winding values
in `{0,1}` (`W01_cut`); split: `shoe P = shoe P1 + shoe P2` and both pieces have winding values in `{0,1}` (`windP1_01`, `windP2_01`).

`W01_of_shoe_pos`: the converse for a `SimpleLoop` with `0 < shoe`: by the Jordan-type dichotomy (`simple_wind_dichotomy_plane`) the winding values are `{0, σ}`,
`σ = ±1`; `σ = -1` would make the reversed loop satisfy `W01`, hence `shoe (reversed) = - shoe > 0`.  So for a positively oriented simple loop (the field
`SimplePoly.ccw`) the winding number is `0` or `+1`.
-/

namespace Erdos634.Draft.Wk25ShoeW01

open scoped Classical Fin.NatCast
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk25Shoe Erdos634.Draft.Wk25W01Aux
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP)

theorem exists_normal {m : ℕ} (P : SimpleLoop (m + 3)) :
    ∃ P0 : SimpleLoop (m + 3), shoe P0.v = shoe P.v ∧ (Function.Injective P.v → Function.Injective P0.v) ∧
      (W01 P.v → W01 P0.v) ∧
      ∀ j : Fin (m + 3), (P0.v 0) 0 < (P0.v j) 0 ∨ ((P0.v 0) 0 = (P0.v j) 0 ∧ (P0.v 0) 1 ≤ (P0.v j) 1) := by
  obtain ⟨i0, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : Fin (m + 3) => toLex (P.v i 0, P.v i 1)) ⟨0, Finset.mem_univ _⟩
  refine ⟨rotLoop P i0, shoe_rot P.v i0, fun h a b hab => ?_, fun h z hz => ?_, fun j => ?_⟩
  · exact add_right_cancel (h (show P.v (a + i0) = P.v (b + i0) from hab))
  · rw [edgeSetP_rot] at hz
    rw [windP_rot]
    exact h z hz
  · have := hmin (j + i0) (Finset.mem_univ _)
    rw [Prod.Lex.le_iff] at this
    show P.v (0 + i0) 0 < P.v (j + i0) 0 ∨ (P.v (0 + i0) 0 = P.v (j + i0) 0 ∧ P.v (0 + i0) 1 ≤ P.v (j + i0) 1)
    rw [zero_add]
    simpa using this

theorem P1_inj {m t : ℕ} {P : SimpleLoop (m + 3)} (H : SplitHyp P t) : Function.Injective (P1 H).v := by
  have ht1 := H.ht1
  have ht2 := H.ht2
  have hv : ∀ j : Fin (t + 1), (P1 H).v j = VNL P j.val := fun j => by
    show f1 P t j.val = _; exact f1_lt P t j.val (by have := j.isLt; omega)
  intro a b h
  rw [hv, hv] at h
  exact Fin.ext (VNL_inj P H.hm _ _ (by have := a.isLt; omega) (by have := b.isLt; omega) h)

theorem P2_inj {m t : ℕ} {P : SimpleLoop (m + 3)} (H : SplitHyp P t) (r : ℕ) (hr : t + r = m + 3) :
    Function.Injective (P2 H r hr).v := by
  have ht1 := H.ht1
  have ht2 := H.ht2
  have hv : ∀ j : Fin (r + 1), (P2 H r hr).v j = VNL P (t + j.val) := fun j => by
    show f2 P t r j.val = _; exact f2_lt P t r j.val (by have := j.isLt; omega)
  intro a b h
  rw [hv, hv] at h
  have ha := a.isLt
  have hb := b.isLt
  apply Fin.ext
  by_cases ha' : t + a.val = m + 3 <;> by_cases hb' : t + b.val = m + 3
  · omega
  · rw [ha', VNL_m3] at h
    have := VNL_inj P H.hm 0 (t + b.val) (by omega) (by omega) h
    omega
  · rw [hb', VNL_m3] at h
    have := VNL_inj P H.hm (t + a.val) 0 (by omega) (by omega) h
    omega
  · have := VNL_inj P H.hm (t + a.val) (t + b.val) (by omega) (by omega) h
    omega

theorem shoe_pos_of_W01 : ∀ m : ℕ, ∀ P : SimpleLoop (m + 3), Function.Injective P.v → W01 P.v → 0 < shoe P.v := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro P hinj hW
  obtain ⟨P0, hsh0, hinj0', hW0', hlexF⟩ := exists_normal P
  rw [← hsh0]
  have hinj0 := hinj0' hinj
  have hW0 := hW0' hW
  have hlexN : ∀ j : ℕ, j < m + 3 → (VNL P0 0) 0 < (VNL P0 j) 0 ∨ ((VNL P0 0) 0 = (VNL P0 j) 0 ∧ (VNL P0 0) 1 ≤ (VNL P0 j) 1) := by
    intro j _; exact hlexF (j : Fin (m + 3))
  have hA := lex_ear_pos P0 hinj0 hW0 hlexN
  have hA' := hA
  rw [VN_lastL, VN_zeroL, VN_oneL] at hA'
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 := shoe_ear P0.v
    have h2 : shoe (fun j : Fin (0 + 2) => P0.v j.succ) = 0 := shoe_two _
    linarith
  · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rcases ear_or_split P0 hm hA with hemp | ⟨t, H⟩
    · have hleft : ∀ i : Fin (m' + 1 + 3), (VNL P0 0) 0 ≤ (P0.v i) 0 := by
        intro i
        rw [VN_zeroL]
        rcases hlexF i with h | ⟨h, _⟩
        · exact h.le
        · exact h.le
      have hWQ := W01_cut hm P0 hA hleft hemp hW0
      have hinjQ : Function.Injective (cutLoop P0 hm hA hemp).v := fun a b h => Fin.succ_injective _ (hinj0 h)
      have hQ := ih m' (by omega) (cutLoop P0 hm hA hemp) hinjQ hWQ
      have h1 := shoe_ear P0.v
      have h3 : shoe (cutLoop P0 hm hA hemp).v = shoe (fun j : Fin (m' + 1 + 2) => P0.v j.succ) := rfl
      linarith
    · have ht1 := H.ht1
      have ht2 := H.ht2
      obtain ⟨r, hr⟩ : ∃ r, t + r = m' + 1 + 3 := ⟨m' + 1 + 3 - t, by omega⟩
      have hsh := shoe_split H r hr
      have hinj1 := P1_inj H
      have hinj2 := P2_inj H r hr
      obtain ⟨a, ha⟩ : ∃ a, t = a + 2 := ⟨t - 2, by omega⟩
      obtain ⟨b, hb⟩ : ∃ b, r = b + 2 := ⟨r - 2, by omega⟩
      subst ha
      subst hb
      have h1 := ih a (by omega) (P1 H) hinj1 (windP1_01 H hlexN)
      have h2 := ih b (by omega) (P2 H (b + 2) hr) hinj2 (windP2_01 H (b + 2) hr hlexN)
      linarith

/-- general `n ≥ 3` form. -/
theorem shoe_pos_of_W01' {n : ℕ} [NeZero n] (hn : 3 ≤ n) (P : SimpleLoop n) (hinj : Function.Injective P.v) (hW : W01 P.v) :
    0 < shoe P.v := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact shoe_pos_of_W01 m P hinj hW

/-- **Orientation sign = sign of the signed area.**  A simple loop with injective vertices and positive shoelace sum has winding numbers in `{0,1}`. -/
theorem W01_of_shoe_pos {n : ℕ} [NeZero n] (hn : 3 ≤ n) (P : SimpleLoop n) (hinj : Function.Injective P.v) (hA : 0 < shoe P.v) :
    W01 P.v := by
  obtain ⟨σ, hσ, hd⟩ := Erdos634.Draft.LaczFormal.WN.simple_wind_dichotomy_plane (simplePolyP_of_loop P) hinj hn
  rcases hσ with rfl | rfl
  · intro z hz
    rcases hd z hz with h | h
    · exact Or.inl h
    · exact Or.inr h
  · exfalso
    have hinjR : Function.Injective (revLoop P).v := fun a b h => neg_injective (hinj h)
    have hWR : W01 (revLoop P).v := by
      intro z hz
      rw [edgeSetP_rev] at hz
      rw [windP_rev P z hz]
      rcases hd z hz with h | h
      · left; rw [h]; norm_num
      · right; rw [h]; norm_num
    have := shoe_pos_of_W01' hn (revLoop P) hinjR hWR
    have e : shoe (revLoop P).v = - shoe P.v := shoe_rev P.v
    linarith

end Erdos634.Draft.Wk25ShoeW01

#print axioms Erdos634.Draft.Wk25ShoeW01.shoe_pos_of_W01
#print axioms Erdos634.Draft.Wk25ShoeW01.W01_of_shoe_pos
