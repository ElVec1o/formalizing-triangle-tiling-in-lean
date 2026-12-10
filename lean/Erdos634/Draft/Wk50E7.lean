import Erdos634.Draft.Wk50E6

/-!
# Wk50E7: the angles, the 0-1 sequence and `half` of the reduced polygon `A'` (DCG 19 Lemma 7, atoms R3a/R3b closed)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
For `H : RedOK B y t m` (a normalised admissible `B` with `B.cl = false :: true :: y :: t`, `m >= 1`, and the two clearance inequalities) the vertex function `newVF B m` of the
reduced polygon `A'` on `Fin (nn B m)` (`nn B m = N - 2 + 2 m`) satisfies:
* `newVF_ang`: every interior angle is one of `gamma, gamma + pi, delta, delta + pi` (the print: "A' has angles `gamma`, `delta`" after the reduction), position by position;
* `cl_newVF`: `List.ofFn (cls delta (newVF B m)) = blk false m ++ (y :: t)`, i.e. the print's sequence `1, 0, 1, 0, ..., 1, 0, eps_{i+2}, ...` (exactly the shape demanded by `RedHyp'`);
* `half_newVF`: exactly half of the vertices are of class 0, the `half` field of `Adm`.
What remains for `RedHyp'` is then geometric only: `A'` is a `SimpleLoop`, counterclockwise (`0 < shoe`), and the region identity with the strip (atoms R4, R5s, R6, R7).
-/

namespace Erdos634.Draft.Wk50

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49

theorem cornerOK_all {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) (j : Fin (nn B m)) :
    CornerOK B m y t j.val (if j.val = 0 then nn B m - 1 else j.val - 1) (if j.val + 1 < nn B m then j.val + 1 else 0) := by
  have hm := H.hm
  have hnn := nn_ge B m
  have hk := j.isLt
  generalize hkk : j.val = k at hk ⊢
  have hcases : k = 0 ∨ (1 ≤ k ∧ k + 2 ≤ 2 * m) ∨ k + 1 = 2 * m ∨ k = 2 * m ∨ (2 * m < k ∧ k + 1 < nn B m) ∨ k + 1 = nn B m := by omega
  rcases hcases with h0 | ⟨h1, h2⟩ | h3 | h4 | ⟨h5, h6⟩ | h7
  · subst h0
    simp only [if_true, show (0 : ℕ) + 1 < nn B m from by omega]
    exact corner_U1 H
  · rcases Nat.even_or_odd' k with ⟨i, hi | hi⟩
    · -- even: X_i
      subst hi
      have : ¬ (2 * i = 0) := by omega
      simp only [this, if_false, show 2 * i + 1 < nn B m from by omega, if_true]
      exact corner_X H (by omega) (by omega)
    · subst hi
      have : ¬ (2 * i + 1 = 0) := by omega
      simp only [this, if_false, show 2 * i + 1 + 1 < nn B m from by omega, if_true, Nat.add_sub_cancel]
      exact corner_W H (by omega)
  · have e : k = 2 * m - 1 := by omega
    subst e
    have : ¬ (2 * m - 1 = 0) := by omega
    simp only [this, if_false, show 2 * m - 1 + 1 < nn B m from by omega, if_true]
    rw [show 2 * m - 1 - 1 = 2 * m - 2 by omega, show 2 * m - 1 + 1 = 2 * m by omega]
    exact corner_U2 H
  · subst h4
    have : ¬ (2 * m = 0) := by omega
    simp only [this, if_false, show 2 * m + 1 < nn B m from by omega, if_true]
    exact corner_D H
  · have : ¬ (k = 0) := by omega
    simp only [this, if_false, h6, if_true]
    exact corner_E H h5 h6
  · have : ¬ (k = 0) := by omega
    have h8 : ¬ (k + 1 < nn B m) := by omega
    simp only [this, if_false, h8]
    have e : k = nn B m - 1 := by omega
    subst e
    rw [show nn B m - 1 - 1 = nn B m - 2 by omega]
    exact corner_F H

theorem newVF_ang {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) (j : Fin (nn B m)) :
    Four γ δ (intAngle (newVF B m) j) ∧ (blk false m ++ (y :: t))[j.val]? = some (cls δ (newVF B m) j) := by
  have h := cornerOK_all H j
  unfold CornerOK at h
  rw [← ang_newVF_eq] at h
  exact ⟨h.1, by rw [h.2]; rfl⟩

theorem len_blk_cons {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) :
    (blk false m ++ (y :: t)).length = nn B m := by
  have hcl := congrArg List.length H.hcl
  simp only [PolyA.cl, List.length_ofFn, List.length_cons] at hcl
  rw [List.length_append, blk_len, List.length_cons]
  unfold nn; omega

theorem cl_newVF {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) :
    List.ofFn (cls δ (newVF B m)) = blk false m ++ (y :: t) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < nn B m
  · rw [List.getElem?_ofFn]
    rw [dif_pos hk]
    exact ((newVF_ang H ⟨k, hk⟩).2).symm
  · rw [List.getElem?_ofFn, dif_neg hk]
    rw [List.getElem?_eq_none (by rw [len_blk_cons H]; omega)]

theorem half_newVF {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) :
    (Finset.univ.filter fun j => cls δ (newVF B m) j = false).card * 2 = nn B m := by
  have hb : bal (blk false m ++ (y :: t)) := bal_red (c0 := y :: t) (by rw [← H.hcl]; exact B.bal)
  rw [← count_ofFn_eq, cl_newVF H]
  have h1 := List.count_false_add_count_true (blk false m ++ (y :: t))
  rw [len_blk_cons H] at h1
  unfold bal at hb
  omega

/-- the angles of `A'` are the four values (all `j`), as `Adm.ang` wants -/
theorem newVF_ang_four {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) (j : Fin (nn B m)) :
    intAngle (newVF B m) j = γ ∨ intAngle (newVF B m) j = γ + Real.pi ∨ intAngle (newVF B m) j = δ ∨ intAngle (newVF B m) j = δ + Real.pi :=
  (newVF_ang H j).1

end Erdos634.Draft.Wk50
