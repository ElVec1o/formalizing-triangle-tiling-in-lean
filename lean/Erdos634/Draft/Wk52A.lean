import Erdos634.Draft.Wk51S

/-!
# Wk52A: Fin bookkeeping for the simplicity of a polygon given by natural-number vertex data (DCG 19 Lemma 7, atom R5s, part F glue)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
No geometry here.  For `w : N -> Plane` and `n >= 3`, with the cyclic successor `nx n k` (`k + 1`, or `0` for `k = n - 1`):
* `simpleLoop_of_nat`: adjacent edges `k`, `nx n k` meet exactly in `w (nx n k)`, and edges `k < l` with `k + 2 <= l` and `(k, l) != (0, n - 1)` are disjoint, for all `k, l < n`,
  give a `SimpleLoop n` with vertex function `fun j => w j.val`.
* `inj_simple`: a `SimpleLoop n` with `4 <= n` has injective vertex function (`LaczFormal4E.inj_fin`).
* `edges_0_last_meet` (control): the clause `(k, l) != (0, n - 1)` cannot be dropped: edges `0` and `n - 1` always meet.
-/

namespace Erdos634.Draft.Wk52

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4E

/-- the cyclic successor of a natural index modulo `n` -/
def nx (n k : ℕ) : ℕ := if k + 1 < n then k + 1 else 0

theorem fin_val_succ {n : ℕ} [NeZero n] (h2 : 2 ≤ n) (j : Fin n) : (j + 1).val = nx n j.val := by
  unfold nx
  exact Erdos634.Draft.Wk50.fin_nx h2 j

theorem simpleLoop_of_nat (w : ℕ → Plane) {n : ℕ} [NeZero n] (h3 : 3 ≤ n)
    (hadj : ∀ k, k < n → segment ℝ (w k) (w (nx n k)) ∩ segment ℝ (w (nx n k)) (w (nx n (nx n k))) = {w (nx n k)})
    (hna : ∀ k l, k < l → l < n → k + 2 ≤ l → ¬ (k = 0 ∧ l = n - 1) →
      Disjoint (segment ℝ (w k) (w (nx n k))) (segment ℝ (w l) (w (nx n l)))) :
    ∃ P : SimpleLoop n, P.v = fun j : Fin n => w j.val := by
  have h2 : 2 ≤ n := by omega
  refine ⟨⟨fun j => w j.val, h3, ?_, ?_⟩, rfl⟩
  · intro i j hji hj1 hj2
    have e1 : (i + 1).val = nx n i.val := fin_val_succ h2 i
    have e2 : (j + 1).val = nx n j.val := fin_val_succ h2 j
    show Disjoint (segment ℝ (w i.val) (w (i + 1).val)) (segment ℝ (w j.val) (w (j + 1).val))
    rw [e1, e2]
    have hne : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
    have hi := i.isLt
    have hj := j.isLt
    have n1 : j.val ≠ nx n i.val := fun h => hj1 (Fin.ext (by rw [e1]; exact h))
    have n2 : (j + 1).val ≠ i.val := fun h => hj2 (Fin.ext h)
    rw [e2] at n2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : nx n i.val = i.val + 1 := by unfold nx; rw [if_pos (by omega)]
      rw [this] at n1
      refine hna i.val j.val hlt hj (by omega) ?_
      rintro ⟨a, b⟩
      apply n2
      unfold nx
      rw [if_neg (by omega)]; omega
    · have : nx n j.val = j.val + 1 := by unfold nx; rw [if_pos (by omega)]
      rw [this] at n2
      refine (hna j.val i.val hlt hi (by omega) ?_).symm
      rintro ⟨a, b⟩
      apply n1
      unfold nx
      rw [if_neg (by omega)]; omega
  · intro i
    have e1 : (i + 1).val = nx n i.val := fin_val_succ h2 i
    have e3 : i + 2 = (i + 1) + 1 := by rw [add_assoc, one_add_one_eq_two]
    have e2 : (i + 2).val = nx n (nx n i.val) := by rw [e3, fin_val_succ h2 (i + 1), e1]
    show segment ℝ (w i.val) (w (i + 1).val) ∩ segment ℝ (w (i + 1).val) (w (i + 2).val) = {w (i + 1).val}
    rw [e1, e2]
    exact hadj i.val i.isLt

theorem inj_simple {n : ℕ} [NeZero n] (P : SimpleLoop n) (h4 : 4 ≤ n) : Function.Injective P.v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' P.three_le
  exact fun a b h => inj_fin P (by omega) a b h

/-- control: the first and the last edge of any closed polygon share the vertex `w 0` -/
theorem edges_0_last_meet (w : ℕ → Plane) {n : ℕ} (h2 : 2 ≤ n) :
    ¬ Disjoint (segment ℝ (w 0) (w (nx n 0))) (segment ℝ (w (n - 1)) (w (nx n (n - 1)))) := by
  intro hd
  have e : nx n (n - 1) = 0 := by unfold nx; rw [if_neg (by omega)]
  rw [e] at hd
  exact Set.disjoint_left.1 hd (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)

end Erdos634.Draft.Wk52
