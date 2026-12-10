import Mathlib
import Erdos634.Draft.LaczFormalDCG19Ear97

/-!
# The shoelace sum of a vertex loop: rotation, reversal, ear cut, diagonal split

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3; DCG 19 (1998), Thm 4), Beeson-Zhang.

`shoe f = ∑ i, (f i 0 * f (i+1) 1 - f (i+1) 0 * f i 1)`, the expression of the field `SimplePoly.ccw`.
Algebra only, no geometry:
* `shoe_rot`: invariant under rotation of the vertex list;  `shoe_rev`: changes sign under reversal;
* `shoe_ear`: ear cut, `shoe f = shoe (f ∘ succ) + oriP (f last) (f 0) (f 1)`;
* `shoe_two`: a loop on two vertices has shoelace sum `0`;
* `shoe_split`: for a diagonal split `P = P1 ∪ P2` of the corpus (`SplitHyp`), `shoe P = shoe P1 + shoe P2`.
-/

namespace Erdos634.Draft.Wk25Shoe

open scoped Classical Fin.NatCast
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E

/-- cross product of two position vectors. -/
def cc (a b : Plane) : ℝ := a 0 * b 1 - b 0 * a 1

/-- the shoelace sum (twice the signed area) of a vertex loop. -/
noncomputable def shoe {n : ℕ} [NeZero n] (f : Fin n → Plane) : ℝ := ∑ i, cc (f i) (f (i + 1))

theorem cc_anti (a b : Plane) : cc b a = - cc a b := by unfold cc; ring

theorem oriP_cc (a b c : Plane) : oriP a b c = cc a b + cc b c + cc c a := by unfold oriP cc; ring

theorem shoe_rot {n : ℕ} [NeZero n] (f : Fin n → Plane) (s : Fin n) : shoe (fun i => f (i + s)) = shoe f := by
  unfold shoe
  refine Fintype.sum_equiv (Equiv.addRight s) _ _ (fun i => ?_)
  show cc (f (i + s)) (f (i + 1 + s)) = cc (f (i + s)) (f (i + s + 1))
  rw [add_right_comm]

theorem shoe_rev {n : ℕ} [NeZero n] (f : Fin n → Plane) : shoe (fun i => f (-i)) = - shoe f := by
  unfold shoe
  rw [← Finset.sum_neg_distrib]
  let e : Fin n ≃ Fin n := (Equiv.neg _).trans (Equiv.subRight 1)
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  show cc (f (-i)) (f (-(i + 1))) = - cc (f (-i - 1)) (f (-i - 1 + 1))
  have h1 : -(i + 1) = -i - 1 := by abel
  rw [sub_add_cancel, h1]
  exact cc_anti (f (-i - 1)) (f (-i))

theorem shoe_two (f : Fin 2 → Plane) : shoe f = 0 := by
  unfold shoe
  rw [Fin.sum_univ_two]
  have h : ((1 : Fin 2) + 1) = 0 := rfl
  have h' : ((0 : Fin 2) + 1) = 1 := rfl
  rw [h, h', cc_anti (f 1) (f 0)]
  try ring

theorem shoe_ear {m : ℕ} (f : Fin (m + 3) → Plane) :
    shoe f = shoe (fun j : Fin (m + 2) => f j.succ) + oriP (f (Fin.last _)) (f 0) (f 1) := by
  have hcan : cc (f (Fin.last _)) (f 1) + cc (f 1) (f (Fin.last _)) = 0 := by rw [cc_anti (f 1) (f (Fin.last _))]; ring
  have key : ∑ i : Fin (m + 3), cc (f i) (f (i + 1)) =
      ∑ j : Fin (m + 2), cc (f j.succ) (f (j + 1).succ) + (cc (f (Fin.last _)) (f 0) + cc (f 0) (f 1) + cc (f 1) (f (Fin.last _))) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := m + 1)]
    have h2 : ∀ j : Fin (m + 1), (j.castSucc.succ : Fin (m + 3)) + 1 = j.succ.succ := by
      intro j; ext; simp [Fin.val_add]; omega
    have h3 : ∀ j : Fin (m + 1), (j.castSucc : Fin (m + 2)) + 1 = j.succ := by
      intro j; ext; simp
    simp only [h2, h3, Fin.succ_last, Fin.last_add_one, Fin.succ_zero_eq_one, zero_add]
    linarith [hcan]
  unfold shoe
  rw [key, oriP_cc]
  try ring

/-! ## the diagonal split -/

theorem shoe_seq {k : ℕ} [NeZero k] (hk : 2 ≤ k) (g : ℕ → Plane) (hper : Function.Periodic g k) :
    shoe (fun i : Fin k => g i.val) = ∑ j ∈ Finset.range k, cc (g j) (g (j + 1)) := by
  unfold shoe
  rw [← Fin.sum_univ_eq_sum_range (fun j => cc (g j) (g (j + 1))) k]
  apply Finset.sum_congr rfl
  intro i _
  show cc (g i.val) (g (i + 1).val) = cc (g i.val) (g (i.val + 1))
  rw [fin_val_add_one hk i, hper.map_mod_nat]

theorem shoe_VNL {m : ℕ} (P : SimpleLoop (m + 3)) :
    shoe P.v = ∑ j ∈ Finset.range (m + 3), cc (VNL P j) (VNL P (j + 1)) := by
  unfold shoe
  rw [← Fin.sum_univ_eq_sum_range (fun j => cc (VNL P j) (VNL P (j + 1))) (m + 3)]
  apply Finset.sum_congr rfl
  intro i _
  have e1 : VNL P i.val = P.v i := by unfold VNL; rw [Fin.cast_val_eq_self]
  have e2 : VNL P (i.val + 1) = P.v (i + 1) := by unfold VNL; push_cast; try rfl
  rw [e1, e2]

theorem shoe_split {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) (r : ℕ) (hr : t + r = m + 3) :
    shoe P.v = shoe (P1 H).v + shoe (P2 H r hr).v := by
  have ht1 := H.ht1
  have ht2 := H.ht2
  have hP1 : shoe (P1 H).v = ∑ j ∈ Finset.range (t + 1), cc (f1 P t j) (f1 P t (j + 1)) :=
    shoe_seq (k := t + 1) (by omega) (f1 P t) (f1_per P t)
  have hP2 : shoe (P2 H r hr).v = ∑ j ∈ Finset.range (r + 1), cc (f2 P t r j) (f2 P t r (j + 1)) :=
    shoe_seq (k := r + 1) (by omega) (f2 P t r) (f2_per P t r)
  rw [hP1, hP2, Finset.sum_range_succ, Finset.sum_range_succ, shoe_VNL]
  have e0 : ∑ j ∈ Finset.range (t + r), cc (VNL P j) (VNL P (j + 1)) = ∑ j ∈ Finset.range (m + 3), cc (VNL P j) (VNL P (j + 1)) := by
    rw [hr]
  rw [← e0, Finset.sum_range_add]
  have a1 : ∑ j ∈ Finset.range t, cc (f1 P t j) (f1 P t (j + 1)) = ∑ j ∈ Finset.range t, cc (VNL P j) (VNL P (j + 1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.1 hj
    rw [f1_lt P t j (by omega), f1_lt P t (j + 1) (by omega)]
  have a2 : ∑ j ∈ Finset.range r, cc (f2 P t r j) (f2 P t r (j + 1)) = ∑ j ∈ Finset.range r, cc (VNL P (t + j)) (VNL P (t + j + 1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.1 hj
    rw [f2_lt P t r j (by omega), f2_lt P t r (j + 1) (by omega), add_assoc]
  have b1 : f1 P t t = VNL P t := f1_lt P t t le_rfl
  have b2 : f1 P t (t + 1) = VNL P 0 := f1_t1 P t
  have c1 : f2 P t r r = VNL P 0 := by
    rw [f2_lt P t r r le_rfl]
    have : VNL P (t + r) = VNL P (m + 3) := by
      have h : t + r = m + 3 := hr
      exact congrArg (VNL P) h
    rw [this, VNL_m3]
  have c2 : f2 P t r (r + 1) = VNL P t := f2_r1 P t r
  rw [a1, a2, b1, b2, c1, c2, cc_anti (VNL P 0) (VNL P t)]
  ring

end Erdos634.Draft.Wk25Shoe

#print axioms Erdos634.Draft.Wk25Shoe.shoe_rot
#print axioms Erdos634.Draft.Wk25Shoe.shoe_rev
#print axioms Erdos634.Draft.Wk25Shoe.shoe_two
#print axioms Erdos634.Draft.Wk25Shoe.shoe_ear
#print axioms Erdos634.Draft.Wk25Shoe.shoe_split
