-- Draft/LaczFormalDCG19Ear33.lean -- STEP G3 COMPLETE: `cutLoop`, the ear-cut polygon (v_1, ..., v_{m+2}) is again a SimpleLoop (nonadjacent edges disjoint, adjacent edges meet only at the shared vertex),
--   given a positively oriented ear (v_{m+2}, v_0, v_1) with no other vertex in the closed triangle.  P-edges: `disj_edgesL`/`adj_edgesL`; chord: `chord_dis`/`chord_last`/`chord_first`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear32

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem val_add_one' {m : ℕ} (i : Fin (m + 2)) : (i + 1).val = (i.val + 1) % (m + 2) := by
  rw [Fin.val_add, Fin.val_one m, ]

theorem cut_nonadj {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t))
    (i j : Fin (m + 2)) (h1 : j ≠ i) (h2 : j ≠ i + 1) (h3 : j + 1 ≠ i) :
    Disjoint (segment ℝ (P.v i.succ) (P.v (i + 1).succ)) (segment ℝ (P.v j.succ) (P.v (j + 1).succ)) := by
  have hi := i.isLt
  have hj := j.isLt
  rcases QedgeL P i with ⟨hi1, ei1, ei2⟩ | ⟨hi1, ei1, ei2⟩ <;> rcases QedgeL P j with ⟨hj1, ej1, ej2⟩ | ⟨hj1, ej1, ej2⟩
  · exact absurd (Fin.ext (by omega)) h1
  · -- chord, edge
    have hj0 : j.val ≠ 0 := by
      intro h; apply h2; apply Fin.ext; rw [val_add_one', hi1, h]; simp
    have hjm : j.val ≠ m := by
      intro h; apply h3; apply Fin.ext; rw [val_add_one', h, hi1]; simp
    rw [ei1, ei2, ej1, ej2]
    exact (chord_dis P hA hempty (j.val + 1) (by omega) (by omega)).symm
  · -- edge, chord
    have hj0 : i.val ≠ 0 := by
      intro h; apply h3; apply Fin.ext; rw [val_add_one', hj1, h]; simp
    have hjm : i.val ≠ m := by
      intro h; apply h2; apply Fin.ext; rw [val_add_one', h, hj1]; simp
    rw [ei1, ei2, ej1, ej2]
    exact chord_dis P hA hempty (i.val + 1) (by omega) (by omega)
  · -- edge, edge
    have hv1 : (i + 1).val = i.val + 1 := by rw [val_add_one']; exact Nat.mod_eq_of_lt (by omega)
    have e1 : j.val ≠ i.val := fun h => h1 (Fin.ext h)
    have e2 : j.val ≠ i.val + 1 := fun h => h2 (Fin.ext (by rw [hv1]; exact h))
    have e3 : j.val + 1 ≠ i.val := by
      intro h; apply h3; apply Fin.ext; rw [val_add_one', Nat.mod_eq_of_lt (by omega)]; exact h
    have := disj_edgesL P (i.val + 1) (j.val + 1) (by omega) (by omega) (by omega)
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega) (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [ei1, ei2, ej1, ej2]
    exact this

theorem cut_adj {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t))
    (i : Fin (m + 2)) :
    segment ℝ (P.v i.succ) (P.v (i + 1).succ) ∩ segment ℝ (P.v (i + 1).succ) (P.v (i + 2).succ) = {P.v (i + 1).succ} := by
  have hi := i.isLt
  have h2 : i + 2 = (i + 1) + 1 := by rw [add_assoc, one_add_one_eq_two]
  rw [h2]
  rcases QedgeL P i with ⟨hi1, ei1, ei2⟩ | ⟨hi1, ei1, ei2⟩
  · -- i is the chord; i+1 = 0
    have hv : (i + 1).val = 0 := by rw [val_add_one', hi1]; simp
    rcases QedgeL P (i + 1) with ⟨h, _, _⟩ | ⟨_, fi1, fi2⟩
    · omega
    · rw [ei1, ei2, fi2, hv]
      exact chord_first P hm hA hempty
  · have hv : (i + 1).val = i.val + 1 := by rw [val_add_one']; exact Nat.mod_eq_of_lt (by omega)
    rcases QedgeL P (i + 1) with ⟨hh, fi1, fi2⟩ | ⟨hh, fi1, fi2⟩
    · -- i+1 is the chord, i = m
      have him : i.val = m := by omega
      rw [ei1, ei2, fi2, him]
      exact chord_last P hm hA hempty
    · rw [ei1, ei2, fi2, hv]
      exact adj_edgesL P (i.val + 1)

def cutLoop {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m) (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (hempty : ∀ t : ℕ, 2 ≤ t → t ≤ m + 1 → OutTri (VNL P (m + 2)) (VNL P 0) (VNL P 1) (VNL P t)) : SimpleLoop (m + 2) :=
  ⟨fun j => P.v j.succ, by omega, cut_nonadj P hm hA hempty, cut_adj P hm hA hempty⟩

end Erdos634.Draft.LaczFormal4E
