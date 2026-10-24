-- Draft/LaczFormalDCG19Ear39.lean -- STEP D3c: loops from periodic natural-indexed sequences.  `seqLoop` builds a SimpleLoop on Fin k from f : ℕ → Plane periodic mod k whose edges
--   e_i = [f i, f (i+1)] (i < k) satisfy the natural-number nonadjacency/adjacency conditions; `parN` is the range-sum form of the parity and `parF_seq` identifies the two.
--   This avoids Fin arithmetic when splitting a polygon along a diagonal (Ear40+).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear38

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem fin_val_add_one {k : ℕ} [NeZero k] (hk : 2 ≤ k) (i : Fin k) : (i + 1).val = (i.val + 1) % k := by
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < k by omega)]
  
def seqLoop {k : ℕ} [NeZero k] (hk : 3 ≤ k) (f : ℕ → Plane) (hper : Function.Periodic f k)
    (hnon : ∀ i j, i + 2 ≤ j → j < k → ¬ (i = 0 ∧ j = k - 1) → Disjoint (segment ℝ (f i) (f (i + 1))) (segment ℝ (f j) (f (j + 1))))
    (hadj : ∀ i, i < k → segment ℝ (f i) (f (i + 1)) ∩ segment ℝ (f (i + 1)) (f (i + 2)) = {f (i + 1)}) : SimpleLoop k where
  v := fun i => f i.val
  three_le := hk
  nonadj := by
    intro i j h1 h2 h3
    have hi := i.isLt
    have hj := j.isLt
    have e1 : (i + 1).val = (i.val + 1) % k := fin_val_add_one (by omega) i
    have e2 : (j + 1).val = (j.val + 1) % k := fin_val_add_one (by omega) j
    have hf1 : f ((i.val + 1) % k) = f (i.val + 1) := hper.map_mod_nat _
    have hf2 : f ((j.val + 1) % k) = f (j.val + 1) := hper.map_mod_nat _
    have n1 : j.val ≠ i.val := fun h => h1 (Fin.ext h)
    have n2 : j.val ≠ (i.val + 1) % k := fun h => h2 (Fin.ext (by rw [e1]; exact h))
    have n3 : (j.val + 1) % k ≠ i.val := fun h => h3 (Fin.ext (by rw [e2]; exact h))
    show Disjoint (segment ℝ (f i.val) (f (i + 1).val)) (segment ℝ (f j.val) (f (j + 1).val))
    rw [e1, e2, hf1, hf2]
    rcases lt_or_gt_of_ne n1 with hlt | hgt
    · -- j < i
      have hjm : (j.val + 1) % k = j.val + 1 ∨ j.val + 1 = k := by
        rcases lt_or_eq_of_le (show j.val + 1 ≤ k by omega) with h | h
        · left; exact Nat.mod_eq_of_lt h
        · right; exact h
      have hij : j.val + 2 ≤ i.val := by
        rcases hjm with h | h
        · rw [h] at n3; omega
        · omega
      have hnot : ¬ (j.val = 0 ∧ i.val = k - 1) := by
        rintro ⟨a, b⟩
        apply n2
        rw [a, b, show k - 1 + 1 = k by omega, Nat.mod_self]
      exact (hnon j.val i.val hij hi hnot).symm
    · have hij : i.val + 2 ≤ j.val := by
        rcases lt_or_eq_of_le (show i.val + 1 ≤ k by omega) with h | h
        · rw [Nat.mod_eq_of_lt h] at n2; omega
        · omega
      have hnot : ¬ (i.val = 0 ∧ j.val = k - 1) := by
        rintro ⟨a, b⟩
        apply n3
        rw [b, show k - 1 + 1 = k by omega, Nat.mod_self, a]
      exact hnon i.val j.val hij hj hnot
  adj := by
    intro i
    have hi := i.isLt
    have e1 : (i + 1).val = (i.val + 1) % k := fin_val_add_one (by omega) i
    have e2 : (i + 1 + 1).val = ((i.val + 1) % k + 1) % k := by rw [fin_val_add_one (by omega) (i + 1), e1]
    have h2 : i + 2 = i + 1 + 1 := by rw [add_assoc, one_add_one_eq_two]
    have hf1 : f ((i.val + 1) % k) = f (i.val + 1) := hper.map_mod_nat _
    have hf2 : f (((i.val + 1) % k + 1) % k) = f (i.val + 2) := by
      rw [Nat.mod_add_mod]; exact hper.map_mod_nat _
    show segment ℝ (f i.val) (f (i + 1).val) ∩ segment ℝ (f (i + 1).val) (f (i + 2).val) = {f (i + 1).val}
    rw [h2, e1, e2, hf1, hf2]
    exact hadj i.val hi

end Erdos634.Draft.LaczFormal4E
