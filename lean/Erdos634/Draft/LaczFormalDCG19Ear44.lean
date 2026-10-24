-- Draft/LaczFormalDCG19Ear44.lean -- STEP D4b: reversal of a SimpleLoop (`revLoop`, vertex i -> P.v (-i)) preserves simplicity and `parF` (crossc is symmetric).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear43

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

def revLoop {n : ℕ} [NeZero n] (P : SimpleLoop n) : SimpleLoop n where
  v := fun i => P.v (-i)
  three_le := P.three_le
  nonadj := by
    intro i j h1 h2 h3
    have ea : -i - 1 + 1 = -i := by abel
    have eb : -j - 1 + 1 = -j := by abel
    have ei : -(i + 1) = -i - 1 := by abel
    have ej : -(j + 1) = -j - 1 := by abel
    have := P.nonadj (-i - 1) (-j - 1)
      (by intro h; apply h1; apply neg_injective
          calc -j = -j - 1 + 1 := by abel
            _ = -i - 1 + 1 := by rw [h]
            _ = -i := by abel)
      (by intro h; apply h3; apply neg_injective
          calc -(j + 1) = -j - 1 := by abel
            _ = -i - 1 + 1 := h
            _ = -i := by abel)
      (by intro h; apply h2; apply neg_injective
          calc -j = -j - 1 + 1 := by abel
            _ = -i - 1 := h
            _ = -(i + 1) := by abel)
    rw [ea, eb] at this
    show Disjoint (segment ℝ (P.v (-i)) (P.v (-(i + 1)))) (segment ℝ (P.v (-j)) (P.v (-(j + 1))))
    rw [ei, ej, segment_symm (𝕜 := ℝ) (P.v (-i)), segment_symm (𝕜 := ℝ) (P.v (-j))]
    exact this
  adj := by
    intro i
    have := P.adj (-i - 2)
    have two : (2 : Fin n) = 1 + 1 := one_add_one_eq_two.symm
    have e1 : -i - 2 + 1 = -(i + 1) := by rw [two]; abel
    have e2 : -i - 2 + 2 = -i := by rw [two]; abel
    have e3 : -i - 2 = -(i + 2) := by rw [two]; abel
    rw [e1, e2, e3] at this
    show segment ℝ (P.v (-i)) (P.v (-(i + 1))) ∩ segment ℝ (P.v (-(i + 1))) (P.v (-(i + 2))) = {P.v (-(i + 1))}
    have s1 : segment ℝ (P.v (-i)) (P.v (-(i + 1))) = segment ℝ (P.v (-(i + 1))) (P.v (-i)) := segment_symm ℝ _ _
    have s2 : segment ℝ (P.v (-(i + 1))) (P.v (-(i + 2))) = segment ℝ (P.v (-(i + 2))) (P.v (-(i + 1))) := segment_symm ℝ _ _
    rw [s1, s2, Set.inter_comm]
    exact this

theorem parF_rev {n : ℕ} [NeZero n] (P : SimpleLoop n) (x : Plane) : parF (revLoop P).v x = parF P.v x := by
  unfold parF
  show ∑ i : Fin n, crossc (P.v (-i)) (P.v (-(i + 1))) x = ∑ i : Fin n, crossc (P.v i) (P.v (i + 1)) x
  let e : Fin n ≃ Fin n := (Equiv.neg _).trans (Equiv.subRight (1 : Fin n))
  rw [← Equiv.sum_comp e (fun k => crossc (P.v k) (P.v (k + 1)) x)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have ea : -i - 1 + 1 = -i := by abel
  have ei : -(i + 1) = -i - 1 := by abel
  show crossc (P.v (-i)) (P.v (-(i + 1))) x = crossc (P.v (-i - 1)) (P.v (-i - 1 + 1)) x
  rw [ea, ei, crossc_symm]

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.parF_rev
