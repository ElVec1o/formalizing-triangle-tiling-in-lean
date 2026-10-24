-- Draft/LaczFormalDCG19Ear6.lean -- STEP B2b (polygon level): for x.2 ≤ y.2, if every edge of the closed polygon is strictly separated from the segment [x,y]
--   in the sense of `edge_cancel`, then par x = par y.  (The vertex terms `Hh` telescope around the cycle and cancel in ZMod 2.)
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear5
import Erdos634.Draft.LaczFormalDCG19Ear2

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.LaczFormal4E

/-- Strict separation of the edge `[a,b]` from the segment `[x,y]` (`x.2 ≤ y.2`), as used by `edge_cancel`. -/
def SepE (a b x y : ℝ × ℝ) : Prop :=
  (0 < ori x y a ∧ 0 < ori x y b) ∨ (ori x y a < 0 ∧ ori x y b < 0) ∨ (0 < ori a b x ∧ 0 < ori a b y) ∨ (ori a b x < 0 ∧ ori a b y < 0) ∨
      (a.2 ≤ x.2 ∧ b.2 ≤ x.2) ∨ (y.2 < a.2 ∧ y.2 < b.2)

theorem par_seg_aux {n : ℕ} [NeZero n] (v : Fin n → Plane) (x y : Plane) (hxy : x 1 ≤ y 1)
    (hsep : ∀ i : Fin n, SepE (toP (v i)) (toP (v (i + 1))) (toP x) (toP y)) :
    (∑ i : Fin n, crossc (v i) (v (i + 1)) x) + (∑ i : Fin n, crossc (v i) (v (i + 1)) y) = 0 := by
  rw [← Finset.sum_add_distrib]
  have h : ∀ i : Fin n, crossc (v i) (v (i + 1)) x + crossc (v i) (v (i + 1)) y = Hh (toP x) (toP y) (toP (v i)) + Hh (toP x) (toP y) (toP (v (i + 1))) := by
    intro i
    simp only [crossc_eq]
    exact edge_cancel _ _ _ _ hxy (hsep i)
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib]
  have hs : ∑ i : Fin n, Hh (toP x) (toP y) (toP (v (i + 1))) = ∑ i : Fin n, Hh (toP x) (toP y) (toP (v i)) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun i => rfl)
  rw [hs]
  generalize ∑ i : Fin n, Hh (toP x) (toP y) (toP (v i)) = s
  revert s; decide

theorem par_seg {n : ℕ} [NeZero n] (P : SimplePoly n) (x y : Plane) (hxy : x 1 ≤ y 1)
    (hsep : ∀ i : Fin n, SepE (toP (P.v i)) (toP (P.v (i + 1))) (toP x) (toP y)) : P.par x = P.par y := by
  have := par_seg_aux P.v x y hxy hsep
  unfold SimplePoly.par
  generalize (∑ i : Fin n, crossc (P.v i) (P.v (i + 1)) x) = a at this ⊢
  generalize (∑ i : Fin n, crossc (P.v i) (P.v (i + 1)) y) = b at this ⊢
  revert a b; decide

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.par_seg_aux
#print axioms Erdos634.Draft.LaczFormal4E.par_seg
