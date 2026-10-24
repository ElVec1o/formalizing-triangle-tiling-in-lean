-- Draft/LaczFormalDCG19Ear25.lean -- STEP G1/G2 (index bookkeeping): for a SimpleLoop on `Fin (m+3)` with ear (u,v,w) = (v_{m+2}, v_0, v_1) and an edge e_i = [v_i, v_{i+1}] with 1 ≤ i ≤ m+1,
--   the four incidence facts that `seg_miss_openTri` needs (`edge_factsL`), from `nonadj` and `adj`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear24

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

/-- Vertex `t` of `P`, indexed by naturals (mod `m+3`). -/
def VNL {m : ℕ} (P : SimpleLoop (m + 3)) (t : ℕ) : Plane := P.v (t : Fin (m + 3))

theorem VN_zeroL {m : ℕ} (P : SimpleLoop (m + 3)) : VNL P 0 = P.v 0 := by simp [VNL]
theorem VN_wrapL {m : ℕ} (P : SimpleLoop (m + 3)) : VNL P (m + 3) = P.v 0 := by simp [VNL]

theorem disj_edgesL {m : ℕ} (P : SimpleLoop (m + 3)) (i j : ℕ) (hi : i < m + 3) (hj : j < m + 3) (h1 : j ≠ i) (h2 : j ≠ (i + 1) % (m + 3))
    (h3 : (j + 1) % (m + 3) ≠ i) : Disjoint (segment ℝ (VNL P i) (VNL P (i + 1))) (segment ℝ (VNL P j) (VNL P (j + 1))) := by
  have := P.nonadj (i : Fin (m + 3)) (j : Fin (m + 3))
    (by intro h; apply h1; have := congrArg Fin.val h; simpa [Fin.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this)
    (by intro h; apply h2; have := congrArg Fin.val h; simpa [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this)
    (by intro h; apply h3; have := congrArg Fin.val h; simpa [Fin.val_add, Fin.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using this)
  simpa [VNL, Nat.cast_succ] using this

theorem adj_edgesL {m : ℕ} (P : SimpleLoop (m + 3)) (i : ℕ) :
    segment ℝ (VNL P i) (VNL P (i + 1)) ∩ segment ℝ (VNL P (i + 1)) (VNL P (i + 2)) = {VNL P (i + 1)} := by
  have := P.adj (i : Fin (m + 3))
  simpa [VNL, Nat.cast_succ, add_assoc, one_add_one_eq_two] using this

end Erdos634.Draft.LaczFormal4E
