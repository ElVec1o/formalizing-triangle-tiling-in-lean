-- Draft/LaczFormalDCG19Ear54.lean -- `split_disjoint_wind`: for a diagonal split of a SimpleLoop P (vertex 0 lexicographically minimal, ccw ear, SplitHyp), the regions {windP P1 = 1} and {windP P2 = 1}
--   are DISJOINT off the polygon edges and the diagonal: an overlap would give windP P = 2 (windP_split), contradicting `lexmin_windP` (winding of P is 0 or 1).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; DCG 48 (2012), Sect. 6), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear53

open scoped Classical
open Erdos634.Geometry
open Erdos634.Draft.LaczFormal4
open Fin.NatCast

namespace Erdos634.Draft.LaczFormal4E

theorem windP_P_01 {m : ℕ} (P : SimpleLoop (m + 3)) (hm : 1 ≤ m)
    (hA : 0 < oriP (VNL P (m + 2)) (VNL P 0) (VNL P 1))
    (hlex : ∀ j : ℕ, j < m + 3 → (VNL P 0) 0 < (VNL P j) 0 ∨ ((VNL P 0) 0 = (VNL P j) 0 ∧ (VNL P 0) 1 ≤ (VNL P j) 1)) :
    ∀ z, z ∉ Erdos634.Draft.LaczFormal.WN.edgeSetP P.v → Erdos634.Draft.LaczFormal.WN.windP P.v z = 0 ∨ Erdos634.Draft.LaczFormal.WN.windP P.v z = 1 :=
  lexmin_windP (by omega) P (inj_P P hm) 0 (lexP P hlex) (hAP P hA)

theorem split_disjoint_wind {m : ℕ} {P : SimpleLoop (m + 3)} {t : ℕ} (H : SplitHyp P t) (r : ℕ) (hr : t + r = m + 3)
    (hlex : ∀ j : ℕ, j < m + 3 → (VNL P 0) 0 < (VNL P j) 0 ∨ ((VNL P 0) 0 = (VNL P j) 0 ∧ (VNL P 0) 1 ≤ (VNL P j) 1))
    (z : Plane) (hzP : z ∉ Erdos634.Draft.LaczFormal.WN.edgeSetP P.v) (hzd : z ∉ segment ℝ (VNL P 0) (VNL P t)) :
    ¬ (Erdos634.Draft.LaczFormal.WN.windP (P1 H).v z = 1 ∧ Erdos634.Draft.LaczFormal.WN.windP (P2 H r hr).v z = 1) := by
  rintro ⟨h1, h2⟩
  have hs := windP_split H r hr z hzd
  rw [h1, h2] at hs
  rcases windP_P_01 P H.hm H.hA hlex z hzP with h | h <;> rw [h] at hs <;> norm_num at hs

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.split_disjoint_wind
