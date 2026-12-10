import Erdos634.Draft.Wk58J2

/-!
# Wk58J3: the fan union and its point reflection, telescoped defect (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335).

`ld_fan`: for `m <= k`, `LD M0 (union_{j<m} T_j) ([Z_0] - [Z_m])`;  `ld_fan_psi`: `LD M0 (union_{j<m} psi T_j) ([S - Z_0] - [S - Z_m])`.
The cancellation between consecutive triangles (`beta` corner of `T_j` = `alpha` corner of `T_{j+1}`) is the telescoping `Finset.sum_range_sub'`.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36

namespace Erdos634.Draft.Wk58

namespace FanData
variable {k : ℕ} (F : FanData k)

theorem ld_fan {m : ℕ} (hm : m ≤ k) :
    LD F.M0 (⋃ j ∈ Finset.range m, (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier)
      (fun X => (if F.Z 0 = X then 1 else 0) - (if F.Z m = X then 1 else 0)) := by
  classical
  have h := ld_range F.M0 (fun j => (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier)
    (fun j X => (if F.Z j = X then 1 else 0) - (if F.Z (j + 1) = X then 1 else 0)) m
    (fun j hj => F.fan_piece (by omega))
    (fun i j hij hj => fan_sep F.E F.hq F.hd0 F.hd1 F.hz F.hkd hij (by omega))
  refine LD.congr_d h (fun X => ?_)
  exact Finset.sum_range_sub' (fun j => (if F.Z j = X then (1 : ℤ) else 0)) m

theorem ld_fan_psi (S : Plane) {m : ℕ} (hm : m ≤ k) :
    LD F.M0 (⋃ j ∈ Finset.range m, (psiH S) '' (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier)
      (fun X => (if S - F.Z 0 = X then 1 else 0) - (if S - F.Z m = X then 1 else 0)) := by
  classical
  have h := ld_range F.M0 (fun j => (psiH S) '' (fanTri F.E F.hq F.hd0 F.hd1 F.hz j).carrier)
    (fun j X => (if S - F.Z j = X then 1 else 0) - (if S - F.Z (j + 1) = X then 1 else 0)) m
    (fun j hj => F.fan_piece_psi S (by omega))
    (fun i j hij hj => psi_disj S (fan_sep F.E F.hq F.hd0 F.hd1 F.hz F.hkd hij (by omega)))
  refine LD.congr_d h (fun X => ?_)
  exact Finset.sum_range_sub' (fun j => (if S - F.Z j = X then (1 : ℤ) else 0)) m

end FanData

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.FanData.ld_fan
#print axioms Erdos634.Draft.Wk58.FanData.ld_fan_psi
