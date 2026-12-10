import Erdos634.Draft.Wk58R

/-!
# Wk58R2: central symmetry of the carrier about `V_0 + V_k` (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335: "The central symmetry of `A` implies that there is a point `W'` ..."); the argument is
`Laczkovich9.csym_of_opp` / `csym_of_equiangular` (existing Lean) with the centre kept explicit: `S = V_k + V_0`.

`psi_closed`: for an equiangular `P : ConvPoly M`, `M = 2k`, with `side i = side (i + k)`: every `y` in the carrier has `(V_k + V_0) - y` in the carrier.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36 Erdos634.Laczkovich9 Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.Wk58

theorem psi_closed {M k : ℕ} [NeZero M] (hM : M = 2 * k) (P : ConvPoly M) (ha : ∀ i, P.angle i = P.angle 0)
    (hside : ∀ i, P.side i = P.side (i + Fin.ofNat M k)) :
    ∀ y ∈ P.carrier, (P.v (Fin.ofNat M k) + P.v 0) - y ∈ P.carrier := by
  have hpi := Real.pi_pos
  have hM3 : 3 ≤ M := P.three_le
  have hsum := poly_angle_sum P
  have hconst : ∑ i : Fin M, P.angle i = M * P.angle 0 := by
    rw [Finset.sum_congr rfl (fun i _ => ha i)]; simp
  have hcast : (((M - 2 : ℕ) : ℝ)) = (M : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [hconst, hcast] at hsum
  have hMR : (M : ℝ) = 2 * k := by rw [hM]; push_cast; ring
  have hk : (k : ℝ) * (Real.pi - P.angle 0) = Real.pi := by
    rw [hMR] at hsum
    nlinarith [hsum]
  have hopp := edge_opposite P (P.angle 0) ha k hk hside
  have hv := sum_const P (Fin.ofNat M k) hopp
  intro x hx j
  have hxj := hx (j + Fin.ofNat M k)
  have hvj : P.v j = P.v (Fin.ofNat M k) + P.v 0 - P.v (j + Fin.ofNat M k) := by rw [← hv j]; abel
  have hej : P.e j = -P.e (j + Fin.ofNat M k) := by rw [hopp]; simp
  show 0 ≤ cross2 (P.e j) (P.v (Fin.ofNat M k) + P.v 0 - x - P.v j)
  have hrel : cross2 (P.e j) (P.v (Fin.ofNat M k) + P.v 0 - x - P.v j) = cross2 (P.e (j + Fin.ofNat M k)) (x - P.v (j + Fin.ofNat M k)) := by
    have a : P.v (Fin.ofNat M k) + P.v 0 - x - P.v j = -(x - P.v (j + Fin.ofNat M k)) := by rw [hvj]; abel
    rw [a, hej]
    unfold cross2; simp; ring
  rw [hrel]; exact hxj

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.psi_closed
