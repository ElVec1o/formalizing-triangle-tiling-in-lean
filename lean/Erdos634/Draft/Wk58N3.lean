import Erdos634.Draft.Wk58N2

/-!
# Wk58N3: `regular_dissection_fan`: the fan-only end product (DCG 48 (2012), Theorem 2.1 (v) existence)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, pp. 334-335).

`FanData.regular_dissection_fan`: for `F : FanData k` (`k >= 1`), naturals `p, m >= 1` with `p q = (1 + q^k) n0`, `S = Z_0 + Z_k + m x_c`, and a set `A` that is convex, `psi`-closed, contains
`Z_0..Z_k, E`, and lies on the inner side of the lines `Z_i Z_{i+1}` (`i < k`) and of the two parallel edge lines of the parallelogram, there is a `RegularPQ` congruent region dissection of `A`
with model `M0`.  No hypothesis on angles or on a polygon.
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord Erdos634.Draft.Wk36

namespace Erdos634.Draft.Wk58

namespace FanData
variable {k : ℕ} (F : FanData k)

theorem regular_dissection_fan (hk1 : 1 ≤ k) (A : Set Plane) (hAc : Convex ℝ A) (p m : ℕ) (hp : 1 ≤ p) (hm : 1 ≤ m)
    (hpq : (p : ℝ) * F.q = (1 + F.q ^ k) * F.n0)
    (hψA : ∀ y ∈ A, (F.Z 0 + F.Z k + (m : ℝ) • F.xc) - y ∈ A)
    (hZA : ∀ j ≤ k, F.Z j ∈ A) (hEA : F.E ∈ A)
    (hside : ∀ x ∈ A, ∀ i < k, 0 ≤ cross2 (F.Z (i + 1) - F.Z i) (x - F.Z i))
    (hedge1 : ∀ x ∈ A, 0 ≤ cross2 F.xc (x - F.Z k))
    (hedge2 : ∀ x ∈ A, 0 ≤ cross2 (-F.xc) (x - ((F.Z 0 + F.Z k + (m : ℝ) • F.xc) - F.Z k))) :
    ∃ (N : ℕ) (C : CongruentRegionDissection N), C.model = F.M0 ∧ C.region = A ∧ RegularPQ C :=
  F.regular_dissection_of_A A hAc (F.Z 0 + F.Z k + (m : ℝ) • F.xc) hψA hZA hEA p m hp hm F.xa F.xc (F.cross_xa_xc hk1)
    (F.gram_u hk1) (F.gram_w hk1) (F.gram_uw hk1) (F.hP_of_arith p hpq) rfl hside hedge1 hedge2

end FanData

end Erdos634.Draft.Wk58

#print axioms Erdos634.Draft.Wk58.FanData.regular_dissection_fan
