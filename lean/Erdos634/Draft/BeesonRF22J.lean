import Erdos634.Draft.BeesonMap18g

/-!
# Beeson (arXiv 1206.1974 v7), Theorem 11.18: the arithmetic filter without Lemma 11.13 on the legs (internal working notes, an earlier work stream)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemmas 11.11-11.14, 11.16, 11.17, Theorem 11.18), Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

This file records a negative finding about the PRINTED proof of Theorem 11.18 (`N >= 45`), not a tiling.  The printed proof runs the algorithm of Lemma 11.14 with the constraints `q != 0`, `r != 0`
for the representation `X = p a + q b + r c` of the LEG `X = AB` (Lemma 11.13 as used) and the bound of Lemma 11.11, and obtains the table `N = 20, 28, 36, 44, 45`.
The printed proof of Lemma 11.13 is a pigeonhole argument about the BASE `AC` (both corners are `alpha` corners); for a leg the apex `B` (angle `alpha + beta`) can host one `beta`, and it is not proved
that a leg has `q >= 1`.  Also Lemma 11.11 bounds ONE of the two legs (the one touching fewer tiles), which may be exactly a leg with `q = 0`.
`t1118_arith_survivors` lists, for EVERY `N` from 16 to 44, a tuple `(k, m, p, 0, r, u, v, w)` (`pbtw`, the weak form of `BeesonMap18g`: the bound `4 (p+q+r) < N+1`,
the area equations `X^2 = N a b`, `X Y = N b c`, `gcd(k,m) = 1`, `k < m < 2k`, Lemma 11.12), with `q = 0`, `r >= 1` (proved for every side, `BeesonIso2b.side_has_c_step`), and the base data
`v, w >= 1` (proved for the base), `u + v + w >= 4` (Lemma 11.10, `BeesonIso5f.beeson_l11_10`).  So the arithmetic alone does not eliminate any `N` in `16..44`; the elimination needs a leg
`q >= 1` for the bounded leg, or other arguments.  No claim that a tiling exists.
-/

namespace Erdos634.Draft.BeesonRF22J

open Erdos634.Draft.BeesonMap18g

def rows : List (ℤ × (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ)) :=
  [(16, (3, 5, 2, 0, 2, 2, 2, 2)), (17, (13, 21, 2, 0, 2, 2, 2, 2)), (18, (7, 11, 2, 0, 2, 2, 2, 2)), (19, (15, 23, 2, 0, 2, 2, 2, 2)),
   (20, (2, 3, 2, 0, 2, 1, 4, 1)), (21, (17, 25, 2, 0, 2, 2, 2, 2)), (22, (9, 13, 2, 0, 2, 2, 2, 2)), (23, (19, 27, 2, 0, 2, 2, 2, 2)),
   (24, (5, 7, 2, 0, 2, 2, 2, 2)), (25, (3, 5, 0, 0, 4, 1, 1, 5)), (26, (11, 15, 2, 0, 2, 2, 2, 2)), (27, (23, 31, 2, 0, 2, 2, 2, 2)),
   (28, (3, 4, 2, 0, 2, 1, 5, 1)), (29, (10, 19, 3, 0, 3, 3, 3, 3)), (30, (7, 13, 3, 0, 3, 3, 3, 3)), (31, (11, 20, 3, 0, 3, 3, 3, 3)),
   (32, (7, 9, 2, 0, 2, 2, 2, 2)), (33, (4, 7, 3, 0, 3, 3, 3, 3)), (34, (15, 19, 2, 0, 2, 2, 2, 2)), (35, (13, 22, 3, 0, 3, 3, 3, 3)),
   (36, (3, 5, 3, 0, 3, 1, 6, 1)), (37, (14, 23, 3, 0, 3, 3, 3, 3)), (38, (17, 21, 2, 0, 2, 2, 2, 2)), (39, (5, 8, 3, 0, 3, 3, 3, 3)),
   (40, (9, 11, 2, 0, 2, 2, 2, 2)), (41, (16, 25, 3, 0, 3, 3, 3, 3)), (42, (11, 17, 3, 0, 3, 3, 3, 3)), (43, (17, 26, 3, 0, 3, 3, 3, 3)),
   (44, (5, 6, 2, 0, 2, 1, 7, 1))]

theorem rows_cover : rows.map Prod.fst = (List.range 29).map (fun i => (16 : ℤ) + i) := by decide +kernel

theorem t1118_arith_survivors : ∀ e ∈ rows, pbtw e.1 e.2 ∧ e.2.2.2.2.1 = 0 ∧ 1 ≤ e.2.2.2.2.2.1 ∧
    1 ≤ e.2.2.2.2.2.2.2.1 ∧ 1 ≤ e.2.2.2.2.2.2.2.2 ∧ 4 ≤ e.2.2.2.2.2.2.1 + e.2.2.2.2.2.2.2.1 + e.2.2.2.2.2.2.2.2 := by
  decide +kernel

end Erdos634.Draft.BeesonRF22J

#print axioms Erdos634.Draft.BeesonRF22J.rows_cover
#print axioms Erdos634.Draft.BeesonRF22J.t1118_arith_survivors
