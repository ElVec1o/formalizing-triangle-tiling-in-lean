import Mathlib
import Erdos634.Draft.BRPFW4S7N
import Erdos634.Draft.BRPFW4S7I

/-!
# BRPF W4, S7: the three hypotheses / witnesses that remain open, with the exact mathematical reason

NOTE, UNAUDITED.  Credit: Beeson-Rosu (arXiv 2607.23453 v3, Section 11, Lemmas 32, 33), Beeson, Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

State of printed Lemmas 32/33 (all files `BRPFW4S7*`): controls built for `StoppedAt`, `n < k`, `Tile1`, `1 <= n` (Lemma 33) and the joint `{S a side of T, n < k}` (Lemma 32); redundant (proved):
`alpha` irrational, `r < s`, `1 <= r`, `HasSides`, and, one at a time, `||e|| = 1` / `||j0|| = 1`; implied: `CRun` for `n = 1`.  What follows is the list of what is NOT closed.

## B1. "`S` is a side of `T`" (`hside`) alone
No control and no redundancy proof.  The configuration a control needs: a real dissection `D` of a triangle `T`, a line `l` meeting the INTERIOR of `T`, a point `U` on it, a first tile with `alpha` at `U`, `c` edge along `l`
and `b` edge along `j0` (north), a run of `n < k` tiles with their `c` edges on `l`, STOPPED at `V` by a `gamma` tile with an edge from `V` along `l` (it cannot be stopped at a target vertex: `V` is interior to `T`), and a
tile `t0` with a vertex at `U`, an `a` or `c` edge along the ray `U + R j0` on the far side.  Angle/lattice arithmetic does NOT forbid it: at `V` the run tile shows `beta`, the stop tile `gamma`, and `pi - beta - gamma =
alpha` remains on the north side (`north_angle_budget`); on the south side of an interior line nothing is constrained.  A scan of all runs in the real tilings 28, 44, 77, 84, 99, 126 (all lines through a tile edge)
finds every interior run unstopped (`(side, stop) = (False, False)` or `(False, True)` only together with `Tile1` false), so a control would be a NEW tiling (e.g. a triangle cut by a cevian into two tiled triangles) that
the corpus does not contain; the redundancy direction needs the global argument of the printed proof (the target boundary supplies the frame), not a local one.  Strongest provable statement: `not_side_witness`.

## B2. `hnoG` (no tile has `gamma` at a vertex of `T`) alone
No control.  Strongest provable statement (`hnoG_forces_big_corner`): a real dissection violating only `hnoG` has a target corner angle `>= gamma`.  Real targets with such a corner are exactly those with an angle
`>= gamma = 2 alpha + beta > pi/2`, e.g. the triangle similar to the tile (the ladder `Subdivision.ladderDissection`, a `gamma` tile in the `gamma` corner).  On the ladder every tile at a base lattice point shows the
same `b` edge on the ray `j0` on both sides, so the conclusion of Lemma 33 holds there (no `t0` with an `a`/`c` edge): the ladder is not a control.  A control would need a mixed-orientation dissection of a target with a
corner `>= gamma`; none is in the corpus.

## B3. `sector_dichotomyG` with the `BEastG` conclusion at a five-tile interior vertex
Arithmetic (`BRPFW4S7R.five_tile_vertex_forced`): the vertex has SIX tiles with angles `alpha, alpha, beta, beta, gamma, gamma`; the five tiles of the lemma show `beta, gamma, alpha, gamma, beta` and the sixth, in the sector
`[0, alpha]` between the east ray and `j0`, shows `alpha`: it is either the lattice tile `U` (`c` east, `b` along `j0`) or the mirror tile (`b` east, `c` along `j0`, `BEastG`).  Both fit the angle budget and neither overlaps the five
tiles locally, so no local argument excludes `BEastG` (`mirror_fits_budget`).  A witness needs a real tiling with a mixed-orientation interior vertex of this type; the corpus (all vertices, both mirror lattices) has none.

## B4. Lemma 32: individual `StoppedAt` / `Tile1` controls on the 126-tiling (k = 3)
A control for Lemma 32 must make the CONCLUSION fail, i.e. exhibit `Trap(s, r)` together with an `EastB` tile.  Scan (2026-10-26, all runs with `alpha` at `U` and a `c` edge on the line, every `(s, r, i0)` with `s <= 8`) of the tilings 28, 44, 77,
84, 99 (`k = 2`) and 126 (`k = 3`): `EastB` occurs together with a trapezoid only at two configurations of the 99-tiling (tiles 91 and 96), both off a side and with `n >= k` (`BRPFW4S7Ctl2.L32_joint_control`).  In the 126-tiling the
trapezoid `T(2,1)` occurs (`BRPFW4S7K3.trap126`) and NO `EastB` tile exists (`no_eastB_126`), so no Lemma 32 control with the 126-tiling's base data exists: dropping `StoppedAt` or `Tile1` there leaves the conclusion true.  The Lemma 33
controls for `StoppedAt` and `Tile1` are built (`not_stopped_at_25`, `L33_control_tile1`).

## B5. Lemma 32 at `r = 0`: the hypothesis `s <= n` is needed
For `r >= 1` it is redundant (`BRPFW4S7Q.printedL32_noSN`).  For `r = 0` `Trap(s, 0)` is trivial and the conclusion says: no `EastB` tile at `x(i0, 0)` for `i0 < s`.  For `i0 < n` this follows from the run (`BRPFW4S7O.eastB_row0_false`); for `i0 >= n` (beyond the run) it can fail
only if the stop tile (`gamma` at `V`, edges `a` and `b` at `V`) lies north with its `b` edge along `S`.  The angle budget at `V` allows it: north of the line `beta` (last run tile) + `gamma` (stop tile) + `alpha` remains.  No real configuration is known (scan: `EastB` at `i0 >= n`
only twice, both off a side), and the printed proof must exclude it by the global structure.  So `s <= n` at `r = 0` is neither redundant (no proof) nor needed with a witness (no control): named.
-/

open Erdos634.Geometry Erdos634.Draft.BRPFW4

namespace Erdos634.Draft.BRPFW4S7B

/-- violating `hnoG` alone forces a target corner angle `>= gamma` -/
theorem hnoG_forces_big_corner {N : ℕ} (D : CongruentDissection N) (γ : ℝ)
    (h : ¬ ∀ (t : Fin N) (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ γ) :
    ∃ k : Fin 3, γ ≤ D.target.angleAt k := by
  by_contra hc
  push Not at hc
  exact h (Erdos634.Draft.BRPFW4S7I.hnoG_of_corners D γ hc)

/-- if `hside` fails some target vertex lies strictly on the wrong side of the line -/
theorem not_side_witness {N : ℕ} (D : CongruentDissection N) (e U : Plane)
    (h : ¬ ∀ y ∈ D.target.carrier, 0 ≤ cross e (y - U)) : ∃ y ∈ D.target.carrier, cross e (y - U) < 0 := by
  by_contra hc
  push Not at hc
  exact h hc

/-- north of the line at the stop vertex `V`: the run tile shows `beta`, the stop tile `gamma`, and `alpha` remains -/
theorem north_angle_budget (m k : ℕ) : alphaT m k + betaT m k + gammaT m k = Real.pi := by
  unfold gammaT; ring

/-- the mirror tile (`b` east, `c` along `j0`) and the lattice tile `U` (`c` east, `b` along `j0`) both show `alpha` in the `alpha`-sector: the angle budget of the (2,2,2) vertex is met either way -/
theorem mirror_fits_budget (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k) :
    2 * alphaT m k + 2 * betaT m k + 2 * gammaT m k = 2 * Real.pi := by
  have := north_angle_budget m k; linarith

end Erdos634.Draft.BRPFW4S7B
