import Erdos634.Draft.BeesonFanLemma12
import Erdos634.Draft.BeesonMap21a

/-!
# Beeson-Rosu (arXiv 2607.23453 v2) Lemma 31, geometric half, part 1: the angle-budget facts (A), (B), (E) on a real tiling

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (2607.23453 v2, Lemma 31 and its proof; improved version of Lemma 8 of
Beeson 1206.2229), Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed Lemma 31: `ABC` N-tiled by a tile `(alpha,beta,gamma)`, `gamma > pi/2`, `alpha/beta` irrational, no tile has its `gamma`
angle at a vertex of `ABC`, (iv), `AC` not a single tile edge.  Then `AC` carries at least two `c` edges.

What this file proves, on a REAL `Dissection` / `CongruentDissection` (no coordinates, all printed hypotheses on the tile are the
named ones):
* `l31_B_side` (printed fact (B), and the "no two gamma" step of the first paragraph and of (A), (D)): at a point `R` in the
  interior of a side of the target, two distinct tiles cannot both have local angle `>= gamma` (here `2 gamma > pi`).
* `l31_E_interior` (printed fact (E), arithmetic with the real angle sum `2 pi`): at an interior point of the target no three
  distinct tiles have local angles `gamma`, `pi` and `>= gamma`, nor `gamma`, `pi`, `pi`.
* `l31_side_vertex_real` (printed first paragraph, geometric half): for the `3 alpha + 2 beta = pi` tile (`gamma = 2 alpha + beta`),
  at a tiling vertex `P` in the interior of a side, the tiles at `P` have angles `(3 alpha, 2 beta)` or `(alpha, beta, gamma)`; at most one
  tile has its gamma angle at `P`, and if one does the multiplicities are exactly `(1,1,1)`.
* `l31_A_pigeon`: printed fact (A) pigeon-hole: the `n` tiles on `AP` with a gamma at an end point of their own edge, none at `A`,
  one per point: one of them has its gamma at `P` and it is the last tile.  (The pigeon-hole `l31_pigeonhole` of 21a is the same
  statement in the form "none at `P` is impossible".)

NOT here (the residual of R-L31): the facts (A), (C), (D) and the case analysis speak of THE tile on `AC` immediately west of
`P`, the northern vertex `R` of Tile 1, "the tile adjacent to `PR` at `P`", edges along the line `PR`: a tile-by-tile description of
the boundary segment `AC` and of the interior segment `PR`, which is the interior-segment tile walk (an earlier work stream, `BeesonFan5*`).  The
tools here need `v` in the interior of a SIDE or interior of the target; they do not see which tile edge lies on a side.
-/

open scoped Classical

namespace Erdos634.BeesonMap33

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan

variable {N : ℕ}

/-- sum of the local angles of any two distinct tiles at a side point is at most `pi`. -/
theorem two_le_total_side (D : Dissection N) {R : Plane} (hfr : R ∈ frontier D.target.carrier)
    (hnv : R ∉ Set.range D.target.pts) {i j : Fin N} (hij : i ≠ j) :
    (D.tile i).localAngle R + (D.tile j).localAngle R ≤ Real.pi := by
  have htot := D.sum_localAngle_eq R
  rw [D.target.localAngle_frontier hfr hnv] at htot
  have hle : ∑ k ∈ ({i, j} : Finset (Fin N)), (D.tile k).localAngle R ≤ ∑ k, (D.tile k).localAngle R :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => Tri.localAngle_nonneg _ _)
  rw [Finset.sum_pair hij] at hle
  linarith

/-- sum of the local angles of any three distinct tiles at an interior point is at most `2 pi`. -/
theorem three_le_total_interior (D : Dissection N) {R : Plane} (hR : R ∈ interior D.target.carrier)
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (D.tile i).localAngle R + (D.tile j).localAngle R + (D.tile k).localAngle R ≤ 2 * Real.pi := by
  have htot := D.sum_localAngle_eq R
  rw [D.target.localAngle_interior hR] at htot
  have hle : ∑ l ∈ ({i, j, k} : Finset (Fin N)), (D.tile l).localAngle R ≤ ∑ l, (D.tile l).localAngle R :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => Tri.localAngle_nonneg _ _)
  rw [Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk] at hle
  linarith

/-- **Printed fact (B) (and the "one gamma per boundary point" steps of the first paragraph, (A), (D)):** at a point in the interior
of a side of the target two distinct tiles cannot both have local angle `>= gamma`, `gamma > pi/2`. -/
theorem l31_B_side (D : Dissection N) {R : Plane} (hfr : R ∈ frontier D.target.carrier)
    (hnv : R ∉ Set.range D.target.pts) {γ : ℝ} (hγ : Real.pi / 2 < γ) {i j : Fin N} (hij : i ≠ j)
    (hi : γ ≤ (D.tile i).localAngle R) (hj : γ ≤ (D.tile j).localAngle R) : False := by
  have := two_le_total_side D hfr hnv hij
  linarith

/-- **Printed fact (E), arithmetic part:** at an interior point `R` of the target, with a tile with angle `gamma > pi/2` at `R`
(Tile 1), no straight angle `pi` (a tile edge continuing through `R`) can coexist with a second gamma angle or with a second
straight angle. -/
theorem l31_E_interior (D : Dissection N) {R : Plane} (hR : R ∈ interior D.target.carrier)
    {γ : ℝ} (hγ : Real.pi / 2 < γ) {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : (D.tile i).localAngle R = γ) (hj : (D.tile j).localAngle R = Real.pi)
    (hk : γ ≤ (D.tile k).localAngle R) : False := by
  have := three_le_total_interior D hR hij hik hjk
  have hpi := Real.pi_pos
  linarith

/-- the same at a side point: a straight angle and a gamma angle cannot coexist (`pi + gamma > pi`). -/
theorem l31_E_side (D : Dissection N) {R : Plane} (hfr : R ∈ frontier D.target.carrier)
    (hnv : R ∉ Set.range D.target.pts) {γ : ℝ} (hγ : 0 < γ) {i j : Fin N} (hij : i ≠ j)
    (hi : (D.tile i).localAngle R = γ) (hj : (D.tile j).localAngle R = Real.pi) : False := by
  have := two_le_total_side D hfr hnv hij
  linarith

/-- **Printed first paragraph of Lemma 31, geometric half, for the `3 alpha + 2 beta = pi` tile, on a real `CongruentDissection`.**
At a tiling vertex `v` in the interior of a side: either `(#alpha,#beta,#gamma) = (3,2,0)` or `(1,1,1)`.  In particular at most one
tile has its gamma angle at `v`, and if one has, exactly three tiles touch `v` with angles `alpha, beta, gamma`. -/
theorem l31_side_vertex_real (D : CongruentDissection N) {α β : ℝ}
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (hα : 0 < α) (hβ : 0 < β)
    (hmα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hmβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hmγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = 2 * α + β)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    (j : Fin N) (m : Fin 3) (hjm : (D.tile j).pts m = v) :
    ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 3 ∧
      ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 2 ∧
      ({i | (D.tile i).localAngle v = 2 * α + β} : Finset (Fin N)).card = 0) ∨
    (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 1 ∧
      ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 1 ∧
      ({i | (D.tile i).localAngle v = 2 * α + β} : Finset (Fin N)).card = 1)) ∧
    ({i | (D.tile i).localAngle v = 2 * α + β} : Finset (Fin N)).card ≤ 1 := by
  have hπ := Real.pi_pos
  have hαβ : α ≠ β := fun e => hirr ⟨1 / 5, by push_cast; linarith⟩
  have fig := Erdos634.Geometry.congruentDissection_boundary_figure_at_corner D α β (2 * α + β) hαβ
    (by intro e; linarith) (by intro e; linarith) hα.ne' (by intro e; linarith) (by intro e; linarith)
    hβ.ne' (by intro e; linarith) (by intro e; linarith) hπ.ne' rfl hrel hirr hmα hmβ hmγ hv hnv j m hjm
  refine ⟨fig, ?_⟩
  rcases fig with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> omega

/-- **Printed fact (A), pigeon-hole form.**  `n >= 1` tiles on the segment `AP` (points `0..n`, `0 = A`, `n = P`), tile `i` has its edge
between `i` and `i+1` and a gamma angle `g i` at one of the two, none at `A`, no two at the same point: then the last tile has its
gamma angle at `P` (`g (n-1) = n`). -/
theorem l31_A_pigeon (n : ℕ) (hn : 1 ≤ n) (g : Fin n → ℕ) (hg : ∀ i, g i = i.val ∨ g i = i.val + 1)
    (hinj : Function.Injective g) (h0 : ∀ i, g i ≠ 0) :
    ∃ i : Fin n, i.val + 1 = n ∧ g i = n := by
  by_contra hcon
  push_neg at hcon
  refine Erdos634.BeesonMap21a.l31_pigeonhole n hn g hg hinj h0 (fun i hi => ?_)
  have := hg i
  have := i.isLt
  by_cases hl : i.val + 1 = n
  · exact hcon i hl hi
  · omega

end Erdos634.BeesonMap33

#print axioms Erdos634.BeesonMap33.l31_B_side
#print axioms Erdos634.BeesonMap33.l31_E_interior
#print axioms Erdos634.BeesonMap33.l31_side_vertex_real
#print axioms Erdos634.BeesonMap33.l31_A_pigeon
