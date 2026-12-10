import Mathlib
import Erdos634.Draft.Wk47A
import Erdos634.Draft.Wk23ConvexAngleBridge2

/-!
# Wk47B: near a convex vertex of a positively oriented simple loop the region IS the corner triangle (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 14, second half; Lemma 3 collar), Beeson-Zhang (corpus: `Wk25CollarFinal.leftCollar_of_area`, `Wk23ConvexAngleBridge2.wedge_of_ccw_convex`).

Atom (b1)+(b2) of SUBATOM.md.  The "local Jordan fact near a convex vertex" is NOT new: the corpus already has it as the closed wedge `Wc` (interior on the left of the outgoing edge, from `0 < shoe`).
What was missing for the corner-sum theorem is the form used by `scorner_A`: a `Tri` `T` with `V = T.pts 1` and `region ∩ ball = T.carrier ∩ ball`.
* `mem_Wc_iff`: the wedge `Wc V (b - V) (a - V)` is `{0 <= oriP a V q, 0 <= oriP V b q}` when `0 < oriP a V b`.
* `closedTri_local`: near `V` the closed triangle `(a, V, b)` is cut out by its two sides at `V` (the third side is at positive distance).
* `region_local_loop`: `D.region = loopRegion P`, `0 < shoe`, `0 < oriP (v (j-1)) (v j) (v (j+1))` give `rho > 0` with `y in region <-> y in (triOf (v (j-1)) (v j) (v (j+1))).carrier` for `dist y (v j) < rho`.
-/

namespace Erdos634.Draft.Wk47B

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk23ConvexAngleBridge (Wc cA cB)
open Erdos634.Draft.Wk23ConvexAngleBridge2 (crs_sw LeftCollar wedge_of_ccw_convex)

theorem mem_Wc_iff {a V b : Plane} (hA : 0 < oriP a V b) (q : Plane) :
    q ∈ Wc V (b - V) (a - V) ↔ 0 ≤ oriP a V q ∧ 0 ≤ oriP V b q := by
  have hc : Erdos634.Draft.Wk23ConvexAngleBridge.crs (b - V) (a - V) = oriP a V b := crs_sw a V b
  have n1 : (q 0 - V 0) * (a - V) 1 - (q 1 - V 1) * (a - V) 0 = oriP a V q := by
    simp only [PiLp.sub_apply, oriP]; try ring
  have n2 : (b - V) 0 * (q 1 - V 1) - (b - V) 1 * (q 0 - V 0) = oriP V b q := by
    simp only [PiLp.sub_apply, oriP]; try ring
  have e1 : (0 ≤ cA V (b - V) (a - V) q) ↔ 0 ≤ oriP a V q := by
    unfold cA
    rw [hc, n1, le_div_iff₀ hA, zero_mul]
  have e2 : (0 ≤ cB V (b - V) (a - V) q) ↔ 0 ≤ oriP V b q := by
    unfold cB
    rw [hc, n2, le_div_iff₀ hA, zero_mul]
  show (0 ≤ cA V (b - V) (a - V) q ∧ 0 ≤ cB V (b - V) (a - V) q) ↔ _
  rw [e1, e2]

theorem closedTri_local {a V b : Plane} (hA : 0 < oriP a V b) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x, dist x V < ρ → (x ∈ closedTri a V b ↔ 0 ≤ oriP a V x ∧ 0 ≤ oriP V b x) := by
  have hcont : Continuous (fun x : Plane => oriP b a x) := by unfold oriP; fun_prop
  have hV : 0 < oriP b a V := by
    have : oriP b a V = oriP a V b := by unfold oriP; ring
    rw [this]; exact hA
  have hopen : IsOpen {x : Plane | 0 < oriP b a x} := isOpen_lt continuous_const hcont
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen V hV
  refine ⟨ρ, hρ, fun x hx => ?_⟩
  have h3 : 0 < oriP b a x := hball (Metric.mem_ball.mpr hx)
  constructor
  · rintro ⟨h1, h2, -⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, h2, h3.le⟩

theorem region_local_loop {m N : ℕ} (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v)
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (R : RegionDissection N) (hreg : R.region = loopRegion P) (j : Fin (m + 3))
    (hconv : 0 < oriP (P.v (j - 1)) (P.v j) (P.v (j + 1))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y, dist y (P.v j) < ρ →
      (y ∈ R.region ↔ y ∈ (triOf (P.v (j - 1)) (P.v j) (P.v (j + 1)) hconv).carrier) := by
  have hinj : Function.Injective P.v := Erdos634.Draft.Wk41A.inj_of_shoe_pos P hs
  have hcol : LeftCollar R.region (P.v j) (P.v (j + 1) - P.v j) := by
    rw [hreg]
    exact Erdos634.Draft.Wk25CollarFinal.leftCollar_of_area (by omega) P hinj hs j
  obtain ⟨ε, hε, hW⟩ := wedge_of_ccw_convex R (by omega) P hinj hreg hcorner j hcol hconv
  obtain ⟨ρ1, hρ1, hT⟩ := closedTri_local hconv
  refine ⟨min ε ρ1, lt_min hε hρ1, fun y hy => ?_⟩
  have hy1 : dist y (P.v j) < ε := lt_of_lt_of_le hy (min_le_left _ _)
  have hy2 : dist y (P.v j) < ρ1 := lt_of_lt_of_le hy (min_le_right _ _)
  rw [Erdos634.Draft.LaczFormal4E.carrier_triOf]
  rw [hT y hy2, ← mem_Wc_iff hconv y]
  constructor
  · intro h
    have : y ∈ R.region ∩ Metric.ball (P.v j) ε := ⟨h, Metric.mem_ball.mpr hy1⟩
    rw [hW] at this
    exact this.1
  · intro h
    have : y ∈ Wc (P.v j) (P.v (j + 1) - P.v j) (P.v (j - 1) - P.v j) ∩ Metric.ball (P.v j) ε := ⟨h, Metric.mem_ball.mpr hy1⟩
    rw [← hW] at this
    exact this.1

end Erdos634.Draft.Wk47B

#print axioms Erdos634.Draft.Wk47B.mem_Wc_iff
#print axioms Erdos634.Draft.Wk47B.closedTri_local
#print axioms Erdos634.Draft.Wk47B.region_local_loop
