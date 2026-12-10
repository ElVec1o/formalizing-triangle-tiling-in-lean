import Erdos634.Draft.Wk36E1
import Erdos634.Draft.Wk36C3
import Erdos634.Draft.LaczFormal9z2

/-!
# Wk36E2: DCG 48 (2012), Theorem 2.1, case (vi), existence for every admissible hexagon and angles

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 2.1 (vi) and its existence proof, pp. 335-336); parallelogram tilings: Laczkovich
(i), formalised by Beeson-Zhang style `para_tiling` (`Laczkovich9z5`); framework `LaczFormalThm21Def`: Beeson, Beeson-Zhang.

PRINTED STATEMENT (p. 334, sentence before (i)): in each case (with the possible exception of (ix)), whenever the polygon `A` and the angles `α, β, γ` satisfy the
conditions of the case, `A` has a regular tiling with congruent triangles of angles `α, β, γ`.  Case (vi): `A` is a centrally symmetric rational hexagon, each angle of
`A` equals `2π/3`, `γ = π/3` or `γ = 2π/3`, and `sin α / sin β` is rational.

LEAN (`thm21_exist_vi`): `P : ConvPoly 6` rational (`RationalPoly`), `side i = side (i+3)` (the repo's reading of "centrally symmetric", as in `Concl6`; for a hexagon with
all angles `2π/3` it is equivalent), all angles `2π/3`; reals `α, β, γ > 0` with `α + β + γ = π` (the angles of a triangle), `γ ∈ {π/3, 2π/3}`, `sin α / sin β ∈ ℚ`: there is
a `PolyTiling N 6` of `P` that is `RegularPQ`, whose model has the angles `α, β, γ` at the vertices `0, 1, 2`, and `Concl6` holds.
Non-vacuity: `thm21_exist_vi_hexT` (the 10-tile hexagon of the tile (1, 3, sqrt 7) of `LaczFormalIVcHexWit`).  Construction (all general): `hex_edges` (edge step), `HexPQ`
(skew coordinates), three parallelograms (`pg1` for `γ = π/3`, `pg2` for `γ = 2π/3`), one common tile (`common_unit`, `rat_pos_ratio`), `assemble3`.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.TilePlacement Erdos634.Draft.LaczFormal.Thm21 Erdos634.RegionDissection
  Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.Wk36

theorem piece_cross {P : ConvPoly 6} {V0 u w : Plane} {s0 s1 s2 : ℝ} (H : HexPQ P V0 u w s0 s1 s2) :
    0 < cross2 (P.v 2 - P.v 1) (P.v 3 - P.v 2) ∧ 0 < cross2 (P.v 4 - P.v 3) (P.v 5 - P.v 4) ∧
      0 < cross2 (P.v 0 - P.v 5) (P.v 1 - P.v 0) := by
  have h12 := mul_pos (mul_pos H.h1 H.h2) H.hK
  have h01 := mul_pos (mul_pos H.h0 H.h1) H.hK
  have h02 := mul_pos (mul_pos H.h0 H.h2) H.hK
  refine ⟨?_, ?_, ?_⟩
  · rw [H.v1, H.v2, H.v3, pq_sub, pq_sub, cross_pq]; nlinarith [h12]
  · rw [H.v3, H.v4, H.v5, pq_sub, pq_sub, cross_pq]; nlinarith [h01]
  · rw [H.v0, H.v5, H.v1, pq_sub, pq_sub, cross_pq]; nlinarith [h02]

theorem pg1_hpg (X Y Z : Plane) (h : 0 < cross2 (Y - X) (Z - Y)) :
    (pg1 X Y Z h).v 0 + (pg1 X Y Z h).v 2 = (pg1 X Y Z h).v 1 + (pg1 X Y Z h).v 3 := pgramPoly_hpg _ _ _ _

theorem pg2_hpg (X Y Z : Plane) (h : 0 < cross2 (Y - X) (Z - Y)) :
    (pg2 X Y Z h).v 0 + (pg2 X Y Z h).v 2 = (pg2 X Y Z h).v 1 + (pg2 X Y Z h).v 3 := pgramPoly_hpg _ _ _ _

theorem pg1_sides (X Y Z : Plane) (h : 0 < cross2 (Y - X) (Z - Y)) :
    dist ((pg1 X Y Z h).v 0) ((pg1 X Y Z h).v 1) = dist X Y ∧ dist ((pg1 X Y Z h).v 0) ((pg1 X Y Z h).v 3) = dist Y Z := by
  refine ⟨rfl, ?_⟩
  show dist X (X + Z - Y) = dist Y Z
  rw [dist_eq_norm, dist_eq_norm]
  congr 1
  abel

theorem pg2_sides (X Y Z : Plane) (h : 0 < cross2 (Y - X) (Z - Y)) :
    dist ((pg2 X Y Z h).v 0) ((pg2 X Y Z h).v 1) = dist Y Z ∧ dist ((pg2 X Y Z h).v 0) ((pg2 X Y Z h).v 3) = dist X Y := by
  refine ⟨rfl, ?_⟩
  show dist Y X = dist X Y
  exact dist_comm _ _

theorem pg1_angle (X Y Z : Plane) (h : 0 < cross2 (Y - X) (Z - Y)) :
    (pg1 X Y Z h).angle 0 = cornerAngle (X + Z - Y) X Y := rfl

theorem pg2_angle (X Y Z : Plane) (h : 0 < cross2 (Y - X) (Z - Y)) :
    (pg2 X Y Z h).angle 0 = cornerAngle X Y Z := rfl

set_option maxHeartbeats 1600000 in
/-- **Theorem 2.1 (vi), existence (Laczkovich, DCG 48 (2012), p. 335-336).** -/
theorem thm21_exist_vi (P : ConvPoly 6) (hrat : RationalPoly P) (hsym : ∀ i, P.side i = P.side (i + 3))
    (hang : ∀ i, P.angle i = 2 * Real.pi / 3) (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hsum : α + β + γ = Real.pi)
    (hγ : γ = Real.pi / 3 ∨ γ = 2 * Real.pi / 3) (hq : ∃ q : ℚ, Real.sin α / Real.sin β = q) :
    ∃ (N : ℕ) (T : PolyTiling N 6), T.P = P ∧ RegularPQ T.C ∧ angleAt T.C.model 0 = α ∧ angleAt T.C.model 1 = β ∧
      angleAt T.C.model 2 = γ ∧ Concl6 T.C T.P := by
  have hγpos : 0 < γ := by
    rcases hγ with h | h <;> rw [h] <;> linarith [Real.pi_pos]
  have hαlt : α + β < Real.pi := by linarith
  have hsa : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  have hsb : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  obtain ⟨r1, r2, hr1, hr2, hrr⟩ := rat_pos_ratio hsa hsb hq
  obtain ⟨u, w, hK, e1, e2, e3, e4, e5, e6⟩ := hex_edges P hang hsym
  obtain ⟨V0, H⟩ := hexPQ_of P u w hK e1 e2 e3 e4 e5
  obtain ⟨c1, c2, c3⟩ := piece_cross H
  obtain ⟨ε, hε, n0, n1, n2, hn0, hn1, hn2, d0, d1, d2⟩ :=
    common_unit (Erdos634.Laczkovich9z3.side_pos P 0) (hrat 0 1) (hrat 0 2)
  have sd0 : dist (P.v 0) (P.v 1) = n0 * ε := by rw [← d0]; rfl
  have sd1 : dist (P.v 1) (P.v 2) = n1 * ε := by rw [← d1]; rfl
  have sd2 : dist (P.v 2) (P.v 3) = n2 * ε := by rw [← d2]; rfl
  have sd3 : dist (P.v 3) (P.v 4) = n0 * ε := by rw [← d0, hsym 0]; rfl
  have sd4 : dist (P.v 4) (P.v 5) = n1 * ε := by rw [← d1, hsym 1]; rfl
  have sd5 : dist (P.v 5) (P.v 0) = n2 * ε := by rw [← d2, hsym 2]; rfl
  have hcov := hex_cover H
  have key : ∃ (N : ℕ) (T : PolyTiling N 6), T.P = P ∧ RegularPQ T.C ∧ angleAt T.C.model 2 = γ ∧
      dist (T.C.model.pts 1) (T.C.model.pts 2) = ε / r2 ∧ dist (T.C.model.pts 2) (T.C.model.pts 0) = ε / r1 := by
    rcases hγ with hγ | hγ
    · refine assemble3 P (pg1 _ _ _ c1) (pg1 _ _ _ c2) (pg1 _ _ _ c3) (pg1_hpg _ _ _ _) (pg1_hpg _ _ _ _) (pg1_hpg _ _ _ _)
        γ ε hε r1 r2 hr1 hr2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [pg1_angle, hγ]; exact hex_pi3 P hang 1
      · rw [pg1_angle, hγ]; exact hex_pi3 P hang 3
      · rw [pg1_angle, hγ]; exact hex_pi3 P hang 5
      · exact ⟨n1, n2, hn1, hn2, by rw [(pg1_sides _ _ _ c1).1]; exact sd1, by rw [(pg1_sides _ _ _ c1).2]; exact sd2⟩
      · exact ⟨n0, n1, hn0, hn1, by rw [(pg1_sides _ _ _ c2).1]; exact sd3, by rw [(pg1_sides _ _ _ c2).2]; exact sd4⟩
      · exact ⟨n2, n0, hn2, hn0, by rw [(pg1_sides _ _ _ c3).1]; exact sd5, by rw [(pg1_sides _ _ _ c3).2]; exact sd0⟩
      · rw [pg1_carrier, pg1_carrier, pg1_carrier]; exact hcov
      · rw [pg1_carrier, pg1_carrier]; exact disj_AB H
      · rw [pg1_carrier, pg1_carrier]; exact disj_AC H
      · rw [pg1_carrier, pg1_carrier]; exact disj_BC H
    · refine assemble3 P (pg2 _ _ _ c1) (pg2 _ _ _ c2) (pg2 _ _ _ c3) (pg2_hpg _ _ _ _) (pg2_hpg _ _ _ _) (pg2_hpg _ _ _ _)
        γ ε hε r1 r2 hr1 hr2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [pg2_angle, hγ]; exact hang 2
      · rw [pg2_angle, hγ]; exact hang 4
      · rw [pg2_angle, hγ]; exact hang 0
      · exact ⟨n2, n1, hn2, hn1, by rw [(pg2_sides _ _ _ c1).1]; exact sd2, by rw [(pg2_sides _ _ _ c1).2]; exact sd1⟩
      · exact ⟨n1, n0, hn1, hn0, by rw [(pg2_sides _ _ _ c2).1]; exact sd4, by rw [(pg2_sides _ _ _ c2).2]; exact sd3⟩
      · exact ⟨n0, n2, hn0, hn2, by rw [(pg2_sides _ _ _ c3).1]; exact sd0, by rw [(pg2_sides _ _ _ c3).2]; exact sd5⟩
      · rw [pg2_carrier, pg2_carrier, pg2_carrier]; exact hcov
      · rw [pg2_carrier, pg2_carrier]; exact disj_AB H
      · rw [pg2_carrier, pg2_carrier]; exact disj_AC H
      · rw [pg2_carrier, pg2_carrier]; exact disj_BC H
  obtain ⟨N, T, hTP, hreg, hA, hx, hy⟩ := key
  -- the model angles
  have p0 : 0 < angleAt T.C.model 0 := Erdos634.MarchFlank.cornerAngle_pos T.C.model 0
  have p1 : 0 < angleAt T.C.model 1 := Erdos634.MarchFlank.cornerAngle_pos T.C.model 1
  have hsm : angleAt T.C.model 0 + angleAt T.C.model 1 + angleAt T.C.model 2 = Real.pi := T.C.model.angleAt_sum
  have hsa' : 0 < Real.sin (angleAt T.C.model 0) := Real.sin_pos_of_pos_of_lt_pi p0 (by linarith [hA, hγpos])
  have hsb' : 0 < Real.sin (angleAt T.C.model 1) := Real.sin_pos_of_pos_of_lt_pi p1 (by linarith [hA, hγpos])
  have hrat' : Real.sin (angleAt T.C.model 0) / Real.sin (angleAt T.C.model 1) = slen T.C 0 / slen T.C 1 := sin_ratio_eq T.C
  have e0 : slen T.C 0 = ε / r2 := hx
  have e1' : slen T.C 1 = ε / r1 := hy
  rw [e0, e1'] at hrat'
  have hr1R : (0 : ℝ) < r1 := by exact_mod_cast hr1
  have hr2R : (0 : ℝ) < r2 := by exact_mod_cast hr2
  have hx1 : Real.sin (angleAt T.C.model 0) * r2 = r1 * Real.sin (angleAt T.C.model 1) := by
    have h : Real.sin (angleAt T.C.model 0) / Real.sin (angleAt T.C.model 1) = r1 / r2 := by
      have := hε.ne'
      have := hr1R.ne'
      have := hr2R.ne'
      rw [hrat']; field_simp
    rw [div_eq_div_iff hsb'.ne' hr2R.ne'] at h
    exact h
  have hcross : Real.sin α * Real.sin (angleAt T.C.model 1) = Real.sin (angleAt T.C.model 0) * Real.sin β := by
    apply mul_left_cancel₀ hr2R.ne'
    linear_combination (Real.sin (angleAt T.C.model 1)) * hrr - (Real.sin β) * hx1
  have hαα : α = angleAt T.C.model 0 :=
    angle_unique hα hβ p0 p1 (by linarith [hsm, hA]) hαlt hcross
  have hββ : angleAt T.C.model 1 = β := by linarith [hsm, hA, hαα]
  refine ⟨N, T, hTP, hreg, hαα.symm, hββ, hA, ?_⟩
  rw [hTP]
  refine ⟨rfl, hrat, hsym, hang, ?_, ?_⟩
  · rw [hA]; exact hγ
  · rw [← hαα, hββ]; exact hq

end Erdos634.Draft.Wk36

#print axioms Erdos634.Draft.Wk36.thm21_exist_vi
