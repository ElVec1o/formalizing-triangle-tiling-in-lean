-- Draft/LaczFormalCombi6.lean -- Laczkovich, DCG 48 (2012), Lemma 3.8, COMPLETE for real tilings (normalised model):
--   `lem38_rect_all`: T a congruent dissection of a rectangle (`PolyTiling N 4`, all angles pi/2) whose model has its right angle at vertex 2:
--   the ratio of the two sides of the rectangle is a rational multiple of a/b (the perpendicular sides of the tile), in one of the two orders.
--   Regular tilings (corner counts of types 0, 1 equal at every point): `lem38_regular`, from Theorem 2.1 (`RG.theorem21_unconditional`) --
--   conclusions (i), (ii), (iii), (vii) give the ratio, (iv), (v), (vi), (ix) are impossible for M = 4, (viii) for angles pi/2.
--   Irregular (some point with different counts): `Combi4.lem38_irregular`.  Normalisation "right angle at vertex 2" = relabelling of the model.
-- Printed proof's use of [1, Theorem 2] (isosceles right case) is NOT needed (Combi4b `iso_rect_arith`).
-- NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Lemma 3.8, Theorem 2.1), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormalCombi4d
import Erdos634.Draft.LaczFormalThm21Final

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Laczkovich.Combi4

theorem exists_idx_region {N : ℕ} (C : CongruentRegionDissection N) :
    ∃ idx : Fin N → Equiv.Perm (Fin 3), ∀ i v, C.model.angleAt (idx i v) = (C.tile i).angleAt v := by
  choose idx hidx using fun i => Tri.Congruent.cornerAngle_perm (C.tiles_congruent i)
  exact ⟨idx, fun i v => hidx i v⟩

theorem ratio_of_comm {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : Comm x y) : ∃ r : ℚ, x / y = r := by
  obtain ⟨p, q, hp, hq, e⟩ := h
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  refine ⟨(q : ℚ) / p, ?_⟩
  push_cast
  rw [div_eq_div_iff hy.ne' hp']
  linarith

theorem lem38_regular {N : ℕ} (T : PolyTiling N 4) (hang : ∀ i, T.P.angle i = Real.pi / 2)
    (hγ : T.C.model.angleAt 2 = Real.pi / 2) (hreg : RegularPQ T.C) :
    (∃ q : ℚ, T.P.side 0 / T.P.side 3 = q * (sideOpp T.C.model 0 / sideOpp T.C.model 1)) ∨
    (∃ q : ℚ, T.P.side 3 / T.P.side 0 = q * (sideOpp T.C.model 0 / sideOpp T.C.model 1)) := by
  have hpi := Real.pi_pos
  have hrect := rect_of_angles T.P hang
  obtain ⟨hs2, hs1⟩ := side_rect T.P hrect
  have hab : sideOpp T.C.model 0 / sideOpp T.C.model 1 = Real.sin (T.C.model.angleAt 0) / Real.sin (T.C.model.angleAt 1) :=
    Erdos634.Draft.LaczFormal.Thm21.side_ratio_eq_sin T.C.model
  have hW := side_pos T.P 0
  have hH := side_pos T.P 3
  have hs0 : 0 < Real.sin (T.C.model.angleAt 0) := sin_angleAt_pos T.C.model 0
  have hs1' : 0 < Real.sin (T.C.model.angleAt 1) := sin_angleAt_pos T.C.model 1
  rw [hab]
  have h21 := Erdos634.Draft.LaczFormal.RG.theorem21_unconditional N 4 T hreg
  rcases h21 with c | c | c | c | c | c | c | c | c
  · -- (i)
    obtain ⟨-, -, hr⟩ := c
    rcases hr with ⟨q, hq⟩ | ⟨q, hq⟩
    · left; exact ⟨q, by rw [← hs1]; exact hq⟩
    · right; exact ⟨q, by rw [← hs1]; exact hq⟩
  · -- (ii)
    obtain ⟨hrat, -, hsin⟩ := c
    obtain ⟨r1, hr1⟩ := ratio_of_comm (side_pos T.P 0) (side_pos T.P 1) (hrat 0 1)
    obtain ⟨r2, hr2⟩ := ratio_of_comm hs0 hs1' hsin.1
    have hr2' : (r2 : ℝ) ≠ 0 := by
      intro h0; rw [h0] at hr2; exact absurd hr2 (div_pos hs0 hs1').ne'
    left
    refine ⟨r1 / r2, ?_⟩
    rw [← hs1, hr1, hr2]; push_cast; field_simp
  · -- (iii)
    obtain ⟨hrat, -, hsin⟩ := c
    obtain ⟨r1, hr1⟩ := ratio_of_comm (side_pos T.P 0) (side_pos T.P 1) (hrat 0 1)
    obtain ⟨r2, hr2⟩ := ratio_of_comm hs0 hs1' hsin.1
    have hr2' : (r2 : ℝ) ≠ 0 := by
      intro h0; rw [h0] at hr2; exact absurd hr2 (div_pos hs0 hs1').ne'
    left
    refine ⟨r1 / r2, ?_⟩
    rw [← hs1, hr1, hr2]; push_cast; field_simp
  · exact absurd c.1 (by norm_num)
  · obtain ⟨k, hk, hk4, -⟩ := c
    omega
  · exact absurd c.1 (by norm_num)
  · -- (vii)
    obtain ⟨hside, -, hαβ, -, -⟩ := c
    left
    refine ⟨1, ?_⟩
    have h3 : T.P.side 3 = T.P.side 0 := hside 3
    have hsa : Real.sin (T.C.model.angleAt 0) = Real.sin (T.C.model.angleAt 1) := congrArg Real.sin hαβ
    rw [h3, hsa, div_self hW.ne', div_self hs1'.ne']; simp
  · -- (viii)
    obtain ⟨-, -, hang8, -⟩ := c
    exfalso
    have := hang8 0
    rw [hang 0] at this
    rcases this with h | h <;> linarith
  · exact absurd c.1 (by norm_num)

/-- **Lemma 3.8 of Laczkovich (2012) for real tilings, all cases (normalised model).** -/
theorem lem38_rect_all {N : ℕ} (T : PolyTiling N 4) (hang : ∀ i, T.P.angle i = Real.pi / 2)
    (hγ : T.C.model.angleAt 2 = Real.pi / 2) :
    (∃ q : ℚ, T.P.side 0 / T.P.side 3 = q * (sideOpp T.C.model 0 / sideOpp T.C.model 1)) ∨
    (∃ q : ℚ, T.P.side 3 / T.P.side 0 = q * (sideOpp T.C.model 0 / sideOpp T.C.model 1)) := by
  obtain ⟨idx, hidx⟩ := exists_idx_region T.C
  by_cases h : ∃ X, cnt T.C idx X 0 ≠ cnt T.C idx X 1
  · exact lem38_irregular T idx hidx hang hγ h
  · push Not at h
    exact lem38_regular T hang hγ ⟨idx, hidx, fun X => by rw [← cnt_eq_cntR', ← cnt_eq_cntR']; exact h X⟩

end Erdos634.Laczkovich.Combi4

#print axioms Erdos634.Laczkovich.Combi4.lem38_regular
#print axioms Erdos634.Laczkovich.Combi4.lem38_rect_all
