import Mathlib
import Erdos634.Draft.Wk22Z51Real

/-!
# Wk22Z51Wit: the hypotheses of `Wk22Z51Real.z51_pair` (and `Wk22Z41Tiles.lemma41_tiles`) are satisfiable TOGETHER (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Beeson-Zhang (arXiv 2604.01314v1, Lemmas 4.1, 5.1), Zhang, Laczkovich.

Rule: a theorem whose hypotheses are unsatisfiable proves nothing.  The hypotheses of `z51_pair` are: `ZData D alpha` (model angles `(pi/3 - alpha, 2pi/3, alpha)` at `(0,1,2)`, `alpha` not a rational
multiple of `pi`), `a/b` rational, `c/a` irrational (`a,b,c = sideLen D 0,1,2`).  The 143-tiling `(3,5,7)` has `c/a = 7/3` rational, so it is NOT an instance; here the instance is the `K = 2` ladder
(4 congruent tiles) of the triangle `T1` with sides `a = 1`, `b = 2`, `c = sqrt 7` and angle `2 pi/3` opposite `c` (vertices `(1,0), (0,0), (-1, sqrt 3)`): `cos alpha = 5/(2 sqrt 7)`,
`cos (2 alpha) = 11/14` is not one of Niven's values, so `alpha` is not a rational multiple of `pi`.
* `z51_witness`: `exists D alpha, ZData D alpha /\ a/b rational /\ c/a irrational`.
Note (honest): the tiling is the self-similar ladder; Beeson-Zhang's Theorem 1.1 says tilings of triangles NOT similar to the tile with these properties have commensurable sides, so no instance with a
non-similar target is expected; Lemma 4.1/5.1 do not use that.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.EdgeWordConversion Erdos634.Draft.Wk22Z51Real Erdos634.Draft.Wk22Z41Tiles

namespace Erdos634.Draft.Wk22Z51Wit

theorem det_T1 : Erdos634.CertCoord.det3 1 0 0 0 (-1) (Real.sqrt 3) ≠ 0 := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  intro h
  unfold Erdos634.CertCoord.det3 at h
  nlinarith [h3]

/-- the triangle with sides `1, 2, sqrt 7` and the angle `2 pi/3` opposite `sqrt 7`. -/
noncomputable def T1 : Tri := Erdos634.CertCoord.mkTri 1 0 0 0 (-1) (Real.sqrt 3) det_T1

theorem T1_d01 : dist (T1.pts 0) (T1.pts 1) = 1 := by
  have h : dist (Erdos634.CertCoord.mkPt 1 0) (Erdos634.CertCoord.mkPt 0 0) ^ 2 = 1 ^ 2 := by
    rw [dist_mkPt_sq']; norm_num
  exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp h

theorem T1_d12 : dist (T1.pts 1) (T1.pts 2) = 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h : dist (Erdos634.CertCoord.mkPt 0 0) (Erdos634.CertCoord.mkPt (-1) (Real.sqrt 3)) ^ 2 = 2 ^ 2 := by
    rw [dist_mkPt_sq']; nlinarith
  exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp h

theorem T1_d20 : dist (T1.pts 2) (T1.pts 0) = Real.sqrt 7 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h : dist (Erdos634.CertCoord.mkPt (-1) (Real.sqrt 3)) (Erdos634.CertCoord.mkPt 1 0) ^ 2 = (Real.sqrt 7) ^ 2 := by
    rw [dist_mkPt_sq', Real.sq_sqrt (by norm_num)]; nlinarith
  exact (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 7)).mp h

theorem T1_opp0 : T1.oppLen 0 = 2 := T1_d12
theorem T1_opp1 : T1.oppLen 1 = Real.sqrt 7 := T1_d20
theorem T1_opp2 : T1.oppLen 2 = 1 := T1_d01

theorem z51_witness : ∃ (D : CongruentDissection (2 * 2)) (α : ℝ), ZData D α ∧
    (∃ q : ℚ, sideLen D 0 / sideLen D 1 = q) ∧ ¬ ∃ q : ℚ, sideLen D 2 / sideLen D 0 = q := by
  have hpi := Real.pi_pos
  have h7 : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have h7p : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have e1a : (1 : Fin 3) + 1 = 2 := by decide
  have e1b : (1 : Fin 3) + 2 = 0 := by decide
  have e2a : (2 : Fin 3) + 1 = 0 := by decide
  have e2b : (2 : Fin 3) + 2 = 1 := by decide
  -- the angle at vertex 1 is 2 pi/3
  have c1 : Real.cos (T1.angleAt 1) = -1 / 2 := by
    rw [Erdos634.Draft.G3CAng.cos_angleAt_opp T1 1 (by rw [e1a, T1_opp2]; norm_num) (by rw [e1b, T1_opp0]; norm_num),
      e1a, e1b, T1_opp2, T1_opp0, T1_opp1, h7]
    norm_num
  have g1 : T1.angleAt 1 = 2 * Real.pi / 3 := by
    have hc2 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
    refine Real.injOn_cos ⟨?_, ?_⟩ ⟨by positivity, by linarith⟩ (by rw [c1, hc2])
    · exact EuclideanGeometry.angle_nonneg _ _ _
    · exact EuclideanGeometry.angle_le_pi _ _ _
  -- alpha := the angle at vertex 2: cos alpha = 10 / (4 sqrt 7), cos (2 alpha) = 11/14
  have c2 : Real.cos (T1.angleAt 2) = 10 / (4 * Real.sqrt 7) := by
    rw [Erdos634.Draft.G3CAng.cos_angleAt_opp T1 2 (by rw [e2a, T1_opp0]; norm_num) (by rw [e2b, T1_opp1]; exact h7p),
      e2a, e2b, T1_opp0, T1_opp1, T1_opp2, h7]
    field_simp
    norm_num
  have c2' : Real.cos (2 * T1.angleAt 2) = ((11 / 14 : ℚ) : ℝ) := by
    rw [Real.cos_two_mul, c2, div_pow, mul_pow, h7]
    push_cast
    norm_num
  have hirr : ¬ ∃ q : ℚ, T1.angleAt 2 = (q : ℝ) * Real.pi := by
    rintro ⟨q, hq⟩
    have hn := _root_.niven (θ := 2 * T1.angleAt 2) ⟨2 * q, by rw [hq]; push_cast; ring⟩ ⟨11 / 14, c2'⟩
    rw [c2'] at hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    push_cast at hn
    rcases hn with h | h | h | h | h <;> linarith
  refine ⟨Erdos634.Laczkovich.L1990T1C.ladderCDT T1 2 (by norm_num), T1.angleAt 2, ⟨hirr, g1, rfl⟩, ?_, ?_⟩
  · have e0 : sideLen (Erdos634.Laczkovich.L1990T1C.ladderCDT T1 2 (by norm_num)) 0 = 1 := T1_d01
    have e1 : sideLen (Erdos634.Laczkovich.L1990T1C.ladderCDT T1 2 (by norm_num)) 1 = 2 := T1_d12
    exact ⟨1 / 2, by rw [e0, e1]; norm_num⟩
  · rintro ⟨q, hq⟩
    have e0 : sideLen (Erdos634.Laczkovich.L1990T1C.ladderCDT T1 2 (by norm_num)) 0 = 1 := T1_d01
    have e2 : sideLen (Erdos634.Laczkovich.L1990T1C.ladderCDT T1 2 (by norm_num)) 2 = Real.sqrt 7 := T1_d20
    rw [e0, e2] at hq
    have : Irrational (Real.sqrt 7) := by
      have h := Nat.Prime.irrational_sqrt (show Nat.Prime 7 by norm_num)
      simpa using h
    exact this ⟨q, by rw [← hq]; simp⟩

end Erdos634.Draft.Wk22Z51Wit

#print axioms Erdos634.Draft.Wk22Z51Wit.z51_witness
