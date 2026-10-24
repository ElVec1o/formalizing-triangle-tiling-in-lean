-- Draft/LaczFormalREG5CT3.lean -- CT3: a REAL `CongruentDissection` instance of `fan_codes_interior` (LaczFormalGraphCodes).
--   The 204-tile octagon (GenWit) is a `CongruentRegionDissection` of an octagon; `fan_codes_interior` is stated for `CongruentDissection N` (target a TRIANGLE),
--   so it does not apply to the octagon without a region version of the theorem.  RECLASSIFIED accordingly (see internal working notes).
--   Witness used instead: the equilateral triangle (0,0),(6,0),(3,3 sqrt 3) cut from its centroid into three congruent (30,30,120) tiles
--   (`Equilateral3` construction, tiles exposed).  The interior vertex V = centroid (3, sqrt 3) is a vertex of EVERY tile, so all three hypotheses hold;
--   conclusion obtained: cyclic fan data + code list of length |AtV|.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012) Sect. 4, Lemma 4.5), Beeson, Beeson-Zhang, Rosu.
import Erdos634.Draft.LaczFormalGraphCodes
import Erdos634.Draft.LaczFormalGraphWit
import Erdos634.Draft.Equilateral3

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.CentroidSplit Erdos634.Draft.SumTwoSquares

namespace Erdos634.Draft.LaczFormal.Graph.CT3

theorem ct3_dissection : ∃ (D : CongruentDissection 3) (V : Plane), V ∈ interior D.target.carrier ∧
    (∃ i k, (D.tile i).pts k = V) ∧ (∀ i, V ∈ (D.tile i).carrier → ∃ k, (D.tile i).pts k = V) := by
  set r : ℝ := Real.sqrt 3 with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hr2 : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have dT : det3 0 0 6 0 3 (3 * r) ≠ 0 := by unfold det3; nlinarith
  have d0 : det3 0 0 6 0 3 r ≠ 0 := by unfold det3; nlinarith
  have d1 : det3 6 0 3 (3 * r) 3 r ≠ 0 := by unfold det3; nlinarith
  have d2 : det3 3 (3 * r) 0 0 3 r ≠ 0 := by unfold det3; nlinarith
  set T : Tri := mkTri 0 0 6 0 3 (3 * r) dT
  set T0 : Tri := mkTri 0 0 6 0 3 r d0
  set T1 : Tri := mkTri 6 0 3 (3 * r) 3 r d1
  set T2 : Tri := mkTri 3 (3 * r) 0 0 3 r d2
  have hG : G T = mkPt 3 r := by
    unfold G
    ext i; fin_cases i <;> simp [T, mkTri, mkPt_zero, mkPt_one] <;> ring
  obtain ⟨hcov, h01, h12, h02⟩ := centroid_split T T0 T1 T2
    (by show mkPt (0 : ℝ) 0 = mkPt 0 0; rfl) (by show mkPt (6 : ℝ) 0 = mkPt 6 0; rfl)
    (by rw [hG]; rfl)
    (by show mkPt (6 : ℝ) 0 = mkPt 6 0; rfl) (by show mkPt (3 : ℝ) (3 * r) = mkPt 3 (3 * r); rfl)
    (by rw [hG]; rfl)
    (by show mkPt (3 : ℝ) (3 * r) = mkPt 3 (3 * r); rfl) (by show mkPt (0 : ℝ) 0 = mkPt 0 0; rfl)
    (by rw [hG]; rfl)
  have s36 : dist (mkPt (0 : ℝ) 0) (mkPt 6 0) = 6 := dsq _ _ _ _ _ (by norm_num) (by norm_num)
  have c1 : T1.Congruent T0 := by
    refine SssCongruent.congruent_of_dist_three ?_ ?_ ?_
    · show dist (mkPt (6 : ℝ) 0) (mkPt 3 (3 * r)) = dist (mkPt (0 : ℝ) 0) (mkPt 6 0)
      rw [s36]; exact dsq _ _ _ _ _ (by norm_num) (by nlinarith)
    · show dist (mkPt (3 : ℝ) (3 * r)) (mkPt 3 r) = dist (mkPt (6 : ℝ) 0) (mkPt 3 r)
      exact eqsq dist_nonneg dist_nonneg (by rw [dist_sq_mkPt, dist_sq_mkPt]; nlinarith)
    · show dist (mkPt (3 : ℝ) r) (mkPt 6 0) = dist (mkPt (3 : ℝ) r) (mkPt 0 0)
      exact eqsq dist_nonneg dist_nonneg (by rw [dist_sq_mkPt, dist_sq_mkPt]; nlinarith)
  have c2 : T2.Congruent T0 := by
    refine SssCongruent.congruent_of_dist_three ?_ ?_ ?_
    · show dist (mkPt (3 : ℝ) (3 * r)) (mkPt 0 0) = dist (mkPt (0 : ℝ) 0) (mkPt 6 0)
      rw [s36]; exact dsq _ _ _ _ _ (by norm_num) (by nlinarith)
    · show dist (mkPt (0 : ℝ) 0) (mkPt 3 r) = dist (mkPt (6 : ℝ) 0) (mkPt 3 r)
      exact eqsq dist_nonneg dist_nonneg (by rw [dist_sq_mkPt, dist_sq_mkPt]; nlinarith)
    · show dist (mkPt (3 : ℝ) r) (mkPt 3 (3 * r)) = dist (mkPt (3 : ℝ) r) (mkPt 0 0)
      exact eqsq dist_nonneg dist_nonneg (by rw [dist_sq_mkPt, dist_sq_mkPt]; nlinarith)
  have hVx : ∀ i : Fin 3, (![T0, T1, T2] i).pts 2 = mkPt 3 r := by
    intro i
    fin_cases i
    · show T0.pts 2 = mkPt 3 r
      simp [T0, mkTri_pts]
    · show T1.pts 2 = mkPt 3 r
      simp [T1, mkTri_pts]
    · show T2.pts 2 = mkPt 3 r
      simp [T2, mkTri_pts]
  refine ⟨⟨⟨T, ![T0, T1, T2], ?_, ?_⟩, T0, ?_⟩, mkPt 3 r, ?_, ⟨0, 2, rfl⟩, fun i _ => ⟨2, ?_⟩⟩
  · rw [← hcov]
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro ((h | h) | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h02 | exact h02.symm
  · intro i; fin_cases i
    · exact Tri.Congruent.refl T0
    · exact c1
    · exact c2
  · rw [← hG]
    exact (T.mem_interior_iff_coord_pos _).mpr (fun k => by rw [coord_G]; norm_num)
  · exact hVx i

/-- **Instance of `fan_codes_interior`** on the centroid of the equilateral triangle: all hypotheses proved, conclusion obtained
(for the constant labelling `idx = 1`; `fan_codes_interior` has no hypothesis on `idx`). -/
theorem fan_codes_interior_witness :
    ∃ (D : CongruentDissection 3) (V : Plane) (p q : AtV D.toDissection V → V2) (e : ℕ → AtV D.toDissection V) (l : List ℕ),
      (∀ s, SecOK (p s) (q s)) ∧ (∀ n, Par (p (e (n + 1))) (q (e n))) ∧
      l.length = Fintype.card (AtV D.toDissection V) ∧
      (∀ n < Fintype.card (AtV D.toDissection V), ∃ kk fl, l.getD n 0 = codeOf 1 kk fl) := by
  obtain ⟨D, V, hV, hvert, hcorner⟩ := ct3_dissection
  obtain ⟨p, q, e, kk, fl, l, hok, -, hP, -, -, -, -, hlen, hl⟩ := fan_codes_interior D (fun _ => 1) V hV hvert hcorner
  exact ⟨D, V, p, q, e, l, hok, hP, hlen, fun n hn => ⟨kk (e n), fl (e n), by simpa using hl n hn⟩⟩

end Erdos634.Draft.LaczFormal.Graph.CT3

#print axioms Erdos634.Draft.LaczFormal.Graph.CT3.ct3_dissection
#print axioms Erdos634.Draft.LaczFormal.Graph.CT3.fan_codes_interior_witness
