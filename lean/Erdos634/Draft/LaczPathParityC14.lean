import Erdos634.Draft.LaczPathParityC13

/-!
# Path parity (K), chunk C14: the extreme-abscissa set of a tile with pairwise distinct vertex abscissas is one vertex (NOTE, UNAUDITED)
Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.  Used to rule out vertical shared segments in the link DualAdj -> (A).
-/

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry

/-- vertex abscissas pairwise distinct (genericity of the direction, per tile). -/
def DistinctX (T : Tri) : Prop := ∀ k l, k ≠ l → T.pts k 0 ≠ T.pts l 0

theorem extreme_lo {T : Tri} (hd : DistinctX T) {P Q : Plane} (hP : P ∈ T.carrier) (hQ : Q ∈ T.carrier)
    (hP0 : P 0 = xlo T) (hQ0 : Q 0 = xlo T) : P = Q := by
  obtain ⟨k0, hk0⟩ := exists_vertex_x_eq_lo T
  set V := T.pts k0 with hV
  let C : Set Plane := {X | X = V ∨ xlo T < X 0}
  have hV0 : V 0 = xlo T := hk0
  have hC : Convex ℝ C := by
    intro X hX Y hY s t hs ht hst
    have e0 : s * xlo T + t * xlo T = xlo T := by rw [← add_mul, hst, one_mul]
    rcases hX with hX | hX <;> rcases hY with hY | hY
    · left; rw [hX, hY, ← add_smul, hst, one_smul]
    · by_cases ht0 : t = 0
      · left
        have hs1 : s = 1 := by linarith
        rw [ht0, hs1, hX]; simp
      · right
        have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
        rw [hX]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hV0]
        nlinarith [mul_pos htp (sub_pos.2 hY), e0]
    · by_cases hs0 : s = 0
      · left
        have ht1 : t = 1 := by linarith
        rw [hs0, ht1, hY]; simp
      · right
        have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        rw [hY]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hV0]
        nlinarith [mul_pos hsp (sub_pos.2 hX), e0]
    · right
      by_cases hs0 : s = 0
      · have ht1 : t = 1 := by linarith
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hs0, ht1]; linarith
      · have hsp : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith [mul_pos hsp (sub_pos.2 hX), mul_nonneg ht (sub_pos.2 hY).le, e0]
  have hsub : Set.range T.pts ⊆ C := by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = k0
    · left; rw [hk]
    · right
      have h1 := (carrier_x_mem T (subset_convexHull ℝ _ ⟨k, rfl⟩)).1
      have h2 := hd k k0 hk
      rw [hk0] at h2
      exact lt_of_le_of_ne h1 (Ne.symm h2)
  have hPC := convexHull_min hsub hC hP
  have hQC := convexHull_min hsub hC hQ
  rcases hPC with hPC | hPC
  · rcases hQC with hQC | hQC
    · rw [hPC, hQC]
    · exact absurd hQ0 (ne_of_gt hQC)
  · exact absurd hP0 (ne_of_gt hPC)

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.extreme_lo
