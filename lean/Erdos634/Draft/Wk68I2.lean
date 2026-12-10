import Mathlib
import Erdos634.Draft.Wk68I
import Erdos634.Draft.Wk49E

/-!
# Wk68I2: non-vacuity of `lemma7R` on the standing Lemma 7 witness (item 15b)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
The skew L-hexagon `Wk49.Lskew` (vertices `(0,0), (10,0), (13,4), (8,4), (11,8), (6,8)`, `gamma = arccos (3/5)`) has side lengths `10, 5, 5, 5, 5, 10` (rational with `u0 = 1`) and `cos gamma = 3/5`;
it has a reflex vertex, so `lemma7R` is exercised on a genuinely non-convex polygon: `lemma7R_witness : exists k, TrapDecR 1 gL dL (loopRegion Lskew) k`.
-/

namespace Erdos634.Draft.Wk68

open Erdos634.Geometry Erdos634.Draft.Wk48 Erdos634.Draft.LaczFormal4E
open Erdos634.CertCoord (mkPt)

theorem norm_mkPt {a b c d r : ℝ} (hr : 0 ≤ r) (h : (a - c) ^ 2 + (b - d) ^ 2 = r ^ 2) : ‖mkPt a b - mkPt c d‖ = r := by
  have : ‖mkPt a b - mkPt c d‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two, Erdos634.CertCoord.mkPt_zero, Erdos634.CertCoord.mkPt_one, sq_abs]
    linarith
  exact (sq_eq_sq₀ (norm_nonneg _) hr).mp this

theorem ratSides_lskew : RatSides 1 Wk49.lskewA.P.v := by
  intro j
  have hv : ∀ i, Wk49.lskewA.P.v i = Wk49.wL i := fun i => Wk49.Lskew_v i
  rw [hv, hv]
  fin_cases j
  · refine ⟨10, ?_⟩
    show ‖Wk49.wL 1 - Wk49.wL 0‖ = _
    simp only [Wk49.wL]; norm_num
    exact norm_mkPt (by norm_num) (by norm_num)
  · refine ⟨5, ?_⟩
    show ‖Wk49.wL 2 - Wk49.wL 1‖ = _
    simp only [Wk49.wL]; norm_num
    exact norm_mkPt (by norm_num) (by norm_num)
  · refine ⟨5, ?_⟩
    show ‖Wk49.wL 3 - Wk49.wL 2‖ = _
    simp only [Wk49.wL]; norm_num
    exact norm_mkPt (by norm_num) (by norm_num)
  · refine ⟨5, ?_⟩
    show ‖Wk49.wL 4 - Wk49.wL 3‖ = _
    simp only [Wk49.wL]; norm_num
    exact norm_mkPt (by norm_num) (by norm_num)
  · refine ⟨5, ?_⟩
    show ‖Wk49.wL 5 - Wk49.wL 4‖ = _
    simp only [Wk49.wL]; norm_num
    exact norm_mkPt (by norm_num) (by norm_num)
  · refine ⟨10, ?_⟩
    show ‖Wk49.wL 0 - Wk49.wL 5‖ = _
    simp only [Wk49.wL]; norm_num
    exact norm_mkPt (by norm_num) (by norm_num)

/-- non-vacuity of `lemma7R` -/
theorem lemma7R_witness : ∃ k, TrapDecR 1 Wk49.gL Wk49.dL (loopRegion Wk49.Lskew) k :=
  lemma7R Wk49.gL_pos Wk49.std_L.2.1 Wk49.std_L.2.2.1 Wk49.std_L.2.2.2 one_pos (rc := 3 / 5)
    (by rw [Wk49.cos_gL]; norm_num) Wk49.lskewA ratSides_lskew

end Erdos634.Draft.Wk68
