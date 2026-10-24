import Erdos634.Draft.BeesonFan7Types

/-!
# SpokeLabels, part 10: the angle part of `hnob` (a `b` edge lying in the `b` edge `PR` is all of `PR` and has `alpha` at `P`, `gamma` at `R`)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 31), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

* `endpoints_of_segment`: two points of a segment `[P, R]` at distance `|PR|` are its endpoints.
* `hnob_angles`: a tile edge of length `b` lying in a segment `PR` of length `b` has `{P, R}` as endpoints; with `b != a, c` its endpoint angles are `alpha, gamma`; if `gamma`
  is not at `P` (this is `hPgamma_31`'s conclusion) then `alpha` is at `P` and `gamma` at `R`.

NOT proved here (see PROGRESS_FAN.md): the rest of `hnob`.  The outline "two `alpha` at `P`, `l8_boundary_vertex` gives (1,1,1)" does not go through as
stated, because `l8_boundary_vertex` needs a tile with `gamma` AT `P` and `hPgamma_31` says there is none among the chain tiles in `PR`.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem endpoints_of_segment {P R X Y : Plane} (hPR : P ≠ R) (hX : X ∈ segment ℝ P R) (hY : Y ∈ segment ℝ P R)
    (hd : dist X Y = dist P R) : (X = P ∧ Y = R) ∨ (X = R ∧ Y = P) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hX
  obtain ⟨c, d, hc, hd', hcd, rfl⟩ := hY
  have hdiff : a • P + b • R - (c • P + d • R) = (b - d) • (R - P) := by
    have : a = 1 - b := by linarith
    have : c = 1 - d := by linarith
    subst_vars; module
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, dist_eq_norm, ← norm_neg (P - R), neg_sub] at hd
  have hpos : 0 < ‖R - P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hPR.symm)
  have habs : |b - d| = 1 := by
    have := mul_right_cancel₀ hpos.ne' (hd.trans (one_mul _).symm)
    exact this
  have hb1 : b ≤ 1 := by linarith
  have hd1 : d ≤ 1 := by linarith
  rcases abs_cases (b - d) with ⟨h1, -⟩ | ⟨h1, -⟩
  · have hb' : b = 1 := by linarith
    have hd'' : d = 0 := by linarith
    have ha' : a = 0 := by linarith
    have hc' : c = 1 := by linarith
    right; subst hb' hd'' ha' hc'; simp
  · have hb' : b = 0 := by linarith
    have hd'' : d = 1 := by linarith
    have ha' : a = 1 := by linarith
    have hc' : c = 0 := by linarith
    left; subst hb' hd'' ha' hc'; simp

/-- **Angle part of `hnob`.** -/
theorem hnob_angles (D : CongruentDissection N) (i : Fin N) (j : Fin 3) {P R : Plane} (hPR : P ≠ R)
    (hbPR : dist P R = dist (D.model.pts 0) (D.model.pts 2))
    (hba : dist (D.model.pts 0) (D.model.pts 2) ≠ dist (D.model.pts 1) (D.model.pts 2))
    (hbc : dist (D.model.pts 0) (D.model.pts 2) ≠ dist (D.model.pts 0) (D.model.pts 1))
    (hα2 : mA D 0 ≠ mA D 2)
    (hedge : (D.tile i).edge j ⊆ segment ℝ P R)
    (hbe : dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.model.pts 0) (D.model.pts 2))
    (hnoγP : (D.tile i).localAngle P ≠ mA D 2) :
    (D.tile i).localAngle P = mA D 0 ∧ (D.tile i).localAngle R = mA D 2 ∧
      (((D.tile i).pts j = P ∧ (D.tile i).pts (j + 1) = R) ∨ ((D.tile i).pts j = R ∧ (D.tile i).pts (j + 1) = P)) := by
  have hX : (D.tile i).pts j ∈ segment ℝ P R := hedge (left_mem_segment _ _ _)
  have hY : (D.tile i).pts (j + 1) ∈ segment ℝ P R := hedge (right_mem_segment _ _ _)
  have hends := endpoints_of_segment hPR hX hY (hbe.trans hbPR.symm)
  have hang := b_edge_angles D i j (j + 1) (fin3_ne_one j).symm hbe hba hbc
  rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2] at hang
    rcases hang with ⟨u, v⟩ | ⟨u, v⟩
    · exact ⟨u, v, Or.inl ⟨h1, h2⟩⟩
    · exact absurd u hnoγP
  · rw [h1, h2] at hang
    rcases hang with ⟨u, v⟩ | ⟨u, v⟩
    · exact absurd v hnoγP
    · exact ⟨v, u, Or.inr ⟨h1, h2⟩⟩

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.endpoints_of_segment
#print axioms Erdos634.Draft.BeesonFan.hnob_angles
