import Erdos634.Draft.BeesonFan2L74
import Erdos634.ARAGeom
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# VertexFan 3, part 1: Beeson Lemma 7.4, the geometric shape `|AB| = lambda`, `|CA| = 2 a lambda` is a THEOREM

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 7.4), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed proof of Lemma 7.4: with `X = |AB|`, the area equation `2 X^2 = N` gives `X = lambda`, and the right triangle `ABM` (similar
to the tile) gives `|AC| = 2 a lambda`.  Here both are derived from a real `CongruentDissection` by `area_heron` and the law of cosines:
`l74_shape`.  Hypotheses (all printed context of Section 7, none about the edge words):
* target `pts 0 = A`, `pts 1 = B`, `pts 2 = C` with `|AB| = |BC|` (isosceles);
* base angle at `A` equals the model angle `beta` at `m0` (opposite the side `b = sideLen D 1`);
* the tile has sides `(a, b, 1)` with `a^2 + b^2 = 1` (printed: apex angle `2 alpha`, `beta = pi/2 - alpha`, i.e. `gamma = pi/2`; the
  printed proof uses it silently in `sin 2 alpha = 2 sin alpha sin beta`).
`l74_full` plugs this into `l74_real`: no hypotheses on `|AB|`, `|CA|` remain.  The geometric part after the determinant dichotomy
(`2 alpha = m beta`, Lemma 4.3, `m = 3, 4`) is still not wired.
-/

open IntermediateField Erdos634.Geometry Erdos634.EdgeWordConversion Erdos634.BeesonMap24b

namespace Erdos634.BeesonFan3

variable {N : ℕ}

theorem l74_shape (D : CongruentDissection N) {lam : ℝ} (hlam0 : 0 < lam) (hlam : 2 * lam ^ 2 = N)
    (hright : sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2) (hc : sideLen D 2 = 1)
    (hiso : dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2))
    (hbase : EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) =
      EuclideanGeometry.angle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2)) :
    dist (D.target.pts 0) (D.target.pts 1) = lam ∧
      dist (D.target.pts 2) (D.target.pts 0) = 2 * sideLen D 0 * lam := by
  have ea : sideLen D 0 = dist (D.model.pts 0) (D.model.pts 1) := rfl
  have eb : sideLen D 1 = dist (D.model.pts 1) (D.model.pts 2) := rfl
  have ec : sideLen D 2 = dist (D.model.pts 2) (D.model.pts 0) := rfl
  have hm01 : D.model.pts 0 ≠ D.model.pts 1 := fun h => by
    have := D.model.indep.injective h; exact absurd this (by decide)
  have hm12 : D.model.pts 1 ≠ D.model.pts 2 := fun h => by
    have := D.model.indep.injective h; exact absurd this (by decide)
  have ha : 0 < sideLen D 0 := by rw [ea]; exact dist_pos.mpr hm01
  have hb : 0 < sideLen D 1 := by rw [eb]; exact dist_pos.mpr hm12
  have ht20 : D.target.pts 2 ≠ D.target.pts 0 := fun h => by
    have := D.target.indep.injective h; exact absurd this (by decide)
  have hY : 0 < dist (D.target.pts 2) (D.target.pts 0) := dist_pos.mpr ht20
  set a := sideLen D 0 with ha_def
  set b := sideLen D 1 with hb_def
  set X := dist (D.target.pts 0) (D.target.pts 1) with hX_def
  set Y := dist (D.target.pts 2) (D.target.pts 0) with hY_def
  set cb := Real.cos (EuclideanGeometry.angle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2)) with hcb
  have hb2 : b ^ 2 = 1 - a ^ 2 := by rw [hc] at hright; linarith
  -- law of cosines in the model at m0: cos beta = a
  have hl1 := EuclideanGeometry.law_cos (D.model.pts 1) (D.model.pts 0) (D.model.pts 2)
  rw [← eb, dist_comm (D.model.pts 1) (D.model.pts 0), ← ea, ← ec, hc] at hl1
  have hcosb : cb = a := by
    have : 2 * a * (cb - a) = 0 := by nlinarith [hl1, hb2]
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  -- law of cosines in the target at A
  have hl2 := EuclideanGeometry.law_cos (D.target.pts 1) (D.target.pts 0) (D.target.pts 2)
  have hl2' : dist (D.target.pts 1) (D.target.pts 2) * dist (D.target.pts 1) (D.target.pts 2) =
      X * X + Y * Y - 2 * X * Y * cb := by
    rw [hcb, ← hbase]
    rw [dist_comm (D.target.pts 1) (D.target.pts 0)] at hl2
    exact hl2
  rw [← hiso] at hl2'
  have hYe : Y = 2 * a * X := by
    have : Y * (Y - 2 * X * cb) = 0 := by nlinarith [hl2']
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · rw [hcosb] at h; linarith
  -- area equation
  have hH := Erdos634.ARA.area_heron D
  have o0 : D.model.oppLen 0 = b := rfl
  have o1 : D.model.oppLen 1 = 1 := by rw [← hc]; rfl
  have o2 : D.model.oppLen 2 = a := ea.symm
  have t0 : D.target.oppLen 0 = X := by
    show dist (D.target.pts 1) (D.target.pts 2) = X; rw [← hiso]
  have t1 : D.target.oppLen 1 = Y := rfl
  have t2 : D.target.oppLen 2 = X := rfl
  rw [o0, o1, o2, t0, t1, t2] at hH
  have hmod : Erdos634.ARA.Hh b 1 a = 4 * a ^ 2 * b ^ 2 := by
    unfold Erdos634.ARA.Hh
    linear_combination (-(b ^ 2 - (1 - a ^ 2))) * hb2
  have htar : Erdos634.ARA.Hh X Y X = 16 * a ^ 2 * b ^ 2 * X ^ 4 := by
    unfold Erdos634.ARA.Hh
    rw [hYe]
    linear_combination (-16 * a ^ 2 * X ^ 4) * hb2
  rw [hmod, htar] at hH
  have hN2 : (N : ℝ) ^ 2 = 4 * X ^ 4 := by
    have hk : (4 * a ^ 2 * b ^ 2) * ((N : ℝ) ^ 2) = (4 * a ^ 2 * b ^ 2) * (4 * X ^ 4) := by
      linear_combination hH
    exact mul_left_cancel₀ (by positivity) hk
  have hX0 : 0 < X := by
    by_contra hn
    have h0 : X = 0 := le_antisymm (not_lt.mp hn) dist_nonneg
    rw [h0] at hYe; linarith
  have hN : (N : ℝ) = 2 * X ^ 2 := by
    have h1 : ((N : ℝ)) ^ 2 = (2 * X ^ 2) ^ 2 := by rw [hN2]; ring
    exact (pow_left_inj₀ (Nat.cast_nonneg N) (by positivity) two_ne_zero).mp h1
  have hXl : X = lam := by
    have : X ^ 2 = lam ^ 2 := by linarith
    exact (pow_left_inj₀ hX0.le hlam0.le two_ne_zero).mp this
  refine ⟨hXl, ?_⟩
  rw [hYe, hXl]

/-- **Beeson Lemma 7.4, arithmetic + shape, no hypotheses on `|AB|`, `|CA|`.** -/
theorem l74_full (D : CongruentDissection N) {lam : ℝ} (hirr : Irrational lam) (hlam0 : 0 < lam) (hlam : 2 * lam ^ 2 = N)
    (hright : sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2) (hc : sideLen D 2 = 1)
    (hiso : dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2))
    (hbase : EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) =
      EuclideanGeometry.angle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2)) :
    ((sideLen D 0 ∈ adjoin ℚ {lam} ∧ sideLen D 1 ∈ adjoin ℚ {lam}) ∨
      (∃ p q r s t u : ℕ, q = 0 ∧ t = 0 ∧ s = 0 ∧ r = 0 ∧ 0 < p ∧ sideLen D 0 = lam / p ∧
        sideLen D 0 ∈ adjoin ℚ {lam})) := by
  obtain ⟨h1, h2⟩ := l74_shape D hlam0 hlam hright hc hiso hbase
  exact Erdos634.BeesonFan2.l74_real D hirr hlam hc h1 h2

end Erdos634.BeesonFan3

#print axioms Erdos634.BeesonFan3.l74_shape
#print axioms Erdos634.BeesonFan3.l74_full
