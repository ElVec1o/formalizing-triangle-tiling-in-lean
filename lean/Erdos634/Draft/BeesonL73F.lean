import Erdos634.Draft.BeesonL73D
import Erdos634.Draft.BeesonMap36f
import Erdos634.Draft.FluxERow2E
import Erdos634.Draft.LaczFormalThm21Area
import Erdos634.CongruentArea

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i): the area equation `|AB| = lam` (`area_side`), and `lemma75i_cond'` without `hX`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.5), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Normalisation (as in `Lemma75iStmt`): model tile with `c = sideLen D 2 = 1` the hypotenuse, right angle at model vertex 1, `a = sideLen D 0`, `b = sideLen D 1`, `a^2 + b^2 = 1`;
target isosceles with `|AB| = |BC|` and base angle `angleAt 0` equal to the model angle `alpha` at vertex 0.  Then `sin alpha = b`, `cos alpha = a`, tile area `ab/2`,
target area `|AB|^2 sin(pi - 2 alpha)/2 = |AB|^2 a b`, hence `N = 2 |AB|^2`, so `|AB| = lam` when `2 lam^2 = N`, `lam > 0`.  No mismatch with the printed `N = 2 X^2`.
`hBase` (`|AC| = 2 a lam`) is NOT proved here.
-/

open Erdos634.Draft.BeesonFan9 MeasureTheory Erdos634.Geometry Erdos634.AreaDet Erdos634.EdgeWordConversion Erdos634.CongruentArea
open scoped ENNReal

namespace Erdos634.Draft.BeesonL73

variable {N : ℕ}

theorem area_side (D : CongruentDissection N) {lam : ℝ} (hl0 : 0 < lam) (hlam : 2 * lam ^ 2 = N)
    (hpy : sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2) (hc1 : sideLen D 2 = 1)
    (hiso : dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2))
    (hang : D.target.angleAt 0 = D.model.angleAt 0) (hright : D.model.angleAt 1 = Real.pi / 2) :
    dist (D.target.pts 0) (D.target.pts 1) = lam := by
  set T := D.target with hT
  set M := D.model with hM
  have hoT2 : T.oppLen 2 = dist (T.pts 0) (T.pts 1) := rfl
  have hoT0 : T.oppLen 0 = dist (T.pts 1) (T.pts 2) := rfl
  have ha : sideLen D 0 = M.oppLen 2 := rfl
  have hb : sideLen D 1 = M.oppLen 0 := rfl
  have hc : sideLen D 2 = M.oppLen 1 := rfl
  set X := dist (T.pts 0) (T.pts 1) with hX
  have hX0 : T.oppLen 2 = T.oppLen 0 := by rw [hoT2, hoT0]; exact hiso
  have hAC : T.angleAt 2 = T.angleAt 0 := T.angle_eq_of_oppLen_eq (by decide) hX0
  have hsumT := T.angleAt_sum
  set α := M.angleAt 0 with hα
  have hB : T.angleAt 1 = Real.pi - 2 * α := by linarith
  have hsinB : Real.sin (T.angleAt 1) = 2 * Real.sin α * Real.cos α := by
    rw [hB, Real.sin_pi_sub, Real.sin_two_mul]
  -- target determinant
  have hdetT : |detTri T| = X * (Real.sin (T.angleAt 1) * X) := by
    have h1 := Erdos634.Draft.LaczFormal.Thm21.abs_detTri_vertex0 T
    have h2 := T.lawSin 1 0
    have e2 : Erdos634.TilePlacement.sideOpp T 2 = X := rfl
    have e1 : Erdos634.TilePlacement.sideOpp T 1 = T.oppLen 1 := rfl
    have e0 : Real.sin (T.angleAt 0) = Real.sin (Erdos634.TilePlacement.angleAt T 0) := rfl
    rw [e2, e1, ← e0] at h1
    rw [h1]
    have : T.oppLen 0 = X := by rw [← hX0]; rfl
    rw [this] at h2
    rw [h2]; ring
  -- model
  have hsinα : sideLen D 1 = Real.sin α := by
    have h := M.lawSin 1 0
    rw [hright, Real.sin_pi_div_two] at h
    rw [hb]
    have : M.oppLen 1 = 1 := by rw [← hc]; exact hc1
    rw [this] at h; linarith
  have hang1 : α ≤ Real.pi / 2 := by
    have := M.angleAt_sum
    have := M.angleAt_pos' 2
    linarith
  have hcosα : Real.cos α = sideLen D 0 := by
    have hc0 : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith [M.angleAt_pos' 0], hang1⟩
    have ha0 : 0 ≤ sideLen D 0 := dist_nonneg
    have hsq : Real.cos α ^ 2 = sideLen D 0 ^ 2 := by
      have := Real.sin_sq_add_cos_sq α
      rw [← hsinα] at this
      rw [hc1] at hpy
      nlinarith
    exact (pow_left_inj₀ hc0 ha0 two_ne_zero).mp hsq
  have hdetM : |detTri M| = sideLen D 0 * sideLen D 1 := by
    have h1 := Erdos634.Draft.LaczFormal.Thm21.abs_detTri_vertex0 M
    have e2 : Erdos634.TilePlacement.sideOpp M 2 = sideLen D 0 := rfl
    have e1 : Erdos634.TilePlacement.sideOpp M 1 = 1 := by rw [← hc1]; rfl
    have e0 : Real.sin (Erdos634.TilePlacement.angleAt M 0) = Real.sin α := rfl
    rw [e2, e1, e0, ← hsinα] at h1
    linarith
  have hpos : 0 < sideLen D 0 * sideLen D 1 := by
    rw [← hdetM]
    have h := Erdos634.Draft.LaczFormal.Thm21.abs_detTri_vertex0 M
    have e2 : Erdos634.TilePlacement.sideOpp M 2 = M.oppLen 2 := rfl
    have e1 : Erdos634.TilePlacement.sideOpp M 1 = M.oppLen 1 := rfl
    have : Real.sin (Erdos634.TilePlacement.angleAt M 0) = Real.sin α := rfl
    rw [h, e2, e1, this]
    have := M.oppLen_pos 2
    have := M.oppLen_pos 1
    have : 0 < Real.sin α := by
      rw [← hsinα, hb]; exact M.oppLen_pos 0
    positivity
  -- volumes
  have hvol := congruentDissection_volume_target D
  rw [Erdos634.Draft.LaczFormal.Thm21.volume_tri_eq, Erdos634.Draft.LaczFormal.Thm21.volume_tri_eq] at hvol
  have hreal := congrArg ENNReal.toReal hvol
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity)] at hreal
  rw [hdetT, hdetM, hsinB, hsinα, hcosα] at hreal
  rw [← hsinα] at hreal
  have hX2 : 2 * X ^ 2 = N := by
    have : (2 * X ^ 2 - N) * (sideLen D 0 * sideLen D 1) = 0 := by linear_combination 2 * hreal
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hpos.ne'
  have hXpos : 0 ≤ X := dist_nonneg
  have : X ^ 2 = lam ^ 2 := by linarith
  exact (pow_left_inj₀ hXpos hl0.le two_ne_zero).mp this

/-- `lemma75i_cond` with `hX` discharged by `area_side` (the area equation); `hBase` and the other named inputs remain hypotheses. -/
theorem lemma75i_cond' (D : CongruentDissection N) (hN : 0 < N) {lam : ℝ} (hirr : Irrational lam) (hl0 : 0 < lam)
    (hlam : 2 * lam ^ 2 = N) (hc1 : sideLen D 2 = 1)
    (hpy : sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2)
    (hiso : dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2))
    (hang : D.target.angleAt 0 = D.model.angleAt 0) (hright : D.model.angleAt 1 = Real.pi / 2)
    (hB : BoundaryAnalogue D (sideLen D 2)) (hA : CornerStep D (sideLen D 2) 0) (hC : CornerStep D (sideLen D 2) 2)
    (hBase : dist (D.target.pts 2) (D.target.pts 0) = 2 * sideLen D 0 * lam)
    (hb : ∃ e, OnSide D 0 e ∧ elen D e ≠ sideLen D 0) :
    ∃ x z : ℚ, sideLen D 0 = x * lam ∧ sideLen D 1 = z * lam :=
  lemma75i_cond D hN hirr hl0 hlam hc1 hB hA hC (area_side D hl0 hlam hpy hc1 hiso hang hright) hBase hb

end Erdos634.Draft.BeesonL73
#print axioms Erdos634.Draft.BeesonL73.lemma75i_cond'
