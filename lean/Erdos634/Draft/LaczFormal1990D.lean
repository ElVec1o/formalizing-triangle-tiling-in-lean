-- Draft/LaczFormal1990D.lean -- Laczkovich, DCG 48 (2012), Lemma 3.9 (B4 area identity):
--   For a triangle T with `angleAt T 1 = π/4`, `volume T.carrier = sideOpp T 0 * sideOpp T 2 * √2 / 4`.
--   For a CongruentRegionDissection with such a model, `volume D.region = N * tile_area`.
--   These are the area-equation inputs that `lem39_b4_conditional_pi8` (LaczFormal1990C) needs.
--
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Lemma 3.9).
import Erdos634.Draft.LaczFormalThm21Area
import Erdos634.TriLawSin
import Erdos634.RegionDissection

open scoped Classical ENNReal
open MeasureTheory Erdos634.Geometry Erdos634.TilePlacement Erdos634.TriLawSin
open Erdos634.AreaDet Erdos634.CongruentArea Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal.Thm21

namespace Erdos634.Laczkovich.L1990D

/-! ## 1. |det T| = sideOpp(0) * sideOpp(2) * sin(angleAt T 1) -/

/-- The `abs_detTri` formula with the vertex-1 angle and sides 0 and 2. -/
theorem abs_detTri_angle1 (T : Tri) :
    |detTri T| = sideOpp T 0 * sideOpp T 2 * Real.sin (angleAt T 1) := by
  have hab := abs_detTri_ab T
  -- hab : |detTri T| = sideOpp T 0 * sideOpp T 1 * sin(angleAt T 2)
  have hJ1 := sin_angleAt_mul_sideOpp T 1
  -- hJ1 : sin(angleAt T 2) * sideOpp T 1 = sin(angleAt T 1) * sideOpp T 2
  have hJ12 : (1 : Fin 3) + 1 = 2 := rfl
  rw [hJ12] at hJ1
  -- now hJ1 : sin(angleAt T 2) * sideOpp T 1 = sin(angleAt T 1) * sideOpp T 2
  rw [hab]
  calc sideOpp T 0 * sideOpp T 1 * Real.sin (angleAt T 2)
      = sideOpp T 0 * (sideOpp T 1 * Real.sin (angleAt T 2)) := by ring
    _ = sideOpp T 0 * (Real.sin (angleAt T 2) * sideOpp T 1) := by ring
    _ = sideOpp T 0 * (Real.sin (angleAt T 1) * sideOpp T 2) := by rw [hJ1]
    _ = sideOpp T 0 * sideOpp T 2 * Real.sin (angleAt T 1) := by ring

/-! ## 2. Area of the model triangle for the π/4 angle -/

/-- **Model area formula for `angleAt 1 = π/4`.**
For a triangle with `angleAt T 1 = π/4`,
`volume T.carrier = ENNReal.ofReal (sideOpp T 0 * sideOpp T 2 * √2 / 4)`.
This is `(1/2) · a · b · sin(π/4) = (1/2) · a · b · (√2/2) = a · b · √2/4`. -/
theorem volume_model_pi4 (T : Tri) (h1 : angleAt T 1 = Real.pi / 4) :
    volume T.carrier = ENNReal.ofReal (sideOpp T 0 * sideOpp T 2 * Real.sqrt 2 / 4) := by
  rw [volume_tri_eq T, abs_detTri_angle1 T, h1]
  congr 1
  rw [Real.sin_pi_div_four]
  field_simp
  ring

/-! ## 3. Area equation for a congruent region dissection -/

/-- **Area equation for a congruent region dissection with model angle π/4 at vertex 1.**
If N congruent copies of a triangle T (with `angleAt T 1 = π/4`) tile a region R,
then `volume R = N * sideOpp T 0 * sideOpp T 2 * √2 / 4`.
This is the area-equation input for the Lemma 3.9 contradiction (B4 area identity). -/
theorem area_eq_of_congruent_pi4 {N : ℕ} (C : CongruentRegionDissection N)
    (h1 : angleAt C.model 1 = Real.pi / 4) :
    volume C.region = ENNReal.ofReal (N * (sideOpp C.model 0 * sideOpp C.model 2 * Real.sqrt 2 / 4)) := by
  have heq : volume C.region = (N : ℝ≥0∞) * volume C.model.carrier := by
    rw [volume_region_eq C.toRegionDissection]
    simp only [fun i => Erdos634.CongruentArea.volume_congruent (C.tiles_congruent i)]
    simp
  rw [heq, volume_model_pi4 C.model h1,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

end Erdos634.Laczkovich.L1990D

#check @Erdos634.Laczkovich.L1990D.abs_detTri_angle1
#check @Erdos634.Laczkovich.L1990D.volume_model_pi4
#check @Erdos634.Laczkovich.L1990D.area_eq_of_congruent_pi4
