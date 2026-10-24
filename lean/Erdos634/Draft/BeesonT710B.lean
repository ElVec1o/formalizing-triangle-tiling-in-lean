import Mathlib
import Erdos634.Draft.BeesonT710A

/-!
# Beeson 1206.1974v7 Theorem 7.10, construction half, part B: quadratic and double quadratic tilings

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974v7, Theorem 7.10), Beeson-Rosu, Zhang, Laczkovich, Herdt.
Formalization debt, not progress on the /goal outcomes.

Printed clauses covered here (existence only; the "only if" is `BeesonT710Final`):
* (iii) `quadratic_iii`: N = k*k, the right isosceles triangle `(0,0),(k,0),(0,k)` is dissected into `k*k` copies of `(0,0),(1,0),(0,1)`.
* (i) `double_quadratic`: N = 2k^2 = k*k + k*k, EVERY isosceles triangle (apex `(X,0)`, base `(0,-Y)-(0,Y)`, X,Y>0 arbitrary reals) is dissected
  into `k*k + k*k` congruent right triangles with legs `X/k`, `Y/k`.
-/

namespace Erdos634.Draft.BeesonT710

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MirrorGauge Erdos634.AreaDet Erdos634.Subdivision MeasureTheory

theorem tri_ext (T U : Tri) (h : T.pts = U.pts) : T = U := by
  cases T; cases U; simp only at h; subst h; rfl

theorem hind (T : Tri) : AffineIndependent ℝ ![T.pts 0, T.pts 1, T.pts 2] := by
  have : (![T.pts 0, T.pts 1, T.pts 2] : Fin 3 → Plane) = T.pts := by funext i; fin_cases i <;> rfl
  rw [this]; exact T.indep

/-- The `k²` ladder subdivision of `kT` (homothety about vertex `0`), as a `Dissection`. -/
noncomputable def ladderT (T : Tri) (k : ℕ) (hk : 0 < k) : Dissection (k * k) :=
  ladderDissection (T.pts 0) (T.pts 1) (T.pts 2) (hind T) k hk

theorem ladderT_target_pts (T : Tri) (k : ℕ) (hk : 0 < k) :
    (ladderT T k hk).target.pts = ![T.pts 0, T.pts 0 + (k : ℝ) • (T.pts 1 - T.pts 0),
      T.pts 0 + (k : ℝ) • (T.pts 2 - T.pts 0)] := by
  funext i
  fin_cases i
  · rfl
  · show P (T.pts 0) (T.pts 1) (T.pts 2) k 0 = _
    simp [P]
  · show P (T.pts 0) (T.pts 1) (T.pts 2) 0 k = _
    simp [P]

theorem ladderT_congr (T : Tri) (k : ℕ) (hk : 0 < k) (n : Fin (k * k)) :
    T.Congruent ((ladderT T k hk).tile n) := by
  have h := ladderDissection_congruent (T.pts 0) (T.pts 1) (T.pts 2) (hind T) k hk n
  have e : (⟨![T.pts 0, T.pts 1, T.pts 2], hind T⟩ : Tri) = T := tri_ext _ _ (by
    funext i; fin_cases i <;> rfl)
  rw [e] at h
  exact h

/-- **The quadratic tiling**: `H(kx, ky)` is dissected into `k*k` copies of `H(x, y)`. -/
noncomputable def quadCD (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (k : ℕ) (hk : 0 < k) :
    CongruentDissection (k * k) where
  toDissection := ladderT (Hm x y hx hy) k hk
  model := Hm x y hx hy
  tiles_congruent := fun n => (ladderT_congr (Hm x y hx hy) k hk n).symm

theorem quadCD_target (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (k : ℕ) (hk : 0 < k) :
    (quadCD x y hx hy k hk).target = Hm ((k : ℝ) * x) ((k : ℝ) * y) (by positivity) (by positivity) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  apply tri_ext
  show (ladderT (Hm x y hx hy) k hk).target.pts = _
  rw [ladderT_target_pts]
  funext i
  fin_cases i
  · rfl
  · ext j; fin_cases j <;> simp [Hm, mkPt_zero, mkPt_one]
  · ext j; fin_cases j <;> simp [Hm, mkPt_zero, mkPt_one]

/-- **Clause (i), double quadratic tiling.** Every isosceles triangle `ISO(X,Y)` is dissected into `k*k + k*k` congruent right triangles. -/
noncomputable def doubleQuadCD (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (k : ℕ) (hk : 0 < k) :
    CongruentDissection (k * k + k * k) :=
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  glueMirror X Y hX hY (quadCD (X / k) (Y / k) (by positivity) (by positivity) k hk) (by
    rw [quadCD_target]
    apply tri_ext
    funext i; fin_cases i <;> (ext j; fin_cases j <;> simp [Hm, mkPt_zero, mkPt_one] <;> field_simp))

theorem doubleQuadCD_target (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (k : ℕ) (hk : 0 < k) :
    (doubleQuadCD X Y hX hY k hk).target = ISO X Y hX hY := rfl

theorem doubleQuadCD_model (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (k : ℕ) (hk : 0 < k) :
    (doubleQuadCD X Y hX hY k hk).model = Hm (X / k) (Y / k) (by
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      positivity) (by
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      positivity) := rfl

/-- **Clause (iii)**: the right isosceles triangle with legs `k` is dissected into `k*k` copies of the right isosceles triangle with legs `1`. -/
theorem quadratic_iii (k : ℕ) (hk : 0 < k) :
    ∃ D : CongruentDissection (k * k),
      D.target.pts = ![mkPt 0 0, mkPt k 0, mkPt 0 k] ∧ D.model.pts = ![mkPt 0 0, mkPt 1 0, mkPt 0 1] := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨quadCD 1 1 one_pos one_pos k hk, ?_, rfl⟩
  rw [quadCD_target]
  funext i; fin_cases i <;> (ext j; fin_cases j <;> simp [Hm, mkPt_zero, mkPt_one])

/-- Witness that the data of clause (i) is real: the isosceles triangle `ISO(3,2)` with `N = 2*2*... ` for `k = 2`, `N = 8`. -/
theorem double_quadratic_witness :
    ∃ D : CongruentDissection (2 * 2 + 2 * 2), D.target = ISO 3 2 (by norm_num) (by norm_num) :=
  ⟨doubleQuadCD 3 2 (by norm_num) (by norm_num) 2 (by norm_num), rfl⟩

end Erdos634.Draft.BeesonT710

#print axioms Erdos634.Draft.BeesonT710.glueMirror
#print axioms Erdos634.Draft.BeesonT710.doubleQuadCD
#print axioms Erdos634.Draft.BeesonT710.quadratic_iii
#print axioms Erdos634.Draft.BeesonT710.double_quadratic_witness
