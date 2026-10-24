import Mathlib
import Erdos634.Draft.BeesonT710E
import Erdos634.Draft.BeesonMap36e

/-!
# Beeson 1206.1974v7 Theorem 7.10 (isosceles targets tiled by a right-angled tile): construction clauses and what the printed "only if" can and cannot be

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974v7, Theorem 7.8, Theorem 7.10 and their proofs), Beeson-Rosu, Zhang, Laczkovich, Herdt.
Formalization debt, not progress on the /goal outcomes.

PRINTED STATEMENT (1206.1974v7, Theorem 7.10, text line 849).  Given `N > 1`, the isosceles triangles ABC that can be `N`-tiled by a right-angled tile (angles `α, β, π/2`) are:
(i) if `N/2` is a square, any isosceles triangle (by a double quadratic tiling);
(ii) if `N/2` is a sum of two squares, the isosceles triangle with base angles `β` and tile `(α,β,π/2)` can be `N`-tiled **iff** `tan β = r/p` where `N/2 = r² + p²`;
(iii) if `N` is a square, the right isosceles ABC can be `N`-tiled by a quadratic tiling;
(iv) if `N` is six times a square, the isosceles triangle with base angles `π/6` can be `N`-tiled by the tile `α = π/3`, `β = π/6`;
(v) if none applies, no isosceles triangle can be `N`-tiled by any tile.

WHAT IS PROVED HERE (Lean, no `sorry`, standard axioms; reading: "tiled" = `CongruentDissection N` with the tile a right triangle, congruence incl. reflections):
* `thm710_i`   : clause (i), every isosceles `ISO(X,Y)` (all `X,Y > 0`; every isosceles triangle is congruent to one of these) is dissected into `k*k + k*k = 2k²` right triangles with legs `X/k, Y/k`.
* `thm710_ii_if`: clause (ii), the "if" direction: for naturals `p, r > 0` the isosceles triangle `ISO(p s, r s)`, `s = sqrt(p²+r²)`, whose base angle has `tan = X/Y = p/r`, is dissected into `2(p²+r²)` copies of the right triangle with legs `p, r`
  (biquadratic tiling = altitude + two quadratic tilings; `p, r` are interchangeable so `tan β = r/p` and `p/r` both occur).
* `thm710_iii` : clause (iii), the right isosceles triangle with legs `k` is dissected into `k*k` copies of the unit right isosceles triangle.
* `thm710_ii_only_if_fails_N50`: the printed "iff" in (ii) is FALSE as literally stated: `N = 50`, `N/2 = 25 = 3² + 4² = 5²`; the isosceles triangle with `tan β = 2` is `50`-tiled (clause (i), `k = 5`), yet `2 ≠ r/p` for every `r² + p² = 25` with `p, r > 0`.
  Correct reading: (ii) is "if", and "only if" only when `N/2` is not a square.  (A second slip, shared with Theorem 7.6, is that Beeson's route to (ii) passes through Theorem 7.8 whose printed proof asserts `N` even; `BeesonOther1206F.lemma20_N_even_false`, `N = 9`.)
* `thm710_N_necessary`: the "only if" at the level of `N` that IS available: `BeesonMap36.thm78_real` re-exported for isosceles non-equilateral targets with a right tile: `Thm78Conc N` (N a square, 2·square, 6·square, or even and a sum of two squares) or the irrational case with `N` even and not `2k²`.

NOT PROVED (recorded in internal working notes): clause (iv) construction (needs the 3-tile dissection of the 30-60-90 triangle transported to the `k²` ladder cells), the "only if" `tan β = r/p` of (ii) for `N/2` not a square
(needs Lemma 7.5 in the irrational-angle case, the open row BM-L75 `BoundaryAnalogue`; rational angles need Laczkovich's list) and clause (v).
-/

namespace Erdos634.Draft.BeesonT710

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MirrorGauge Erdos634.AreaDet Erdos634.Subdivision MeasureTheory

/-- Clause (i). -/
theorem thm710_i (k : ℕ) (hk : 0 < k) (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) :
    ∃ D : CongruentDissection (k * k + k * k), D.target = ISO X Y hX hY ∧
      ∃ (hx : 0 < X / k) (hy : 0 < Y / k), D.model = Hm (X / k) (Y / k) hx hy := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  exact ⟨doubleQuadCD X Y hX hY k hk, rfl, by positivity, by positivity, rfl⟩

/-- Clause (ii), "if". -/
theorem thm710_ii_if (p r : ℕ) (hp : 0 < p) (hr : 0 < r) :
    ∃ (X Y : ℝ) (hX : 0 < X) (hY : 0 < Y) (D : CongruentDissection ((p * p + r * r) + (p * p + r * r))),
      X = p * Real.sqrt ((p : ℝ) ^ 2 + (r : ℝ) ^ 2) ∧ Y = r * Real.sqrt ((p : ℝ) ^ 2 + (r : ℝ) ^ 2) ∧
      X / Y = (p : ℝ) / r ∧ D.target = ISO X Y hX hY ∧
      ∃ (hx : 0 < (p : ℝ)) (hy : 0 < (r : ℝ)), D.model = Hm p r hx hy := by
  have hP : (0 : ℝ) < p := by exact_mod_cast hp
  have hR : (0 : ℝ) < r := by exact_mod_cast hr
  set q : ℝ := (p : ℝ) ^ 2 + (r : ℝ) ^ 2 with hqdef
  have hq : 0 < q := by positivity
  set w : ℝ := 1 / Real.sqrt q with hwdef
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hw0 : 0 < w := by positivity
  have hw : (((p : ℝ)) ^ 2 + (r : ℝ) ^ 2) * w ^ 2 = 1 := by
    rw [hwdef, div_pow, Real.sq_sqrt hq.le]; field_simp; exact hqdef.symm
  obtain ⟨hX, hY, D, hT, hM⟩ := biquadH_core (p : ℝ) (r : ℝ) w p r hp hr rfl rfl hP hR hw0 hw
  have hqw : q * w = Real.sqrt q := by
    rw [hwdef]; field_simp; rw [Real.sq_sqrt hq.le]
  have hXe : Xs (p : ℝ) (r : ℝ) w = p * Real.sqrt q := by
    unfold Xs; rw [← hqw]; ring
  have hYe : Ys (p : ℝ) (r : ℝ) w = r * Real.sqrt q := by
    unfold Ys; rw [← hqw]; ring
  refine ⟨Xs p r w, Ys p r w, hX, hY, glueMirror _ _ hX hY D hT, hXe, hYe, ?_, rfl, hP, hR, hM⟩
  rw [hXe, hYe]; field_simp

/-- Clause (iii). -/
theorem thm710_iii (k : ℕ) (hk : 0 < k) :
    ∃ D : CongruentDissection (k * k),
      D.target.pts = ![mkPt 0 0, mkPt k 0, mkPt 0 k] ∧ D.model.pts = ![mkPt 0 0, mkPt 1 0, mkPt 0 1] :=
  quadratic_iii k hk

/-- The printed "iff" of clause (ii) fails as stated: `N = 50`. -/
theorem thm710_ii_only_if_fails_N50 :
    (∃ D : CongruentDissection (5 * 5 + 5 * 5), D.target = ISO 2 1 (by norm_num) (by norm_num)) ∧
    (5 * 5 + 5 * 5 = 2 * 25) ∧
    ¬ ∃ p r : ℕ, 0 < p ∧ 0 < r ∧ p ^ 2 + r ^ 2 = 25 ∧ ((2 : ℝ) / 1 = (r : ℝ) / p) := by
  refine ⟨⟨doubleQuadCD 2 1 (by norm_num) (by norm_num) 5 (by norm_num), rfl⟩, by norm_num, ?_⟩
  rintro ⟨p, r, hp, hr, hsum, hrat⟩
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h2 : (r : ℝ) = 2 * p := by field_simp at hrat; linarith
  have h3 : r = 2 * p := by exact_mod_cast h2
  subst h3
  have : p ≤ 5 := by nlinarith
  interval_cases p <;> omega

/-- The available "only if" at the level of `N` (Beeson Theorem 7.8, Lean `thm78_real`). -/
theorem thm710_N_necessary {N : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j)
    (hne : ¬ Erdos634.Draft.TheoremPConditional.Equilateral D)
    {α β : ℝ} (ht : Erdos634.Draft.LaczFormal.TileAngles D α β (Real.pi / 2)) :
    Erdos634.BeesonMap24c.Thm78Conc N ∨ ∃ a b : ℝ, Erdos634.Draft.LaczFormal.TileAngles D a b (Real.pi / 2) ∧
      Erdos634.Draft.TheoremPConditional.TgtAngles D b b (2 * a) ∧
      Erdos634.Draft.TheoremPConditional.IrrPi a ∧ Even N ∧ ¬ ∃ k : ℕ, N = 2 * k ^ 2 :=
  Erdos634.BeesonMap36.thm78_real D hiso hne ht

end Erdos634.Draft.BeesonT710

#print axioms Erdos634.Draft.BeesonT710.thm710_i
#print axioms Erdos634.Draft.BeesonT710.thm710_ii_if
#print axioms Erdos634.Draft.BeesonT710.thm710_iii
#print axioms Erdos634.Draft.BeesonT710.thm710_ii_only_if_fails_N50
#print axioms Erdos634.Draft.BeesonT710.thm710_N_necessary
