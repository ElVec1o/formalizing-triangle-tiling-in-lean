import Mathlib
import Erdos634.Draft.BeesonMap36h
import Erdos634.Draft.BeesonFan4Corner

/-!
# Wk31: Beeson 1206.1974 v9, Lemma 7.4 as printed (row I-L7.4), the geometric half of the D = 0 case

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v9, Lemma 7.4 and its proof), Beeson-Rosu, Laczkovich, Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed Lemma 7.4: isosceles ABC with base angles beta at A, C, N-tiled by a tile (alpha, beta, pi/2) with sides (a, b, 1),
beta != pi/6, N/2 irrational (lambda = sqrt (N/2)).  Then a, b in Q(lambda).

Before this file (BeesonFan3.l74_full) the determinant dichotomy was proved, but the case D = 0 ("AB is made only of a edges")
was left to the rational-alpha hypothesis of `BeesonMap36.rat_branch_alpha`.  The printed proof does NOT assume alpha rational: it
derives `2 alpha = m beta` from the tiles at B.  Here that step is done for a real `CongruentDissection`:
* `BeesonFan4.side_corner` (corner tile at `B` on side `AB`, the corner edge is counted in the `(x,y,z)` edge word) with the
  word forced to be all `a` edges by `l74_core` (`y = z = 0`), so the corner tile has angle `beta` or `pi/2` at `B` (not `alpha`);
* `BeesonFan4.corner_decomp_with`: `2 alpha = (corner tile angle) + x' beta + y' pi/2 + z' alpha`; with `beta = pi/2 - alpha` this is
  `k alpha = n pi/2` with `n >= 1`, so `k != 0` and `alpha` is a rational multiple of pi;
* then `half_cases_angles` (`sin alpha = lambda/p`) gives `alpha = pi/4` (a = b) or `alpha = pi/3` (beta = pi/6, excluded).

Statement choice (recorded): the printed sides `(a, b, 1)` are `(sin alpha, cos alpha, 1)` for the hypotenuse-1 tile, so a, b are stated as
`Real.sin alpha`, `Real.cos alpha`; the scale is carried by `normal_form` (it makes the hypotenuse 1, which is what makes
`lambda = sqrt (N/2)` the side of the target).  Hypotheses are exactly the printed ones: `TileAngles`/`TgtAngles` (isometries, reflections,
any labelling), `beta != pi/6`, `lambda` irrational.  No hypothesis on edge words.
-/

open scoped Classical

namespace Erdos634.Wk31

open Erdos634.Geometry Erdos634.EdgeWordConversion Erdos634.Draft.LaczFormal Erdos634.Draft.TheoremPConditional
  Erdos634.BeesonMap36 Erdos634.BeesonFan3 Erdos634.BeesonFan4 Erdos634.BeesonMap24b Erdos634.BeesonMap22a IntermediateField

/-- the arithmetic of the corner equation: `2 alpha = theta + x' beta + y' pi/2 + z' alpha`, `theta in {beta, pi/2}`,
`beta = pi/2 - alpha` forces `alpha` to be a rational multiple of pi. -/
theorem alpha_rat_of_corner {α β θ : ℝ} {x y z : ℕ} (hβ : β = Real.pi / 2 - α)
    (hθ : θ = β ∨ θ = Real.pi / 2)
    (h : 2 * α = θ + (x * β + y * (Real.pi / 2) + z * α)) : ∃ q : ℚ, α = q * Real.pi := by
  have hpi := Real.pi_pos
  rcases hθ with rfl | rfl
  · -- (3 + x - z) alpha = (1 + x + y) pi / 2
    rw [hβ] at h
    have hk : ((3 : ℝ) + x - z) * α = ((1 : ℝ) + x + y) * (Real.pi / 2) := by linarith
    have hn : (0 : ℝ) < (1 : ℝ) + x + y := by positivity
    have hk0 : ((3 : ℝ) + x - z) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hk; nlinarith
    refine ⟨((1 : ℚ) + x + y) / (2 * ((3 : ℚ) + x - z)), ?_⟩
    have hk0' : (2 * ((3 : ℝ) + x - z)) ≠ 0 := mul_ne_zero two_ne_zero hk0
    push_cast
    field_simp
    linarith
  · rw [hβ] at h
    have hk : ((2 : ℝ) + x - z) * α = ((1 : ℝ) + x + y) * (Real.pi / 2) := by linarith
    have hn : (0 : ℝ) < (1 : ℝ) + x + y := by positivity
    have hk0 : ((2 : ℝ) + x - z) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hk; nlinarith
    refine ⟨((1 : ℚ) + x + y) / (2 * ((2 : ℚ) + x - z)), ?_⟩
    have hk0' : (2 * ((2 : ℝ) + x - z)) ≠ 0 := mul_ne_zero two_ne_zero hk0
    push_cast
    field_simp
    linarith

variable {N : ℕ}

/-- **Lemma 7.4, normalized position.**  The hypotheses are those of `BeesonFan3.l74_full` (hypotenuse 1, right angle at model
vertex 1, `beta` at 0, `alpha` at 2, target apex `B = pts 1` of angle `2 alpha`, isosceles with base angle `beta` at `A = pts 0`)
plus the printed `beta != pi/6`.  Conclusion: `a = sin alpha` and `b = cos alpha` lie in `Q(lambda)`. -/
theorem l74_print_norm (D : CongruentDissection N) {lam α β : ℝ} (hirr : Irrational lam) (hlam0 : 0 < lam)
    (hlam : 2 * lam ^ 2 = N)
    (hright : sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2) (hc : sideLen D 2 = 1)
    (hiso : dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2))
    (hbase : EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) =
      EuclideanGeometry.angle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2))
    (m0 : D.model.angleAt 0 = β) (m1 : D.model.angleAt 1 = Real.pi / 2) (m2 : D.model.angleAt 2 = α)
    (t1 : D.target.angleAt 1 = 2 * α) (hβ6 : β ≠ Real.pi / 6)
    (ha : sideLen D 0 = Real.sin α) (hb : sideLen D 1 = Real.cos α)
    (hα0 : 0 < α) (hα2 : α < Real.pi / 2) (hβα : β = Real.pi / 2 - α) :
    Real.sin α ∈ adjoin ℚ {lam} ∧ Real.cos α ∈ adjoin ℚ {lam} := by
  obtain ⟨hAB, hAC⟩ := l74_shape D hlam0 hlam hright hc hiso hbase
  -- the corner tile at B on the side AB
  obtain ⟨i, v, j, x, y, z, hv, hang, hsum, m, hm, hmx⟩ := side_corner D 0 (V := D.target.pts 1) (Or.inr rfl)
  obtain ⟨P, Q, R, h2', -⟩ := side_walk_congruent D 2
  have e21 : ((2 : Fin 3) + 1) = 0 := by decide
  have e01 : ((0 : Fin 3) + 1) = 1 := by decide
  rw [e01] at hsum
  rw [e21, hc] at h2'
  rw [hc] at hsum
  have h1' : lam = (x : ℝ) * sideLen D 0 + y * sideLen D 1 + z := by
    rw [← hAB]; linarith
  have h2'' : 2 * sideLen D 0 * lam = (P : ℝ) * sideLen D 0 + Q * sideLen D 1 + R := by
    rw [← hAC]; linarith
  rcases l74_core hirr hlam h1' h2'' with h | ⟨hy, -, -, hz, hp, hap, hmem⟩
  · rw [← ha, ← hb]; exact h
  · -- D = 0: all edges of AB are `a` edges; the corner tile has angle beta or pi/2 at B
    have hm0 : m = 0 := by
      subst hy; subst hz
      fin_cases m <;> simp at hmx ⊢
    have hj : j ≠ 2 := by
      intro h2; apply hm; rw [h2, hm0]; decide
    have hθ : (D.tile i).angleAt v = β ∨ (D.tile i).angleAt v = Real.pi / 2 := by
      rw [hang]
      have : j = 0 ∨ j = 1 := by
        fin_cases j
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd rfl hj
      rcases this with rfl | rfl
      · left; exact m0
      · right; exact m1
    obtain ⟨x', y', z', hdec⟩ := corner_decomp_with D 1 i
    have e1 : D.target.pts 1 = (D.tile i).pts v := hv.symm
    have hloc : (D.tile i).localAngle (D.target.pts 1) = (D.tile i).angleAt v := by
      rw [e1, Erdos634.Geometry.Tri.localAngle_vertex]; rfl
    have htA : tA D 1 = 2 * α := t1
    have hmA0 : mA D 0 = β := m0
    have hmA1 : mA D 1 = Real.pi / 2 := m1
    have hmA2 : mA D 2 = α := m2
    rw [htA, hloc, hmA0, hmA1, hmA2] at hdec
    have hq := alpha_rat_of_corner (x := x') (y := y') (z := z') hβα hθ hdec
    obtain ⟨q, hqα⟩ := hq
    rw [ha] at hap
    rcases half_cases_angles hirr hlam0 hlam q hqα hα0 hα2 hp hap with ⟨-, h4⟩ | ⟨k, -, h3⟩
    · -- alpha = pi/4: a = b
      have hab : sideLen D 1 = sideLen D 0 := by
        rw [ha, hb, h4, Real.sin_pi_div_four, Real.cos_pi_div_four]
      refine ⟨?_, ?_⟩
      · rw [← ha]; exact hmem
      · rw [← hb, hab]; exact hmem
    · exfalso
      apply hβ6
      rw [hβα, h3]; ring

/-- **Beeson 1206.1974 v9, Lemma 7.4, as printed** (row I-L7.4): a real `CongruentDissection` (any `N`, reflections allowed) with tile
angles `(alpha, beta, pi/2)`, isosceles target with base angles `beta` (apex `2 alpha`), `beta != pi/6`, `lambda = sqrt (N/2)` irrational:
`a = sin alpha` and `b = cos alpha` (the legs of the hypotenuse-1 tile) lie in `Q(lambda)`.  No hypothesis on edge words, no rationality
of `alpha`. -/
theorem l74_printed (D : CongruentDissection N) {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2))
    (hg : TgtAngles D β β (2 * α)) (hβ6 : β ≠ Real.pi / 6) (hirr : Irrational (Real.sqrt ((N : ℝ) / 2))) :
    Real.sin α ∈ adjoin ℚ {Real.sqrt ((N : ℝ) / 2)} ∧ Real.cos α ∈ adjoin ℚ {Real.sqrt ((N : ℝ) / 2)} := by
  obtain ⟨D', hright, hc, hiso, hbase, m0, m1, m2, t0, t2, t1⟩ := normal_form D ht hg
  have hN0 : 0 < N := N_pos D
  have hα0 : 0 < α := by
    rw [← m2]; exact Erdos634.MarchFlank.cornerAngle_pos D'.model 2
  have hβ0 : 0 < β := by
    rw [← m0]; exact Erdos634.MarchFlank.cornerAngle_pos D'.model 0
  have hsum := D'.model.angleAt_sum
  rw [m0, m1, m2] at hsum
  have hpi := Real.pi_pos
  have hα2 : α < Real.pi / 2 := by linarith
  have hβα : β = Real.pi / 2 - α := by linarith
  have hcirc : Erdos634.Geometry.A1Field.circD D'.model = 1 := by
    have h1 := Erdos634.Geometry.A1Field.oppLen_eq D'.model 1
    have e2 : sideLen D' 2 = D'.model.oppLen 1 := rfl
    rw [← e2, hc, m1, Real.sin_pi_div_two] at h1
    linarith
  have ha : sideLen D' 0 = Real.sin α := by
    have h1 := Erdos634.Geometry.A1Field.oppLen_eq D'.model 2
    have e0 : sideLen D' 0 = D'.model.oppLen 2 := rfl
    rw [← e0, hcirc, m2] at h1
    linarith
  have hb : sideLen D' 1 = Real.cos α := by
    have h1 := Erdos634.Geometry.A1Field.oppLen_eq D'.model 0
    have e1 : sideLen D' 1 = D'.model.oppLen 0 := rfl
    rw [← e1, hcirc, m0, hβα, Real.sin_pi_div_two_sub] at h1
    linarith
  have hlam0 : 0 < Real.sqrt ((N : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  have hlam : 2 * Real.sqrt ((N : ℝ) / 2) ^ 2 = N := by
    rw [Real.sq_sqrt (by positivity)]; ring
  exact l74_print_norm D' hirr hlam0 hlam hright hc hiso hbase m0 m1 m2 t1 hβ6 ha hb hα0 hα2 hβα

end Erdos634.Wk31

#print axioms Erdos634.Wk31.alpha_rat_of_corner
#print axioms Erdos634.Wk31.l74_print_norm
#print axioms Erdos634.Wk31.l74_printed
