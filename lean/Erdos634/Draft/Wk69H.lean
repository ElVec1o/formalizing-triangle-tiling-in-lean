import Mathlib
import Erdos634.Draft.Wk69D
import Erdos634.Draft.Wk69F
import Erdos634.Draft.Wk69G
import Erdos634.Draft.Wk67D
import Erdos634.Draft.Wk68K3

/-!
# Wk69H: DCG 48 (2012), Theorem 3.1 (iii) "if", and the full Theorem 3.1 (item 15c, atoms R10.5, R9b closing)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 3.1 and its proof, p. 335-337; Discrete Math. 140 (1995) Lemmas 2.1, 2.2; Discrete Comput. Geom. 19 (1998) Lemma 8),
Beeson, Beeson-Zhang (framework `Thm21Def`, the repaired Theorem 2.1 used by the "only if" half).

PRINTED.  Theorem 3.1: for a convex `N`-gon `A`, `c(A) = infinity` iff `A` is (i) a regular triangle, (ii) a parallelogram, (iii) rational with `N - 2` angles `delta`, `cos delta` rational, and the other
two integer multiples of `pi - delta`.  "If" for (iii) (p. 335-337): `A` is a finite union of rational symmetric trapezoids (DCG 19 Lemma 8); for infinitely many triples
`(alpha, beta, delta)` with commensurable sines each trapezoid is dissected into triangles similar to the triangle (Lemma 2.2 (iii)), and Lemma 2.1 glues the dissections into one of congruent triangles.

LEAN.  `cond3_spec_infinite : Cond3 P -> (Spec P).Infinite` (all `M`, all `P : ConvPoly M`):
* `delta = pi/2`: `halfpi_spec_infinite` (Wk69G, the right-angled polygon is a rectangle, clause (ii));
* `delta != pi/2`: `Wk68.cond3_trapDecR` (rational trapezoid decomposition), the family of Wk69E/F (rational triangles with angle `delta` at vertex `1`, pairwise different shapes), and
  `trapDecR_spec_mem` (Wk69D: scaling, Lemma 2.2 (iii) on every trapezoid, union, Lemma 2.1, scaling back) put every shape of the family into `Spec P`.
* `thm31_printed : Thm31` (the printed `iff`) from `Wk67.thm31_iff_of_cond3_if`, whose open hypothesis is now `cond3_spec_infinite`.
Witness: the regular hexagon `Erdos634.Draft.Wk53.hexC` (`Wk68.Erdos634.Draft.Wk53.hexC`, `delta = 2 pi/3`, `m = n = 2`) satisfies `Cond3`, is neither a triangle nor a parallelogram, and has an infinite spectrum.
-/

namespace Erdos634.Draft.Wk69

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.Laczkovich9z6 Erdos634.Draft.Wk68 Erdos634.LaczL35

/-- **DCG 48 (2012), Theorem 3.1 (iii), "if".** -/
theorem cond3_spec_infinite {M : ℕ} [NeZero M] (P : ConvPoly M) (h : Cond3 P) : (Spec P).Infinite := by
  obtain ⟨hrat, δ, ⟨rc, hcos⟩, i, j, hij, hang, m, n, hi, hj⟩ := h
  by_cases hδ : δ = Real.pi / 2
  · subst hδ
    exact halfpi_spec_infinite P i j hij hang m n hi hj
  · obtain ⟨k0, hk0i, hk0j⟩ : ∃ k0 : Fin M, k0 ≠ i ∧ k0 ≠ j := by
      by_contra hcon
      push Not at hcon
      have hsub : (Finset.univ : Finset (Fin M)) ⊆ {i, j} := by
        intro k _
        by_cases hki : k = i
        · simp [hki]
        · simp [hcon k hki]
      have := Finset.card_le_card hsub
      have h2 : ({i, j} : Finset (Fin M)).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ, Fintype.card_fin] at this
      have := P.three_le
      omega
    have hb := polyAngle_bounds P k0
    rw [hang k0 hk0i hk0j] at hb
    obtain ⟨h0, h1⟩ := hb
    -- `rc` lies strictly between `-1` and `1`
    have hc1 : Real.cos δ < 1 := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) h1.le h0
      simpa using this
    have hc2 : -1 < Real.cos δ := by
      have := Real.cos_lt_cos_of_nonneg_of_le_pi h0.le (le_refl Real.pi) h1
      simpa using this
    rw [hcos] at hc1 hc2
    have r1 : -1 < rc := by exact_mod_cast hc2
    have r2 : rc < 1 := by exact_mod_cast hc1
    obtain ⟨u0, hu0, k, hdec⟩ := cond3_trapDecR P hrat hcos hδ i j hij hang m n hi hj
    obtain ⟨R, hRc, hRinj⟩ := exists_family r1 r2
    have hv : ∀ n, vang (R n).Δ 1 = δ := by
      intro n
      apply Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ ⟨h0.le, h1.le⟩
      exact (hRc n).trans hcos.symm
    exact Set.infinite_of_injective_forall_mem hRinj (fun n => trapDecR_spec_mem P (R n) (hv n) h0 h1 hu0 hdec)

/-- **DCG 48 (2012), Theorem 3.1** as printed: `c(A) = infinity` iff `A` is a regular triangle, a parallelogram, or satisfies (iii). -/
theorem thm31_printed : Thm31 :=
  Erdos634.Draft.Wk67.thm31_iff_of_cond3_if (fun _ _ P h => cond3_spec_infinite P h)

/-! ### witness and controls -/

theorem hexC_cond3 : Cond3 Erdos634.Draft.Wk53.hexC :=
  ⟨hexC_rational, 2 * Real.pi / 3, ⟨-1 / 2, by
    have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num⟩, 0, 1, by decide, fun k _ _ => hexC_angle k, 2, 2,
    by rw [hexC_angle]; push_cast; ring, by rw [hexC_angle]; push_cast; ring⟩

/-- witness: the regular hexagon is a genuine case of (iii) (not (i), not (ii)) and has an infinite spectrum -/
theorem hexC_spec_infinite : (Spec Erdos634.Draft.Wk53.hexC).Infinite := cond3_spec_infinite Erdos634.Draft.Wk53.hexC hexC_cond3

theorem hexC_not_regTri_not_para : ¬ RegTri Erdos634.Draft.Wk53.hexC ∧ ¬ IsPara Erdos634.Draft.Wk53.hexC := by
  constructor
  · rintro ⟨h, -⟩; exact absurd h (by decide)
  · rintro ⟨h, -⟩; exact absurd h (by decide)

/-- negative control: the regular octagon (`Cond3` fails: `3 pi/4` with `cos` irrational, the finiteness is `Wk67.oct_spec_finite`) is not in the class -/
theorem oct_not_cond3 : ¬ Cond3 Erdos634.Draft.LaczFormal.IsoWit.oct := fun h =>
  absurd (cond3_spec_infinite _ h) (by
    rw [Set.not_infinite]; exact Erdos634.Draft.Wk67.oct_spec_finite)

#print axioms Erdos634.Draft.Wk69.cond3_spec_infinite
#print axioms Erdos634.Draft.Wk69.thm31_printed
#print axioms Erdos634.Draft.Wk69.hexC_spec_infinite
#print axioms Erdos634.Draft.Wk69.hexC_not_regTri_not_para
#print axioms Erdos634.Draft.Wk69.oct_not_cond3

end Erdos634.Draft.Wk69
