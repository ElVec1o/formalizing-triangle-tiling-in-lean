import Erdos634.Draft.BeesonFan3L74

/-!
# VertexFan 3, part 5: Beeson Lemma 7.5, Case 1 without the corner-tile hypothesis, on a real dissection

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemma 7.5), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed Lemma 7.5, Case 1 (`x y != 0`) uses "the tile at `B` has either its `b` or `c` edge on `AB`, so not both `q` and `r` are zero".
That is not needed: if `q = r = 0` then `lambda = p a` and `py = 0` (equation (1)), so `y = 0`, contradicting `x y != 0`.  So
`BeesonMap24b.l75_signs` loses its hypothesis `hqr` (`l75_case1_free`), and with `l74_shape` (`|AB| = lambda`) and
`side_walk_congruent` (the counts `p, q, r`) the Case 1 conclusion (`x > 0`, `z > 0`, and no relation `j = u a + v b`) holds for a real
`CongruentDissection` (`l75_case1_real`), given `a = x lambda + y`, `b = z lambda + w` (`mem_adjoin_quad` turns the `Q(lambda)`
membership of `l74_full` into this form).  Case 2 (`x y = 0`) is NOT here: its printed argument does use that `AB` is not made only of `a`
edges (the tile at `B`), which needs the corner-tile edge type; see PROGRESS_FAN.md.
PRINTED GAP: the expansion of `a^2 + b^2` is printed as `(x lambda + z)^2 + (y lambda + w)^2 = (x^2 + z^2) N/2 + 2(xy + zw) lambda`, which has
the wrong pairing of `x,y,z,w` and drops the rational constant `y^2 + w^2`; the conclusion `xy + zw = 0` is still right (done here
correctly).
-/

open IntermediateField Erdos634.Geometry Erdos634.EdgeWordConversion Erdos634.BeesonMap24b

namespace Erdos634.BeesonFan3

theorem mem_adjoin_quad {lam : ℝ} {N : ℕ} (hlam : 2 * lam ^ 2 = N) {a : ℝ} (ha : a ∈ adjoin ℚ {lam}) :
    ∃ x y : ℚ, a = x * lam + y := by
  have hint : IsIntegral ℚ lam := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ((N : ℚ) / 2), Polynomial.monic_X_pow_sub_C _ (by norm_num), ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
    simp only [eq_ratCast]
    push_cast
    linarith
  have ha' : a ∈ Algebra.adjoin ℚ {lam} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]; exact ha
  clear ha
  induction ha' using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff] at hx; exact ⟨1, 0, by simp [hx]⟩
  | algebraMap r => exact ⟨0, r, by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨x1, y1, rfl⟩ := hu
    obtain ⟨x2, y2, rfl⟩ := hv
    exact ⟨x1 + x2, y1 + y2, by push_cast; ring⟩
  | mul u v _ _ hu hv =>
    obtain ⟨x1, y1, rfl⟩ := hu
    obtain ⟨x2, y2, rfl⟩ := hv
    refine ⟨x1 * y2 + x2 * y1, x1 * x2 * ((N : ℚ) / 2) + y1 * y2, ?_⟩
    push_cast
    have : lam ^ 2 = (N : ℝ) / 2 := by linarith
    linear_combination (x1 * x2 : ℝ) * this

theorem l75_case1_free {lam a b : ℝ} {N : ℕ} (hirr : Irrational lam) (hlam0 : 0 < lam) (hlam : 2 * lam ^ 2 = N)
    {x y z w : ℚ} (ha : a = x * lam + y) (hb : b = z * lam + w) (ha0 : 0 < a) (hb0 : 0 < b) (hab : a ^ 2 + b ^ 2 = 1)
    {p q r : ℕ} (hwalk : lam = p * a + q * b + r) (hxy0 : x * y ≠ 0) :
    0 < x ∧ 0 < z ∧ ∀ j u v : ℕ, 0 < j → (j : ℝ) = u * a + v * b → False := by
  have e1 : ((p * y + q * w + r : ℚ) : ℝ) + ((p * x + q * z - 1 : ℚ) : ℝ) * lam = 0 := by
    push_cast
    rw [ha, hb] at hwalk
    linarith
  obtain ⟨h1, h1'⟩ := irr_lin hirr _ _ e1
  have e2 : (((x ^ 2 + z ^ 2) * ((N : ℚ) / 2) + y ^ 2 + w ^ 2 - 1 : ℚ) : ℝ) + ((2 * (x * y + z * w) : ℚ) : ℝ) * lam = 0 := by
    push_cast
    rw [ha, hb] at hab
    linear_combination hab + (-((x : ℝ) ^ 2 + (z : ℝ) ^ 2) / 2) * hlam
  obtain ⟨-, h2⟩ := irr_lin hirr _ _ e2
  have hxy : (x : ℝ) * y + z * w = 0 := by
    have : x * y + z * w = 0 := by linarith
    exact_mod_cast this
  have hy1 : (p : ℝ) * y + q * w + r = 0 := by exact_mod_cast h1
  have hqr : q ≠ 0 ∨ r ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hq, hr⟩ := hcon
    subst hq; subst hr
    have hp : p ≠ 0 := by
      rintro rfl
      simp at hwalk
      linarith
    have hyz : (y : ℝ) = 0 := by
      have : (p : ℝ) * y = 0 := by simpa using hy1
      rcases mul_eq_zero.mp this with h | h
      · exact absurd (by exact_mod_cast h) hp
      · exact h
    apply hxy0
    have : y = 0 := by exact_mod_cast hyz
    simp [this]
  have hxy0R : (x : ℝ) * y ≠ 0 := by exact_mod_cast hxy0
  have hs := l75_signs hlam0 (by rw [ha]) (by rw [hb]) ha0 hb0 hxy hxy0R hy1 hqr
  have hx : 0 < x := by exact_mod_cast hs.1
  have hz : 0 < z := by exact_mod_cast hs.2
  exact ⟨hx, hz, fun j u v hj h => l75_norel hirr hx hz ha hb hj h⟩

/-- Case 1 of Beeson Lemma 7.5 on a real `CongruentDissection`. -/
theorem l75_case1_real {N : ℕ} (D : CongruentDissection N) {lam : ℝ} (hirr : Irrational lam) (hlam0 : 0 < lam)
    (hlam : 2 * lam ^ 2 = N)
    (hright : sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2) (hc : sideLen D 2 = 1)
    (hiso : dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2))
    (hbase : EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) =
      EuclideanGeometry.angle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2))
    {x y z w : ℚ} (ha : sideLen D 0 = x * lam + y) (hb : sideLen D 1 = z * lam + w) (hxy0 : x * y ≠ 0) :
    0 < x ∧ 0 < z ∧ ∀ j u v : ℕ, 0 < j → (j : ℝ) = u * sideLen D 0 + v * sideLen D 1 → False := by
  obtain ⟨hAB, -⟩ := l74_shape D hlam0 hlam hright hc hiso hbase
  obtain ⟨P, Q, R, hPQR, -⟩ := side_walk_congruent D 0
  have hm01 : D.model.pts 0 ≠ D.model.pts 1 := fun h => by
    have := D.model.indep.injective h; exact absurd this (by decide)
  have hm12 : D.model.pts 1 ≠ D.model.pts 2 := fun h => by
    have := D.model.indep.injective h; exact absurd this (by decide)
  have ha0 : 0 < sideLen D 0 := dist_pos.mpr hm01
  have hb0 : 0 < sideLen D 1 := dist_pos.mpr hm12
  have hAB' : dist (D.target.pts 0) (D.target.pts (0 + 1)) = lam := hAB
  rw [hAB', hc] at hPQR
  exact l75_case1_free hirr hlam0 hlam ha hb ha0 hb0 (by rw [hc] at hright; linarith) (p := P) (q := Q) (r := R)
    (by linarith) hxy0

theorem l75_case1_witness :
    ∃ (lam a b : ℝ) (N : ℕ) (x y z w : ℚ) (p q r : ℕ), Irrational lam ∧ 0 < lam ∧ 2 * lam ^ 2 = N ∧
      a = x * lam + y ∧ b = z * lam + w ∧ 0 < a ∧ 0 < b ∧ a ^ 2 + b ^ 2 = 1 ∧ lam = p * a + q * b + r ∧ x * y ≠ 0 := by
  have s14 := Real.sq_sqrt (show (0 : ℝ) ≤ 14 by norm_num)
  have hirr : Irrational (Real.sqrt 14 / 2) := by
    have : Irrational (Real.sqrt 14) := irrational_sqrt_natCast_iff.mpr (by
      rintro ⟨r, hr⟩
      have : r ≤ 4 := by nlinarith
      interval_cases r <;> norm_num at hr)
    simpa using this.div_natCast (m := 2) (by norm_num)
  have hs : 3 < Real.sqrt 14 := by nlinarith [Real.sqrt_nonneg 14]
  refine ⟨Real.sqrt 14 / 2, Real.sqrt 14 / 6 + 1 / 3, Real.sqrt 14 / 6 - 1 / 3, 7, 1 / 3, 1 / 3, 1 / 3, -1 / 3, 0, 3, 1,
    hirr, by linarith, by push_cast; nlinarith, by push_cast; ring, by push_cast; ring, by linarith, by linarith,
    by nlinarith, by push_cast; ring, by norm_num⟩

end Erdos634.BeesonFan3

#print axioms Erdos634.BeesonFan3.mem_adjoin_quad
#print axioms Erdos634.BeesonFan3.l75_case1_free
#print axioms Erdos634.BeesonFan3.l75_case1_real
#print axioms Erdos634.BeesonFan3.l75_case1_witness
