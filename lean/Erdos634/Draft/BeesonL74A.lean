import Erdos634.Draft.BeesonL73E
import Erdos634.Draft.BeesonL73F
import Erdos634.Draft.BeesonFan3L74

/-!
# Beeson 1206.1974 v7, Lemma 7.4 / Lemma 7.5 (i): what is pure algebra, the rewiring of `Lemma75iInputs`, and the case `q = 0`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemmas 7.4, 7.5, Cor. 7.3), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

1. Printed Lemma 7.4 (tile `(a, b, 1)` right-angled, isosceles target `|AB| = |BC|`, base angle `alpha`, `2 lam^2 = N`, `lam` irrational): `a, b` lie in `Q(lam)`, or `AB` consists of `a` edges only.
   The pure-algebra part is ALREADY in the corpus: `BeesonFan3.l74_full` (disjunction as printed, D != 0 / D = 0 branches), `BeesonFan3.mem_adjoin_quad` (`a = x lam + y`),
   `BeesonFan3.l75_case1_real` (sign analysis).  What is new here: `l74_inputs_shape` shows that the two conjuncts `|AB| = lam`, `|CA| = 2 a lam` of `Lemma75iInputs`
   are THEOREMS (from `l74_shape`, with `angleAt` = `EuclideanGeometry.angle` by `rfl`), so `Lemma75iInputs'` has only `BoundaryAnalogue`, `CornerStep` at `A`, `C`, and `hb`.
2. The case `q = 0` (`AB` all `a` edges, base all `c` edges): the numerical data are CONSISTENT (`q0_arith_witness`, `N = 20`, `lam = sqrt 10`, `a = lam/5`,
   `b = sqrt(3/5)`, `2 a lam = 4 = u`), and there `b` is not a rational multiple of `lam`.  So the conclusion of `Lemma75iStmt` cannot follow arithmetically from the q = 0 data;
   `hb` (`q >= 1`) is a genuine extra hypothesis, to be discharged only by the angle layer.  NOT a counterexample to a tiling: there is no tiling here.
-/

open Erdos634.Geometry Erdos634.Draft.BeesonFan9 Erdos634.EdgeWordConversion Erdos634.Draft.TheoremPConditional
  Erdos634.BeesonMap36 Erdos634.Draft.LaczFormal Erdos634.BeesonMap24c

namespace Erdos634.Draft.BeesonL73

variable {N : ℕ}

/-- The two shape conjuncts of `Lemma75iInputs` hold for every dissection satisfying its hypotheses (via `BeesonFan3.l74_shape`). -/
theorem l74_inputs_shape (D : CongruentDissection N) {lam : ℝ} (hl0 : 0 < lam) (hlam : 2 * lam ^ 2 = N)
    (hpy : sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2) (hc1 : sideLen D 2 = 1)
    (hiso : dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2))
    (hang : D.target.angleAt 0 = D.model.angleAt 0) :
    dist (D.target.pts 0) (D.target.pts 1) = lam ∧ dist (D.target.pts 2) (D.target.pts 0) = 2 * sideLen D 0 * lam :=
  Erdos634.BeesonFan3.l74_shape D hl0 hlam hpy hc1 hiso hang

/-- The smaller open package: no area / base-length conjuncts. -/
def Lemma75iInputs' : Prop :=
  ∀ {N : ℕ} (D : CongruentDissection N) {lam : ℝ}, Irrational lam → 0 < lam → 2 * lam ^ 2 = N →
    sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2 → sideLen D 2 = 1 →
    dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2) →
    D.target.angleAt 0 = D.model.angleAt 0 → D.model.angleAt 1 = Real.pi / 2 →
    IrrPi (D.model.angleAt 2) →
    BoundaryAnalogue D (sideLen D 2) ∧ CornerStep D (sideLen D 2) 0 ∧ CornerStep D (sideLen D 2) 2 ∧
      ∃ e, OnSide D 0 e ∧ elen D e ≠ sideLen D 0

theorem inputs_of_inputs' (h : Lemma75iInputs') : Lemma75iInputs := by
  intro N D lam hirr hl0 hlam hpy hc1 hiso hang hright hirr2
  obtain ⟨hB, hA, hC, hb⟩ := h D hirr hl0 hlam hpy hc1 hiso hang hright hirr2
  obtain ⟨hX, hBase⟩ := l74_inputs_shape D hl0 hlam hpy hc1 hiso hang
  exact ⟨hB, hA, hC, hX, hBase, hb⟩

theorem lemma75iStmt_of_inputs' (h : Lemma75iInputs') : Lemma75iStmt :=
  lemma75iStmt_of_inputs (inputs_of_inputs' h)

theorem thm78_cond' (h : Lemma75iInputs') {N : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) (hne : ¬ Equilateral D)
    {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2)) : Thm78Conc N :=
  thm78_cond (inputs_of_inputs' h) D hiso hne ht

/-- Lemma 7.4 in the `x,y,z,w` form used by the sign analysis (first branch), or `AB` all `a` edges with `a = lam/p` (D = 0 branch). -/
theorem l74_xyzw (D : CongruentDissection N) {lam : ℝ} (hirr : Irrational lam) (hlam0 : 0 < lam) (hlam : 2 * lam ^ 2 = N)
    (hright : sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2) (hc : sideLen D 2 = 1)
    (hiso : dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2))
    (hang : D.target.angleAt 0 = D.model.angleAt 0) :
    (∃ x y z w : ℚ, sideLen D 0 = x * lam + y ∧ sideLen D 1 = z * lam + w) ∨
      (∃ p : ℕ, 0 < p ∧ sideLen D 0 = lam / p) := by
  rcases Erdos634.BeesonFan3.l74_full D hirr hlam0 hlam hright hc hiso hang with ⟨h1, h2⟩ | ⟨p, -, -, -, -, -, -, -, -, -, hp, hap, -⟩
  · obtain ⟨x, y, hxy⟩ := Erdos634.BeesonFan3.mem_adjoin_quad hlam h1
    obtain ⟨z, w, hzw⟩ := Erdos634.BeesonFan3.mem_adjoin_quad hlam h2
    exact Or.inl ⟨x, y, z, w, hxy, hzw⟩
  · exact Or.inr ⟨p, hp, hap⟩

/-- Case `q = 0` arithmetic: with `lam = p a`, `a^2 + b^2 = 1`, `2 lam^2 = N`: `2 a lam = N / p` and `b^2 = 1 - N/(2 p^2)` is rational. -/
theorem q0_arith {lam a b : ℝ} {N p : ℕ} (hp : 0 < p) (hlam : 2 * lam ^ 2 = N) (hside : lam = p * a) (hab : a ^ 2 + b ^ 2 = 1) :
    2 * a * lam = (N : ℝ) / p ∧ b ^ 2 = 1 - (N : ℝ) / (2 * p ^ 2) := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  constructor
  · field_simp; rw [hside] at hlam ⊢; nlinarith [hlam]
  · have : lam ^ 2 = (p : ℝ) ^ 2 * a ^ 2 := by rw [hside]; ring
    field_simp
    nlinarith [hlam, this, hab]

/-- WITNESS that the `q = 0` data are numerically consistent and falsify the conclusion of `Lemma75iStmt`: `N = 20`, `p = 5`, `lam = sqrt 10`, `a = lam/5`,
`b = sqrt(3/5)`, `u = 2 a lam = 4`; `lam` irrational; `b` is not a rational multiple of `lam`. -/
theorem q0_arith_witness :
    ∃ (lam a b : ℝ), Irrational lam ∧ 0 < lam ∧ 2 * lam ^ 2 = ((20 : ℕ) : ℝ) ∧ lam = ((5 : ℕ) : ℝ) * a ∧ 0 < a ∧ 0 < b ∧
      a ^ 2 + b ^ 2 = 1 ∧ 2 * a * lam = ((4 : ℕ) : ℝ) ∧ ¬ ∃ z : ℚ, b = z * lam := by
  have h10 := Real.sq_sqrt (show (0 : ℝ) ≤ 10 by norm_num)
  have h35 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 / 5 by norm_num)
  have hs0 : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hb0 : 0 < Real.sqrt (3 / 5) := Real.sqrt_pos.mpr (by norm_num)
  have hirr : Irrational (Real.sqrt 10) := by
    exact irrational_sqrt_natCast_iff.mpr (by
      rintro ⟨r, hr⟩
      have : r ≤ 4 := by nlinarith
      interval_cases r <;> norm_num at hr)
  refine ⟨Real.sqrt 10, Real.sqrt 10 / 5, Real.sqrt (3 / 5), hirr, hs0, by push_cast; nlinarith, by push_cast; ring,
    by positivity, hb0, by nlinarith, by push_cast; nlinarith, ?_⟩
  rintro ⟨z, hz⟩
  -- b^2 = 3/5 = z^2 * 10, so z^2 = 3/50: not a rational square
  have hz2 : (z : ℝ) ^ 2 * 10 = 3 / 5 := by
    have : Real.sqrt (3 / 5) ^ 2 = ((z : ℝ) * Real.sqrt 10) ^ 2 := by rw [hz]
    nlinarith [this, h10, h35]
  have hq : z ^ 2 * 10 = 3 / 5 := by
    have h : (((z ^ 2 * 10 : ℚ)) : ℝ) = ((3 / 5 : ℚ) : ℝ) := by push_cast; exact hz2
    exact_mod_cast h
  have hz50 : z ^ 2 = 3 / 50 := by linarith
  have h3 : ((z : ℝ) * 50) ^ 2 = 150 := by nlinarith
  have hirr150 : Irrational (Real.sqrt 150) :=
    irrational_sqrt_natCast_iff.mpr (by
      rintro ⟨r, hr⟩
      have : r ≤ 13 := by nlinarith
      interval_cases r <;> norm_num at hr)
  have hsq : Real.sqrt 150 = |(z : ℝ) * 50| := by
    rw [← h3]; exact Real.sqrt_sq_eq_abs _
  apply hirr150
  refine ⟨|z * 50|, ?_⟩
  rw [hsq]; push_cast; rfl

end Erdos634.Draft.BeesonL73

#print axioms Erdos634.Draft.BeesonL73.l74_inputs_shape
#print axioms Erdos634.Draft.BeesonL73.thm78_cond'
#print axioms Erdos634.Draft.BeesonL73.l74_xyzw
#print axioms Erdos634.Draft.BeesonL73.q0_arith
