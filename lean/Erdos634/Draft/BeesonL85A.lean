import Erdos634.Draft.BeesonL84F
import Erdos634.Draft.BeesonL75A
import Erdos634.Draft.BeesonL74A

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP R4b+R4c: `NoRelation D` from the printed Lemma 7.4 / 7.5 arithmetic (assembly of corpus theorems)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemmas 7.4, 7.5 p. 14-16), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

FINDING: R4b (Lemma 7.4, both branches of the algebra) and R4c (sign claim `x, z > 0`, both printed cases) were ALREADY in the corpus (`BeesonFan3.l74_full`, `BeesonFan3.l75_case1_real`, `BeesonFan4.l75_case2_real`,
`BeesonL73.l74_xyzw`); the earlier notes (round 5) did not list them.  What was missing is their assembly into `NoRelation D`.

`noRelation_of_Qlam_form`: `a = x lam + y`, `b = z lam + w` (rational), the hypotheses of the printed Lemma 7.5 => `NoRelation D` (cases `xy != 0` by `l75_case1_real`, `xy = 0` by `l75_case2_real`).
`noRelation_of_inputs`: under the hypotheses of `Lemma75iInputs` (irrational `lam`, `2 lam^2 = N`, right tile `c = 1`, isosceles target with base angle the tile angle, `IrrPi` of the third angle),
`NoRelation D` holds, UNCONDITIONALLY: in the printed `D = 0` branch (`a = lam/p`), a relation `j = u a + v b` forces `v > 0` (else `lam` rational) and `b in Q(lam)`, so the first branch applies and refutes the relation.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.BeesonFan4 Erdos634.EdgeWordConversion Erdos634.Draft.BeesonL77 Erdos634.Draft.TheoremPConditional

namespace Erdos634.Draft.BeesonL85

variable {N : ℕ}

theorem noRelation_of_Qlam_form (D : CongruentDissection N) {lam : ℝ} (hirr : Irrational lam) (hl0 : 0 < lam)
    (hlam : 2 * lam ^ 2 = N) (hpy : sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2) (hc1 : sideLen D 2 = 1)
    (hiso : dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2))
    (hbase : EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) =
      EuclideanGeometry.angle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2))
    (hαβ : ¬ ∃ q : ℚ, mA D 2 = (q : ℝ) * mA D 0) (hγ : mA D 1 = mA D 0 + mA D 2)
    {x y z w : ℚ} (ha : sideLen D 0 = x * lam + y) (hb : sideLen D 1 = z * lam + w) : NoRelation D := by
  have ha0 : 0 < sideLen D 0 := Erdos634.Draft.BeesonL77.sideLen_pos D 0
  have hb0 : 0 < sideLen D 1 := Erdos634.Draft.BeesonL77.sideLen_pos D 1
  have fin : (0 : ℝ) < x → (0 : ℝ) < z → NoRelation D := fun hx hz =>
    Erdos634.Draft.BeesonL84.noRelation_of_Qlam D hirr ⟨x, rfl⟩ ⟨y, rfl⟩ ⟨z, rfl⟩ ⟨w, rfl⟩ hx hz
      (by rw [hc1, mul_one]; exact ha) (by rw [hc1, mul_one]; exact hb)
  by_cases hxy : x * y = 0
  · obtain ⟨hy, hw, -⟩ := l75_case2_real D hirr hl0 hlam hpy hc1 hiso hbase hαβ hγ ha hb hxy
    subst hy; subst hw
    have h1 : (0 : ℝ) < x * lam := by
      have := ha0; rw [ha] at this; simpa using this
    have h2 : (0 : ℝ) < z * lam := by
      have := hb0; rw [hb] at this; simpa using this
    exact fin (by by_contra h; push_neg at h; nlinarith) (by by_contra h; push_neg at h; nlinarith)
  · obtain ⟨hx, hz, -⟩ := Erdos634.BeesonFan3.l75_case1_real D hirr hl0 hlam hpy hc1 hiso hbase ha hb hxy
    exact fin (by exact_mod_cast hx) (by exact_mod_cast hz)


theorem noRelation_of_inputs (D : CongruentDissection N) {lam : ℝ} (hirr : Irrational lam) (hl0 : 0 < lam)
    (hlam : 2 * lam ^ 2 = N) (hpy : sideLen D 0 ^ 2 + sideLen D 1 ^ 2 = sideLen D 2 ^ 2) (hc1 : sideLen D 2 = 1)
    (hiso : dist (D.target.pts 0) (D.target.pts 1) = dist (D.target.pts 1) (D.target.pts 2))
    (hang : D.target.angleAt 0 = D.model.angleAt 0) (hright : D.model.angleAt 1 = Real.pi / 2)
    (hirr2 : IrrPi (D.model.angleAt 2)) : NoRelation D := by
  have hr : mA D 1 = Real.pi / 2 := hright
  have hs := mA_sum D
  have hγ : mA D 1 = mA D 0 + mA D 2 := by linarith
  have hαβ := Erdos634.Draft.BeesonL73.hirr_of_irrPi D hirr2 hγ hr
  have hbase : EuclideanGeometry.angle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) =
      EuclideanGeometry.angle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) := hang
  rcases Erdos634.Draft.BeesonL73.l74_xyzw D hirr hl0 hlam hpy hc1 hiso hang with ⟨x, y, z, w, ha, hb⟩ | ⟨p, hp, hap⟩
  · exact noRelation_of_Qlam_form D hirr hl0 hlam hpy hc1 hiso hbase hαβ hγ ha hb
  · intro hrel0
    obtain ⟨j, u, v, hj, hrel⟩ := hrel0
    rw [hc1] at hrel
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj
    by_cases hv : v = 0
    · subst hv
      have hu : u ≠ 0 := by
        rintro rfl
        simp at hrel; linarith
      have huR : (u : ℝ) ≠ 0 := by exact_mod_cast hu
      apply hirr
      refine ⟨(j * p / u : ℚ), ?_⟩
      rw [hap] at hrel
      push_cast
      field_simp
      field_simp at hrel
      simp only [Nat.cast_zero, mul_zero, add_zero] at hrel
      linarith
    · have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv
      have hb' : sideLen D 1 = ((-(u : ℚ) / (p * v) : ℚ) : ℝ) * lam + ((j / v : ℚ) : ℝ) := by
        rw [hap] at hrel
        push_cast
        field_simp
        field_simp at hrel
        linarith
      have ha' : sideLen D 0 = (((1 : ℚ) / p : ℚ) : ℝ) * lam + ((0 : ℚ) : ℝ) := by
        rw [hap]; push_cast; field_simp; ring
      exact noRelation_of_Qlam_form D hirr hl0 hlam hpy hc1 hiso hbase hαβ hγ ha' hb' ⟨j, u, v, hj, by rw [hc1]; linarith⟩

end Erdos634.Draft.BeesonL85

#print axioms Erdos634.Draft.BeesonL85.noRelation_of_Qlam_form
#print axioms Erdos634.Draft.BeesonL85.noRelation_of_inputs
