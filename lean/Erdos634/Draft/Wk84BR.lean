import Mathlib
import Erdos634.Draft.BRPFC
import Erdos634.Draft.BRPFCWit
import Erdos634.Draft.BRPFDWit

/-!
# Wk84BR: Beeson-Rosu Lemma 35 in the printed four lines, and the "other trisector" clause of Lemma 40 (2026-11-28)

NOTE, UNAUDITED.  Formalization debt, not progress on the /goal outcomes.  Credit: Michael Beeson and G. Roșu (arXiv 2607.23453,
Lemmas 35 and 40).  The mathematical content is `BRPFC.lemma35_unc` and `BRPFD.lemma40` (2026-10-26); this file only adds the printed
clauses those two did not state literally: `X = j k c`, `Y = j m (b + 2c)`, `Y / X = a (b + 2c) / c^2`, `Y < 2X` (Lemma 35); the same
conclusions for the other trisector by exchanging `A` and `C` (Lemma 40, last sentence).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a EuclideanGeometry

namespace Erdos634.Draft.Wk84BR

/-- **Beeson-Rosu Lemma 35**, printed form, for a real `CongruentDissection` (tile `(a,b,c) = (km, k^2-m^2, k^2)` coprime parameters,
isosceles target with base angle `beta` at `pts 1`, apex `pts 2`; `X` the equal side, `Y` the base). -/
theorem r_l35 {N : ℕ} (hN : 0 < N) (D : CongruentDissection N) {k m : ℕ} (hm : 0 < m) (hmk : m < k)
    (hcop : Nat.Coprime m k) {a b c : ℝ} (ha : a = (k : ℝ) * m) (hb : b = (k : ℝ) ^ 2 - (m : ℝ) ^ 2) (hc : c = (k : ℝ) ^ 2)
    (hA : dist (D.model.pts 1) (D.model.pts 2) = a)
    (hB : dist (D.model.pts 0) (D.model.pts 2) = b)
    (hC : dist (D.model.pts 0) (D.model.pts 1) = c)
    (hiso : dist (D.target.pts 2) (D.target.pts 0) = dist (D.target.pts 1) (D.target.pts 2))
    (hbase : cornerAngle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) = mA D 1) :
    ∃ j : ℕ, 0 < j ∧
      dist (D.target.pts 1) (D.target.pts 2) = (j : ℝ) * k * c ∧
      dist (D.target.pts 0) (D.target.pts 1) = (j : ℝ) * m * (b + 2 * c) ∧
      dist (D.target.pts 0) (D.target.pts 1) / dist (D.target.pts 1) (D.target.pts 2) = a * (b + 2 * c) / c ^ 2 ∧
      dist (D.target.pts 0) (D.target.pts 1) < 2 * dist (D.target.pts 1) (D.target.pts 2) := by
  subst ha hb hc
  obtain ⟨j, hj, -, hX, hY, hlt⟩ := Erdos634.Draft.BRPFC.lemma35_unc hN D hm hmk hcop hA hB hC hiso hbase
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  refine ⟨j, hj, by rw [hX]; ring, by rw [hY]; ring, ?_, hlt⟩
  rw [hX, hY, div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- **Beeson-Rosu Lemma 40, last sentence** ("the same holds for the other trisector, by the reflection interchanging A and C"):
`BRPFD.lemma40` with `A` and `C` exchanged. -/
theorem r_l40_other {A B C E : Plane} {α β γ a b c j : ℝ} {k m : ℕ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hs : α + β + γ = Real.pi) (h3 : 3 * α + 2 * β = Real.pi)
    (hm : 0 < m) (hmk : m < k) (ha' : a = (k : ℝ) * m) (hb' : b = (k : ℝ) ^ 2 - (m : ℝ) ^ 2) (hc' : c = (k : ℝ) ^ 2)
    (la : a * Real.sin γ = c * Real.sin α) (lb : b * Real.sin γ = c * Real.sin β) (hj : 0 < j)
    (hAB : dist A B = j * k * c) (hCB : dist C B = j * k * c)
    (hC : ∠ A C B = β) (hE : Sbtw ℝ C E A) (hCBE : ∠ C B E = α) :
    dist C E = j * k * a ∧ dist B E = j * k * b ∧
    ∠ E B A = 2 * α ∧ ∠ E A B = β ∧ ∠ B E A = α + β ∧
    dist E A = j * m * (b + c) ∧ dist C E + dist E A = dist C A ∧ dist C A = j * m * (b + 2 * c) :=
  Erdos634.Draft.BRPFD.lemma40 hα hβ hγ hs h3 hm hmk ha' hb' hc' la lb hj hCB hAB hC hE hCBE

end Erdos634.Draft.Wk84BR

#print axioms Erdos634.Draft.Wk84BR.r_l35
#print axioms Erdos634.Draft.Wk84BR.r_l40_other
