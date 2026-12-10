import Mathlib
import Erdos634.Draft.Wk22EquiInf
import Erdos634.Draft.LaczFormal9z6
import Erdos634.Draft.LaczFormalBZ5
import Erdos634.Draft.LaczFormalThm21Loc
import Erdos634.Draft.LaczFormalDM140Thm42D1

/-!
# Wk28Thm31If: DCG 48 (2012), Theorem 3.1, the "if" half for (i) regular triangle and (ii) parallelogram, in the printed spectrum form (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Laczkovich (Discrete Comput. Geom. 48 (2012), Thm 3.1; Discrete Math. 140 (1995), Thm 3.1, Lemma 3.2), Beeson, Beeson-Zhang.

Printed Thm 3.1 ("if" half): a convex N-gon `A` satisfying (i) regular triangle, (ii) parallelogram, or (iii) rational with `N-2` angles `delta` (`cos delta` rational) and the other
two integer multiples of `pi - delta`, has `c(A) = infinity`, where `c(A)` is the cardinality of the spectrum (set of triangle shapes tiling `A` by congruent copies).

Existing Lean (`LaczFormal9z6`): `Spec`, `RegTri`, `IsPara`, `Cond3`, `Thm31`, `thm31_para_if` (the parallelogram "if" for `ConvPoly 4`), `thm21_exist_i`.  New here:
* `thm31_regTri_if` : for every `P : ConvPoly M` with `RegTri P` (a convex 3-gon with all sides equal), `(Spec P).Infinite`.  Bridge: `P` is the triangle `triOf (v 0) (v 1) (v 2)`, all angles `pi/3`
  (`equilateral_angle`), so `Wk22EquiInf.equilateral_c_infinite` gives infinitely many classes of congruent dissections of that triangle, each a `PolyTiling N 3` of `P`.
* `thm31_if_i_ii` : `RegTri P \/ IsPara P` gives `(Spec P).Infinite`, for every `M`: the print's "if" half for cases (i), (ii) as ONE statement.
* Witnesses: `regTri_witness` (an equilateral `ConvPoly 3`), `para_witness` (the unit square, `IsPara`) and the two instances of the conclusion.
* `Thm31If` (the full "if" half as a `Prop`) and `thm31_if_of_cond3`: the full "if" half FOLLOWS from the (iii) clause (taken as a hypothesis, which is the named blocker below).
NAMED BLOCKER (not proved): the (iii) "if" clause `Cond3 P -> (Spec P).Infinite`.  The print's proof builds, for infinitely many triples (alpha, beta, gamma) with pairwise commensurable sines
(the rational-ellipse-point construction), a tiling of the rational polygon `A` by Theorem 2.1 (iii) existence, whose own proof is the decomposition into rational symmetric trapezoids
(DCG 19, Lemma 8) -- not in the corpus (READ_LACZ_A-Thm2.1-existence_2026-11-21: missing piece "DCG19 Lemma 8 (finite symmetric-trapezoid decomposition), effort L").
The "only if" half (DCG 19 Theorem 4 plus Theorem 2.1) is `Thm31OnlyIf` of `LaczFormal9z6`, not proved.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.Laczkovich9z6 Erdos634.CertCoord

namespace Erdos634.Draft.Wk28Thm31If

variable {N : ℕ}

theorem shape_eq (D : Erdos634.Geometry.CongruentDissection N) :
    Erdos634.Laczkovich9z6.shape D.toRegion = Erdos634.Laczkovich9.shape D.model := by
  have := Erdos634.Draft.LaczFormal.T42A.ms_c (D.model.angleAt 0) (D.model.angleAt 1) (D.model.angleAt 2)
  unfold Erdos634.Laczkovich9z6.shape Erdos634.Laczkovich9.shape
  simp only [Multiset.insert_eq_cons] at this ⊢
  exact this.symm

/-- a regular triangle (a `ConvPoly 3` with equal sides) is the carrier of an equilateral `Tri`. -/
theorem regTri_tri (P : ConvPoly 3) (hs : ∀ i, P.side i = P.side 0) :
    ∃ T : Tri, T.carrier = P.carrier ∧ ∀ k, Erdos634.LaczL35.vang T k = Real.pi / 3 := by
  have h : 0 < cross2 (P.v 1 - P.v 0) (P.v 2 - P.v 0) := by
    have := P.left 0 2 (by decide) (by decide)
    simpa using this
  refine ⟨triOf (P.v 0) (P.v 1) (P.v 2) h, ?_, ?_⟩
  · ext y
    rw [triOf_carrier]
    unfold ConvPoly.carrier
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2, h3⟩ i
      fin_cases i
      · simpa using h1
      · simpa using h2
      · simpa using h3
    · intro hh
      exact ⟨by simpa using hh 0, by simpa using hh 1, by simpa using hh 2⟩
  · intro k
    have hP := Erdos634.Laczkovich9z4.equilateral_angle P hs k
    rw [← hP]
    unfold Erdos634.LaczL35.vang ConvPoly.angle cornerAngle
    have neg1 : (-1 : Fin 3) = 2 := by decide
    fin_cases k
    · simp [triOf, EuclideanGeometry.angle_comm, neg1]
    · simp [triOf, EuclideanGeometry.angle_comm, neg1]
    · simp [triOf, EuclideanGeometry.angle_comm, neg1]

/-- **DCG 48, Theorem 3.1, "if", case (i): a regular triangle has an infinite spectrum.** -/
theorem thm31_regTri_if (P : ConvPoly 3) (hs : ∀ i, P.side i = P.side 0) : (Spec P).Infinite := by
  obtain ⟨T, hcar, hang⟩ := regTri_tri P hs
  have hinf := Erdos634.Draft.Wk22EquiInf.equilateral_c_infinite T hang
  refine hinf.mono ?_
  rintro m ⟨n, D, hD, rfl⟩
  refine ⟨n, ⟨D.toRegion, P, ?_⟩, rfl, ?_⟩
  · show D.target.carrier = P.carrier
    rw [hD, hcar]
  · exact (shape_eq D).symm

/-- **DCG 48, Theorem 3.1, "if" half, cases (i) and (ii) in one statement.** -/
theorem thm31_if_i_ii {M : ℕ} [NeZero M] (P : ConvPoly M) (h : RegTri P ∨ IsPara P) : (Spec P).Infinite := by
  rcases h with ⟨rfl, hs⟩ | ⟨rfl, hp⟩
  · exact thm31_regTri_if P hs
  · exact thm31_para_if P (by simpa using hp 0)

/-! ### witnesses -/

theorem eq_hpos : 0 < cross2 (mkPt 2 0 - mkPt 0 0) (mkPt 1 (Real.sqrt 3) - mkPt 0 0) := by
  have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  simp [cross2, mkPt] <;> nlinarith

noncomputable def eqPoly : ConvPoly 3 :=
  Erdos634.Draft.LaczFormal.RG.convPoly3 (mkPt 0 0) (mkPt 2 0) (mkPt 1 (Real.sqrt 3)) eq_hpos

theorem dist_two (a b c d : ℝ) (h : (a - c) ^ 2 + (b - d) ^ 2 = 2 ^ 2) : dist (mkPt a b) (mkPt c d) = 2 := by
  have h2 := dist_sq_mkPt a b c d
  rw [h] at h2
  exact (sq_eq_sq₀ dist_nonneg (by norm_num)).mp h2

theorem eqPoly_side (i : Fin 3) : eqPoly.side i = 2 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold ConvPoly.side eqPoly Erdos634.Draft.LaczFormal.RG.convPoly3
  fin_cases i
  · exact dist_two 0 0 2 0 (by norm_num)
  · exact dist_two 2 0 1 (Real.sqrt 3) (by nlinarith)
  · exact dist_two 1 (Real.sqrt 3) 0 0 (by nlinarith)

theorem regTri_witness : ∃ P : ConvPoly 3, (∀ i, P.side i = P.side 0) ∧ (Spec P).Infinite := by
  have hs : ∀ i, eqPoly.side i = eqPoly.side 0 := fun i => by rw [eqPoly_side, eqPoly_side]
  exact ⟨eqPoly, hs, thm31_regTri_if eqPoly hs⟩

theorem para_witness : ∃ P : ConvPoly 4, IsPara P ∧ (Spec P).Infinite := by
  refine ⟨Erdos634.Draft.LaczFormal.RG.rectPoly 1 1 one_pos one_pos, ⟨rfl, ?_⟩, thm31_square⟩
  intro i
  fin_cases i <;> (show _ = _; ext k; fin_cases k <;> simp [Erdos634.Draft.LaczFormal.RG.rectPoly, mkPt])

/-- the full "if" half of printed Theorem 3.1, as a `Prop`. -/
def Thm31If : Prop := ∀ (M : ℕ) [NeZero M] (P : ConvPoly M), (RegTri P ∨ IsPara P ∨ Cond3 P) → (Spec P).Infinite

/-- the full "if" half follows from the (iii) clause (NAMED BLOCKER: that clause is not proved here). -/
theorem thm31_if_of_cond3 (h3 : ∀ (M : ℕ) [NeZero M] (P : ConvPoly M), Cond3 P → (Spec P).Infinite) : Thm31If := by
  intro M _ P h
  rcases h with h | h | h
  · exact thm31_if_i_ii P (Or.inl h)
  · exact thm31_if_i_ii P (Or.inr h)
  · exact h3 M P h

end Erdos634.Draft.Wk28Thm31If

#print axioms Erdos634.Draft.Wk28Thm31If.thm31_regTri_if
#print axioms Erdos634.Draft.Wk28Thm31If.thm31_if_i_ii
#print axioms Erdos634.Draft.Wk28Thm31If.regTri_witness
#print axioms Erdos634.Draft.Wk28Thm31If.para_witness
#print axioms Erdos634.Draft.Wk28Thm31If.thm31_if_of_cond3
