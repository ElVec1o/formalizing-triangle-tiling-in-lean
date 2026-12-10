import Mathlib
import Erdos634.Draft.Wk67C
import Erdos634.Draft.Wk28Thm31If

/-!
# Wk67D: DCG 48 (2012), Theorem 3.1 "only if" and Theorem 3.4 (i)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, Theorem 3.1 and its proof, p. 336-337; Theorem 3.4 (i) and its proof, p. 340; [3] = DCG 19 (1998) Theorem 4;
[5] = Niven-type theorem, here Mathlib's Niven via `Laczkovich9.cos_two_pi_div`), Beeson, Beeson-Zhang (framework `Thm21Def`, `RG.theorem21_unconditional`).

PRINTED.  Theorem 3.1: for a convex `N`-gon `A`, `c(A) = infinity` iff `A` is (i) a regular triangle, (ii) a parallelogram, or (iii) rational with `N - 2` angles equal to some `delta` with
`cos delta` rational and the other two integer multiples of `pi - delta`.  Proof of "only if" (p. 336): by [3, Theorem 4] only finitely many triples have an irregular tiling; so if
`c(A) = infinity` infinitely many triples have a regular tiling; the triples of the cases (v), (vii), (viii), (ix) of Theorem 2.1 are determined by `A` (finitely many); so a regular tiling
falls in (i)-(iv) or (vi), and each of these gives (i), (ii) or (iii).  Theorem 3.4 (i): `c(R_N) < infinity` for `N != 3, 4, 6`.

LEAN.  `Spec P` (`Laczkovich9z6.Spec`) is the set of shapes (multisets of the three angles) of the congruent tilings of `P` (`PolyTiling N M` with `T.P = P`, any `N`), `c(P)` its cardinality.
* `thm31_only_if : Thm31OnlyIf`, i.e. `forall M P, (Spec P).Infinite -> RegTri P \/ IsPara P \/ Cond3 P` (the printed "only if", with `Cond3` the printed (iii)).
* `thm34i : Thm34i`, i.e. for `N != 3, 4, 6` and `P : ConvPoly N` a regular `N`-gon (`RegNgon`), `(Spec P).Finite` (the printed Theorem 3.4 (i), through `thm34i_of_thm31`).
Readings: "regular" in Theorem 2.1's sense is `Regular3` (one of the three printed alternatives), relabelled to `RegularPQ` by `regular3_pq` (the shape is unchanged: `shape_relabel`); Theorem 2.1 is the
repaired form `RG.theorem21_unconditional` (Lemma 7.1 (i) as printed is false, see PAPER_MAP); "the number of triples" is the number of shapes (unordered).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.TilePlacement
  Erdos634.Laczkovich9z6 Erdos634.Laczkovich9z4 Erdos634.Draft.LaczFormal4

namespace Erdos634.Draft.Wk67

/-- **DCG 48 (2012), Theorem 3.1, "only if".** -/
theorem thm31_only_if : Thm31OnlyIf := by
  intro M _ P hinf
  by_contra hnot
  apply hinf
  refine ((irr_shapes_finite P).union (exc_finite P)).subset ?_
  rintro m ⟨N, T, hTP, rfl⟩
  by_cases hr : Regular3 T.C
  · obtain ⟨σ, hσ⟩ := regular3_pq T.C hr
    let T' : PolyTiling N M := ⟨relabel T.C σ, T.P, T.region_eq⟩
    have hc := Erdos634.Draft.LaczFormal.RG.theorem21_unconditional N M T' hσ
    have hPT : T'.P = P := hTP
    have hsh : shape T.C = shape T'.C := (shape_relabel T.C σ).symm
    rcases hc with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
    · exact absurd (class_cond T'.C P (by rw [← hPT]; exact Or.inl h1)) hnot
    · exact absurd (class_cond T'.C P (by rw [← hPT]; exact Or.inr (Or.inl h2))) hnot
    · exact absurd (class_cond T'.C P (by rw [← hPT]; exact Or.inr (Or.inr (Or.inl h3)))) hnot
    · exact absurd (class_cond T'.C P (by rw [← hPT]; exact Or.inr (Or.inr (Or.inr (Or.inl h4))))) hnot
    · exact Or.inr ⟨N, T'.C, hsh, Or.inl (by rw [← hPT]; exact h5)⟩
    · exact absurd (class_cond T'.C P (by rw [← hPT]; exact Or.inr (Or.inr (Or.inr (Or.inr h6))))) hnot
    · exact Or.inr ⟨N, T'.C, hsh, Or.inr (Or.inl (by rw [← hPT]; exact h7))⟩
    · exact Or.inr ⟨N, T'.C, hsh, Or.inr (Or.inr (Or.inl (by rw [← hPT]; exact h8)))⟩
    · exact Or.inr ⟨N, T'.C, hsh, Or.inr (Or.inr (Or.inr (by rw [← hPT]; exact h9)))⟩
  · exact Or.inl ⟨N, T, hTP, hr, rfl⟩

/-- **DCG 48 (2012), Theorem 3.4 (i):** `c(R_N) < infinity` for `N != 3, 4, 6`. -/
theorem thm34i : Thm34i := thm34i_of_thm31 thm31_only_if

/-- the "if" half is exactly the open clause (iii): the full iff of Theorem 3.1 follows from the clause `Cond3 -> infinite spectrum` (taken as a HYPOTHESIS; named blocker, not proved here) -/
theorem thm31_iff_of_cond3_if (h3 : ∀ (M : ℕ) [NeZero M] (P : ConvPoly M), Cond3 P → (Spec P).Infinite) : Thm31 := by
  intro M _ P
  exact ⟨fun h => thm31_only_if M P h,
    fun h => Erdos634.Draft.Wk28Thm31If.thm31_if_of_cond3 h3 M P h⟩

/-! ### Witnesses and controls -/

/-- the hypothesis of `thm31_only_if` is satisfiable: a regular triangle with infinite spectrum, and the conclusion is obtained -/
theorem only_if_witness_tri : ∃ P : ConvPoly 3, (Spec P).Infinite ∧ (RegTri P ∨ IsPara P ∨ Cond3 P) := by
  obtain ⟨P, -, hP⟩ := Erdos634.Draft.Wk28Thm31If.regTri_witness
  exact ⟨P, hP, thm31_only_if 3 P hP⟩

/-- the hypothesis is satisfiable in the parallelogram branch -/
theorem only_if_witness_para : ∃ P : ConvPoly 4, (Spec P).Infinite ∧ (RegTri P ∨ IsPara P ∨ Cond3 P) := by
  obtain ⟨P, -, hP⟩ := Erdos634.Draft.Wk28Thm31If.para_witness
  exact ⟨P, hP, thm31_only_if 4 P hP⟩

/-- negative control for `thm34i`: the regular octagon has finite spectrum (so it is not in the hypothesis class of `thm31_only_if`) -/
theorem oct_spec_finite : (Spec Erdos634.Draft.LaczFormal.IsoWit.oct).Finite :=
  thm34i 8 (by decide) (by decide) (by decide) _ regNgon_oct

#print axioms Erdos634.Draft.Wk67.thm31_only_if
#print axioms Erdos634.Draft.Wk67.thm34i
#print axioms Erdos634.Draft.Wk67.thm31_iff_of_cond3_if
#print axioms Erdos634.Draft.Wk67.only_if_witness_tri
#print axioms Erdos634.Draft.Wk67.only_if_witness_para
#print axioms Erdos634.Draft.Wk67.oct_spec_finite

end Erdos634.Draft.Wk67
