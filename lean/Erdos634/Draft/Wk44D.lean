import Mathlib

/-!
# Wk44D: transcendental numbers over a countable field, in every open interval (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), proof of Theorem 14: "Since `U` is everywhere dense in `R`" for the set `U` of reals transcendental over `F_1`).

* `countable_adjoin`: `Q(S)` is countable for a countable set `S` of reals (rational functions in countably many variables over `Q`).
* `countable_adjoin_simple`: if `x` is algebraic over a countable `F0`, then `F0(x)` is countable.
* `exists_transc_Ioo`: for `F0` countable and `x` algebraic over `F0`, every nonempty open interval contains a real number transcendental over `F0(x)`
  (the set of numbers algebraic over a countable field is countable, `Algebraic.countable`, while an interval has positive measure).
-/

namespace Erdos634.Draft.Wk44D

open IntermediateField Polynomial MeasureTheory

theorem countable_mvPoly (S : Set ℝ) (hS : S.Countable) : Countable (MvPolynomial S ℚ) := by
  haveI : Countable S := hS.to_subtype
  rw [← Cardinal.mk_le_aleph0_iff]
  refine MvPolynomial.cardinalMk_le_max.trans ?_
  exact sup_le (sup_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl

/-- `Q(S)` is countable for a countable set `S` of reals -/
theorem countable_adjoin (S : Set ℝ) (hS : S.Countable) : Countable (IntermediateField.adjoin ℚ S) := by
  haveI := countable_mvPoly S hS
  let g : S → ℝ := fun s => (s : ℝ)
  let f : MvPolynomial S ℚ × MvPolynomial S ℚ → ℝ := fun p => MvPolynomial.aeval g p.1 / MvPolynomial.aeval g p.2
  have hS' : Set.range g = S := Subtype.range_coe
  have hsub : ((IntermediateField.adjoin ℚ S : IntermediateField ℚ ℝ) : Set ℝ) ⊆ Set.range f := by
    intro x hx
    obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
    rw [← hS', Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨p, rfl⟩ := hr
    obtain ⟨q, rfl⟩ := hs
    exact ⟨(p, q), rfl⟩
  exact ((Set.countable_range f).mono hsub).to_subtype

/-- `F0(x)` is countable for `F0` countable and `x` algebraic over `F0` -/
theorem countable_adjoin_simple (F0 : IntermediateField ℚ ℝ) [Countable F0] (x : ℝ) (hx : IsAlgebraic F0 x) :
    Countable (F0⟮x⟯ : IntermediateField F0 ℝ) := by
  have hint : IsIntegral F0 x := hx.isIntegral
  haveI : Algebra.IsAlgebraic F0 (F0⟮x⟯ : IntermediateField F0 ℝ) := IntermediateField.isAlgebraic_adjoin_simple hint
  have hsub : ((F0⟮x⟯ : IntermediateField F0 ℝ) : Set ℝ) ⊆ {z : ℝ | IsAlgebraic F0 z} := by
    intro z hz
    have h1 : IsAlgebraic F0 (⟨z, hz⟩ : (F0⟮x⟯ : IntermediateField F0 ℝ)) := Algebra.IsAlgebraic.isAlgebraic _
    exact (IntermediateField.isAlgebraic_iff.mp h1)
  exact ((Algebraic.countable F0 ℝ).mono hsub).to_subtype

set_option synthInstance.maxHeartbeats 400000 in
/-- **Transcendentals over `F0(x)` are dense**: every nonempty open interval contains one. -/
theorem exists_transc_Ioo (F0 : IntermediateField ℚ ℝ) [Countable F0] (x : ℝ) (hx : IsAlgebraic F0 x) (a b : ℝ) (hab : a < b) :
    ∃ u ∈ Set.Ioo a b, Transcendental (F0⟮x⟯ : IntermediateField F0 ℝ) u := by
  haveI := countable_adjoin_simple F0 x hx
  have hc : Set.Countable {z : ℝ | IsAlgebraic (F0⟮x⟯ : IntermediateField F0 ℝ) z} := Algebraic.countable _ ℝ
  by_contra hcon
  push Not at hcon
  have hsub : Set.Ioo a b ⊆ {z : ℝ | IsAlgebraic (F0⟮x⟯ : IntermediateField F0 ℝ) z} := by
    intro u hu
    by_contra hnot
    exact hcon u hu hnot
  have h0 : volume (Set.Ioo a b) = 0 := measure_mono_null hsub (hc.measure_zero volume)
  rw [Real.volume_Ioo] at h0
  simp at h0
  linarith

end Erdos634.Draft.Wk44D

#print axioms Erdos634.Draft.Wk44D.countable_adjoin
#print axioms Erdos634.Draft.Wk44D.countable_adjoin_simple
#print axioms Erdos634.Draft.Wk44D.exists_transc_Ioo
