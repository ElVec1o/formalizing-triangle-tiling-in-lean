import Mathlib
import Erdos634.Draft.Wk44H

/-!
# Wk44I: field-theoretic tools for Theorem 14, second half (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), proof of Theorem 14, p. 292: "there is an isomorphism `phi` of `C` into itself such that `phi` leaves the elements of `F-bar` fixed and `phi(cot alpha) = u`").

* `extend_hom`: a ring homomorphism from a field `B` into an algebraically closed field `M` extends along every algebraic extension `K / B` (Mathlib `IsAlgClosed.lift` with the algebra structure `sigma0.toAlgebra`).
* `exists_base_hom`: for `t, t'` transcendental over `k`, there is a ring homomorphism `k(t) -> M` that is the structure map on `k` and sends `t` to `t'` (via `RatFunc.algEquivOfTranscendental`).
* `F0c`: the copy of a real field `F0` inside `C`; `transc_complex`: a real number transcendental over `F0` is transcendental over the algebraic closure of `F0c` in `C`.
* `isAlgebraic_I`.
-/

namespace Erdos634.Draft.Wk44I

open IntermediateField Polynomial

theorem extend_hom {B K M : Type*} [Field B] [Field K] [Field M] [Algebra B K] [Algebra.IsAlgebraic B K]
    [IsAlgClosed M] (σ0 : B →+* M) : ∃ σ : K →+* M, ∀ b : B, σ (algebraMap B K b) = σ0 b := by
  letI : Algebra B M := σ0.toAlgebra
  let σ : K →ₐ[B] M := IsAlgClosed.lift
  exact ⟨σ.toRingHom, fun b => σ.commutes b⟩

theorem exists_base_hom {k M : Type*} [Field k] [Field M] [Algebra k M] (t t' : M)
    (ht : Transcendental k t) (ht' : Transcendental k t') :
    ∃ σ0 : (k⟮t⟯ : IntermediateField k M) →+* M, (∀ c : k, σ0 (algebraMap k (k⟮t⟯ : IntermediateField k M) c) = algebraMap k M c) ∧
      σ0 (AdjoinSimple.gen k t) = t' := by
  let eqv : (k⟮t⟯ : IntermediateField k M) ≃ₐ[k] (k⟮t'⟯ : IntermediateField k M) :=
    (RatFunc.algEquivOfTranscendental t ht).symm.trans (RatFunc.algEquivOfTranscendental t' ht')
  refine ⟨((k⟮t'⟯ : IntermediateField k M).val.comp eqv.toAlgHom).toRingHom, ?_, ?_⟩
  · intro c
    exact ((k⟮t'⟯ : IntermediateField k M).val.comp eqv.toAlgHom).commutes c
  · show ((eqv (AdjoinSimple.gen k t) : (k⟮t'⟯ : IntermediateField k M)) : M) = t'
    show (((RatFunc.algEquivOfTranscendental t' ht') ((RatFunc.algEquivOfTranscendental t ht).symm (AdjoinSimple.gen k t))) : M) = t'
    rw [RatFunc.algEquivOfTranscendental_symm_gen]
    exact RatFunc.algEquivOfTranscendental_X t' ht'

theorem isAlgebraic_I (F : Type*) [Field F] [Algebra F ℂ] : IsAlgebraic F Complex.I := by
  refine ⟨Polynomial.X ^ 2 + Polynomial.C 1, (Polynomial.monic_X_pow_add_C (1 : F) (by norm_num)).ne_zero, ?_⟩
  simp [Complex.I_sq]

/-- the `Q`-algebra embedding `R -> C` -/
noncomputable def ofRealQ : ℝ →ₐ[ℚ] ℂ := (Complex.ofRealAm).restrictScalars ℚ

/-- the copy of a real field inside `C` -/
noncomputable def F0c (F0 : IntermediateField ℚ ℝ) : IntermediateField ℚ ℂ := F0.map ofRealQ

theorem mem_F0c {F0 : IntermediateField ℚ ℝ} {r : ℝ} (hr : r ∈ F0) : (r : ℂ) ∈ F0c F0 :=
  (IntermediateField.mem_map _).mpr ⟨r, hr, rfl⟩

/-- a real number transcendental over `F0` is transcendental over the algebraic closure of `F0c` in `C` -/
theorem transc_complex (F0 : IntermediateField ℚ ℝ) (x : ℝ) (hx : Transcendental F0 x) :
    Transcendental ↥(algebraicClosure (F0c F0) ℂ) (x : ℂ) := by
  intro hA
  have h1 : IsAlgebraic (F0c F0) (x : ℂ) := hA.restrictScalars (F0c F0)
  let e : ↥F0 ≃ₐ[ℚ] ↥(F0c F0) := F0.equivMap ofRealQ
  apply hx
  refine IsAlgebraic.of_ringHom_of_comp_eq (e : ↥F0 →+* ↥(F0c F0)) (Complex.ofRealHom) h1 e.surjective Complex.ofReal_injective ?_
  ext r
  show ((e r : ↥(F0c F0)) : ℂ) = ((r : ℝ) : ℂ)
  first | rfl | simp [e, ofRealQ]

end Erdos634.Draft.Wk44I

#print axioms Erdos634.Draft.Wk44I.extend_hom
#print axioms Erdos634.Draft.Wk44I.exists_base_hom
#print axioms Erdos634.Draft.Wk44I.isAlgebraic_I
#print axioms Erdos634.Draft.Wk44I.transc_complex
