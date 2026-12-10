import Mathlib
import Erdos634.Draft.L95CThm26Printed
import Erdos634.Draft.LaczFormalDM140T53d

/-!
# LaczWrap 2: DM 140 (1995), Theorem 2.6, bridge `SixShapes T` -> "c(T) >= 6" (2026-11-21)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Laczkovich (Discrete Math. 140 (1995), Theorem 2.6), Beeson-Zhang.  Statement-match read:
READ_LACZ_DM-Thm2.6_2026-11-21.md (the print's "c(T) >= 6" was only `SixShapes T`, no link to `cSet/cT`).

DEFINITION USED (the printed one, Intro of the paper): `c(T)` = the number of distinct non-similar triangles `Delta` such that `T` can
be dissected into congruent triangles similar to `Delta`.  In Lean `cSet T` (`LaczFormalDM140T53c`) is the set of similarity classes
(angle multisets, `shape`) of the models of `CongruentDissection`s with target exactly `T`; `cT T = (cSet T).ncard` is the junk value `0`
when `cSet T` is infinite, so "c(T) >= 6" is stated with `encard` (which counts infinite sets correctly): `6 <= (cSet T).encard`.

What is proved.
* `printedConcl_mem_cSet`: `PrintedConcl T a b c` gives the class `{a,b,c}` in `cSet T` (re-targeting by `retargetC`).
* `ms3_perm`: equal angle multisets of two triples give a permutation of `Fin 3` between them.
* `sixShapes_encard`: `SixShapes T -> 6 <= (cSet T).encard`; `sixShapes_cT`: `6 <= cT T  or  (cSet T).Infinite`.
* `thm26_c_ge_six`: the printed Theorem 2.6: the set of base angles alpha in (0, pi/2) of isosceles triangles T (angles
  (alpha, alpha, pi - 2 alpha)) with `6 <= (cSet T).encard` is infinite (same set of alpha as `L95C.thm26_printed`; distinct alpha are
  non-similar triangles).
* Non-vacuity: `thm26_c_ge_six_nonempty` (that set is non-empty).
NOT proved (named): the print's wider range of r (Lean's family is inside (0, pi/12)); `c(T) = 6` exactly (needs `s(T) <= 6` with
equality and `cSet T` finite; see the DM-Intro read).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.LaczL35 Erdos634.Laczkovich9w Erdos634.Laczkovich9

namespace Erdos634.Draft.LaczWrapThm26

theorem two_ms (b c b' c' : ℝ) (h : ({b, c} : Multiset ℝ) = {b', c'}) : (b = b' ∧ c = c') ∨ (b = c' ∧ c = b') := by
  have h' : b ::ₘ ({c} : Multiset ℝ) = b' ::ₘ ({c'} : Multiset ℝ) := by simpa using h
  rcases Multiset.cons_eq_cons.mp h' with ⟨e1, e2⟩ | ⟨-, cs, h1, h2⟩
  · exact Or.inl ⟨e1, Multiset.singleton_inj.mp e2⟩
  · have hc : cs = 0 := by
      have := congrArg Multiset.card h1
      simp at this
      exact this
    subst hc
    simp at h1 h2
    exact Or.inr ⟨h2.symm, h1⟩

/-- equal angle multisets give a permutation of `Fin 3`. -/
theorem ms3_perm (a b c a' b' c' : ℝ) (h : ({a, b, c} : Multiset ℝ) = {a', b', c'}) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ k, (![a', b', c'] : Fin 3 → ℝ) (σ k) = (![a, b, c] : Fin 3 → ℝ) k := by
  have h' : a ::ₘ ({b, c} : Multiset ℝ) = a' ::ₘ ({b', c'} : Multiset ℝ) := by simpa using h
  rcases Multiset.cons_eq_cons.mp h' with ⟨e1, e2⟩ | ⟨hne, cs, h1, h2⟩
  · rcases two_ms b c b' c' e2 with ⟨f1, f2⟩ | ⟨f1, f2⟩
    · refine ⟨1, fun k => ?_⟩
      fin_cases k <;> simp [e1, f1, f2]
    · refine ⟨Equiv.swap 1 2, fun k => ?_⟩
      fin_cases k <;> simp [e1, f1, f2, Equiv.swap_apply_def]
  · have hcard : Multiset.card cs = 1 := by
      have := congrArg Multiset.card h1
      simp at this
      omega
    obtain ⟨d, rfl⟩ := Multiset.card_eq_one.mp hcard
    have h1' : ({b, c} : Multiset ℝ) = {a', d} := by simpa using h1
    have h2' : ({b', c'} : Multiset ℝ) = {a, d} := by simpa using h2
    rcases two_ms _ _ _ _ h1' with ⟨f1, f2⟩ | ⟨f1, f2⟩ <;> rcases two_ms _ _ _ _ h2' with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · refine ⟨Equiv.swap 0 1, fun k => ?_⟩
      fin_cases k <;> simp [f1, f2, g1, g2, Equiv.swap_apply_def]
    · have s0 : (finRotate 3).symm (0 : Fin 3) = 2 := by decide
      have s1 : (finRotate 3).symm (1 : Fin 3) = 0 := by decide
      have s2 : (finRotate 3).symm (2 : Fin 3) = 1 := by decide
      refine ⟨(finRotate 3).symm, fun k => ?_⟩
      fin_cases k <;> simp [s0, s1, s2, f1, f2, g1, g2]
    · have s0 : finRotate 3 (0 : Fin 3) = 1 := by decide
      have s1 : finRotate 3 (1 : Fin 3) = 2 := by decide
      have s2 : finRotate 3 (2 : Fin 3) = 0 := by decide
      refine ⟨finRotate 3, fun k => ?_⟩
      fin_cases k <;> simp [s0, s1, s2, f1, f2, g1, g2]
    · refine ⟨Equiv.swap 0 2, fun k => ?_⟩
      fin_cases k <;> simp [f1, f2, g1, g2, Equiv.swap_apply_def]

/-- A printed dissection conclusion gives its similarity class in `cSet T`. -/
theorem printedConcl_mem_cSet (T : Tri) (a b c : ℝ) (h : PrintedConcl T a b c) : ({a, b, c} : Multiset ℝ) ∈ cSet T := by
  obtain ⟨Δ', h0, h1, h2, M, D, hD, hcong⟩ := h
  obtain ⟨σ, hσ⟩ := hcong.cornerAngle_perm
  refine ⟨M, retargetC D T hD.symm, rfl, ?_⟩
  show shape D.model = _
  have e : ∀ k, D.model.angleAt k = Δ'.angleAt (σ k) := fun k => (hσ k).symm
  have step : shape D.model = shape Δ' := by
    rw [shape_perm Δ' σ]
    show ({D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2} : Multiset ℝ) = _
    rw [e 0, e 1, e 2]
  rw [step]
  show ({Δ'.angleAt 0, Δ'.angleAt 1, Δ'.angleAt 2} : Multiset ℝ) = _
  rw [show Δ'.angleAt 0 = a from h0, show Δ'.angleAt 1 = b from h1, show Δ'.angleAt 2 = c from h2]

/-- **DM 140, Theorem 2.6, the clause `c(T) >= 6`:** six pairwise non-similar dissection classes give `6 <= c(T)`. -/
theorem sixShapes_encard (T : Tri) (h : SixShapes T) : (6 : ℕ∞) ≤ (cSet T).encard := by
  obtain ⟨x, y, z, hc, hne⟩ := h
  let g : Fin 6 → Multiset ℝ := fun i => {x i, y i, z i}
  have hg : Function.Injective g := by
    intro i j hij
    by_contra hneq
    obtain ⟨σ, hσ⟩ := ms3_perm _ _ _ _ _ _ hij
    exact hne i j hneq σ hσ
  have hsub : ((Finset.univ.image g : Finset (Multiset ℝ)) : Set (Multiset ℝ)) ⊆ cSet T := by
    intro m hm
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hm
    obtain ⟨i, rfl⟩ := hm
    exact printedConcl_mem_cSet T _ _ _ (hc i)
  have hcard : (Finset.univ.image g).card = 6 := by
    rw [Finset.card_image_of_injective _ hg]; simp
  calc (6 : ℕ∞) = ((Finset.univ.image g : Finset (Multiset ℝ)) : Set (Multiset ℝ)).encard := by
        rw [Set.encard_coe_eq_coe_finsetCard, hcard]; rfl
    _ ≤ (cSet T).encard := Set.encard_le_encard hsub

theorem sixShapes_cT (T : Tri) (h : SixShapes T) : 6 ≤ cT T ∨ (cSet T).Infinite := by
  by_cases hf : (cSet T).Finite
  · left
    have := sixShapes_encard T h
    rw [← hf.cast_ncard_eq] at this
    exact_mod_cast this
  · right; exact hf

/-- **DM 140, Theorem 2.6 (printed):** infinitely many isosceles triangles `T` (base angle `alpha`) have `c(T) >= 6`. -/
theorem thm26_c_ge_six :
    {α : ℝ | 0 < α ∧ α < Real.pi / 2 ∧ ∃ T : Tri, HasAngles T α α (Real.pi - 2 * α) ∧ (6 : ℕ∞) ≤ (cSet T).encard}.Infinite := by
  refine Erdos634.L95C.thm26_printed.mono ?_
  rintro α ⟨h0, h1, T, hT, h6⟩
  exact ⟨h0, h1, T, hT, sixShapes_encard T h6⟩

theorem thm26_c_ge_six_nonempty :
    {α : ℝ | 0 < α ∧ α < Real.pi / 2 ∧ ∃ T : Tri, HasAngles T α α (Real.pi - 2 * α) ∧ (6 : ℕ∞) ≤ (cSet T).encard}.Nonempty :=
  thm26_c_ge_six.nonempty

end Erdos634.Draft.LaczWrapThm26

#print axioms Erdos634.Draft.LaczWrapThm26.ms3_perm
#print axioms Erdos634.Draft.LaczWrapThm26.printedConcl_mem_cSet
#print axioms Erdos634.Draft.LaczWrapThm26.sixShapes_encard
#print axioms Erdos634.Draft.LaczWrapThm26.sixShapes_cT
#print axioms Erdos634.Draft.LaczWrapThm26.thm26_c_ge_six
#print axioms Erdos634.Draft.LaczWrapThm26.thm26_c_ge_six_nonempty
