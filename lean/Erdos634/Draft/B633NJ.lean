import Mathlib
import Erdos634.Draft.B633NH

/-!
# B633N batch J: Corollary 2 of Beeson-Laczkovich-Zhang (Erdos 633, arXiv 2604.03609 v3): countability

NOTE, UNAUDITED.  Credit: Michael Beeson, Miklos Laczkovich, Yan X. Zhang (Cor 2); the proof here uses ONLY the forward direction `thm1_forward_unc` (unconditional) and the explicit parametrisation of
conditions (2)-(8) of Theorem 1 by rational data.  Beeson-Rosu, Roșu, Paliy, Herdt.  Formalization debt, not progress on the /goal outcomes.

`cor2`: the set of similarity classes (the multiset of the three angles) of NON-ISOSCELES triangles `T` admitting a tiling by a non-square number of congruent triangles is countable.
No elliptic-curve hypothesis is used.
-/

open Real Erdos634.Geometry
open Erdos634.Draft.BeesonOther633G Erdos634.Draft.BeesonOther633I Erdos634.Draft.B633NF Erdos634.Draft.B633NG

namespace Erdos634.Draft.B633NJ

/-- The similarity class of a triangle: its multiset of angles. -/
noncomputable def angMS (T : Erdos634.Geometry.Tri) : Multiset ℝ := ↑[T.angleAt 0, T.angleAt 1, T.angleAt 2]

def NonIso (T : Erdos634.Geometry.Tri) : Prop := ∀ i j, i ≠ j → T.angleAt i ≠ T.angleAt j

noncomputable def f2 (p : ℕ × ℕ) : Multiset ℝ := ↑[arctan ((p.1 : ℝ) / p.2), π / 2 - arctan ((p.1 : ℝ) / p.2), π / 2]
noncomputable def f3 : Multiset ℝ := ↑[π / 6, π / 2, π / 3]
noncomputable def f4 (r : ℚ) : Multiset ℝ := ↑[2 * arctan ((r : ℝ) / √3), 2 * π / 3 - 2 * arctan ((r : ℝ) / √3), π / 3]
noncomputable def f5 (r : ℚ) : Multiset ℝ :=
  ↑[2 * arctan ((r : ℝ) / √3), 2 * (2 * arctan ((r : ℝ) / √3)), π - 3 * (2 * arctan ((r : ℝ) / √3))]
noncomputable def f6 (q : ℚ) : Multiset ℝ := ↑[2 * arcsin (q : ℝ), 2 * (2 * arcsin (q : ℝ)), π - 3 * (2 * arcsin (q : ℝ))]
noncomputable def f7 (p : ℤ × ℤ) : Multiset ℝ :=
  ↑[4 * arcsin ((p.1 : ℝ) / (2 * p.2)), (π - 3 * (4 * arcsin ((p.1 : ℝ) / (2 * p.2))) / 2) / 2,
    4 * arcsin ((p.1 : ℝ) / (2 * p.2)) / 2 + (π - 3 * (4 * arcsin ((p.1 : ℝ) / (2 * p.2))) / 2) / 2]
noncomputable def f8 (r : ℚ) : Multiset ℝ :=
  ↑[2 * arctan ((r : ℝ) / √3), (2 * π - 6 * (2 * arctan ((r : ℝ) / √3))) / 3,
    2 * (2 * arctan ((r : ℝ) / √3)) + (2 * π - 6 * (2 * arctan ((r : ℝ) / √3))) / 3 / 2]

theorem arctan_of_tan_half {A : ℝ} {r : ℚ} (h0 : 0 < A) (h1 : A < π) (hr : (r : ℝ) = √3 * tan (A / 2)) :
    A = 2 * arctan ((r : ℝ) / √3) := by
  have h3p : 0 < √3 := by positivity
  have : (r : ℝ) / √3 = tan (A / 2) := by rw [hr]; field_simp
  rw [this, Real.arctan_tan (by linarith) (by linarith)]; ring

theorem cor2 : Set.Countable {m : Multiset ℝ | ∃ T : Erdos634.Geometry.Tri, NonIso T ∧ NonSquareTiling T ∧ m = angMS T} := by
  have hc : Set.Countable (Set.range f2 ∪ {f3} ∪ Set.range f4 ∪ Set.range f5 ∪ Set.range f6 ∪ Set.range f7 ∪ Set.range f8) := by
    refine (((((((Set.countable_range _).union (Set.countable_singleton _)).union (Set.countable_range _)).union
      (Set.countable_range _)).union (Set.countable_range _)).union (Set.countable_range _)).union (Set.countable_range _))
  refine hc.mono ?_
  rintro m ⟨T, hni, ⟨N, D, hN, hp⟩, rfl⟩
  have hrhs := rhs_of_perm hp (Erdos634.Draft.B633NA.thm1_forward_unc D hN)
  obtain ⟨A, B, C, hABC, h⟩ := hrhs
  obtain ⟨hA, hB, hC0, hs⟩ := perm_facts hABC
  have hpi := pi_pos
  have hm : angMS T = ↑[A, B, C] := by
    unfold angMS; exact (Multiset.coe_eq_coe.mpr hABC).symm
  rw [hm]
  rcases h with h | ⟨hC, M, K, hM, hK, ht, -⟩ | ⟨h1, h2, h3⟩ | ⟨hC, hr⟩ | ⟨hB2, hr⟩ | ⟨hB2, q, hq⟩ | ⟨hCe, M, K, hK, hMK, -⟩ | ⟨hCe, hr⟩
  · exfalso
    obtain ⟨σ, hσ⟩ := perm_equiv (a := ![A, B, C]) (b := T.angleAt) (by simpa using hABC)
    have e0 := hσ 0; have e1 := hσ 1
    simp at e0 e1
    have hne : σ 0 ≠ σ 1 := fun he => by have := σ.injective he; exact absurd this (by decide)
    exact hni _ _ hne (by rw [← e0, ← e1]; exact h)
  · -- (2)
    left; left; left; left; left; left
    refine ⟨(M, K), ?_⟩
    have hAlt : A < π / 2 := by linarith
    have hAe : A = arctan ((M : ℝ) / K) := by rw [← ht, Real.arctan_tan (by linarith) hAlt]
    have eB : B = π / 2 - arctan ((M : ℝ) / K) := by rw [← hAe]; linarith
    have eC : C = π / 2 := hC
    unfold f2; rw [hAe, eB, eC]
  · left; left; left; left; left; right
    obtain ⟨rfl, rfl, rfl⟩ := And.intro h1 (And.intro h2 h3)
    rfl
  · -- (4)
    left; left; left; left; right
    obtain ⟨r, hr⟩ := hr
    refine ⟨r, ?_⟩
    have hAe := arctan_of_tan_half hA (by linarith) hr
    have eB : B = 2 * π / 3 - 2 * arctan ((r : ℝ) / √3) := by rw [← hAe]; linarith
    unfold f4; rw [hAe, eB, hC]
  · -- (5)
    obtain ⟨r, hr⟩ := hr
    left; left; left; right
    refine ⟨r, ?_⟩
    have hAe := arctan_of_tan_half hA (by linarith) hr
    have eC : C = π - 3 * A := by linarith
    unfold f5; rw [eC, hB2, hAe]
  · -- (6)
    left; left; right
    refine ⟨q, ?_⟩
    have hAe : A = 2 * arcsin (q : ℝ) := by
      rw [hq, Real.arcsin_sin (by linarith) (by linarith)]; ring
    have eC : C = π - 3 * A := by linarith
    unfold f6; rw [eC, hB2, hAe]
  · -- (7)
    left; right
    refine ⟨(M, K), ?_⟩
    have hKr : (K : ℝ) ≠ 0 := by exact_mod_cast hK
    have hAe : A = 4 * arcsin ((M : ℝ) / (2 * K)) := by
      have : sin (A / 4) = (M : ℝ) / (2 * K) := by field_simp at hMK ⊢; linarith
      rw [← this, Real.arcsin_sin (by linarith) (by linarith)]; ring
    have eB : B = (π - 3 * A / 2) / 2 := by linarith
    unfold f7; simp only
    rw [← hAe, hCe, eB]
  · -- (8)
    obtain ⟨r, hr⟩ := hr
    right
    refine ⟨r, ?_⟩
    have hAe := arctan_of_tan_half hA (by linarith) hr
    have eB : B = (2 * π - 6 * A) / 3 := by linarith
    unfold f8; rw [hCe, eB, hAe]

#print axioms cor2

end Erdos634.Draft.B633NJ
