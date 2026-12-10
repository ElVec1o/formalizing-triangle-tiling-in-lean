import Mathlib

/-!
# Wk37L19A: transcendence-degree bounds for `Q(i, e^{i alpha}, e^{i beta})` (2026-11-25)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: Miklos Laczkovich (Combinatorica 10 (1990),
Lemma 19 and its proof, p. 293); this file is the field-theoretic half (no geometry).

For `u, v` in `C` let `E3 u v = Q(i, u, v)`.  Mathlib's `Algebra.IsAlgebraic.trdeg_le_cardinalMk` (transcendence degree at most the cardinality of a
set over whose adjoin the field is algebraic) gives:
* `trdeg_le_two`: `trdeg Q (E3 u v) <= 2`;
* `trdeg_le_one_of_rel`: if `u^a v^b = +-1` with `u != 0`, `b != 0` then `trdeg <= 1` (and symmetrically with `a != 0`);
* `trdeg_le_zero_of_roots`: if `u^m = +-1`, `v^n = +-1` (`m, n > 0`) then `trdeg = 0`.
-/

open Algebra Cardinal Complex

namespace Erdos634.Draft.Wk37L19A

noncomputable section

/-- `Q(i, u, v) <= C`. -/
abbrev E3 (u v : ℂ) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ ({I, u, v} : Set ℂ)

theorem I_mem (u v : ℂ) : I ∈ E3 u v := IntermediateField.subset_adjoin ℚ _ (by simp)
theorem u_mem (u v : ℂ) : u ∈ E3 u v := IntermediateField.subset_adjoin ℚ _ (by simp)
theorem v_mem (u v : ℂ) : v ∈ E3 u v := IntermediateField.subset_adjoin ℚ _ (by simp)

/-- the generators as elements of the field `E3 u v`. -/
def iK (u v : ℂ) : E3 u v := ⟨I, I_mem u v⟩
def uK (u v : ℂ) : E3 u v := ⟨u, u_mem u v⟩
def vK (u v : ℂ) : E3 u v := ⟨v, v_mem u v⟩

/-- Generic principle: if the three generators are algebraic over `Q[s]`, the field has transcendence degree at most `#s`. -/
theorem trdeg_le_of_gens (u v : ℂ) (s : Set (E3 u v))
    (hI : IsAlgebraic (Algebra.adjoin ℚ s) (iK u v))
    (hu : IsAlgebraic (Algebra.adjoin ℚ s) (uK u v))
    (hv : IsAlgebraic (Algebra.adjoin ℚ s) (vK u v)) :
    Algebra.trdeg ℚ (E3 u v) ≤ Cardinal.mk s := by
  haveI : Algebra.IsAlgebraic (Algebra.adjoin ℚ s) (E3 u v) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨x, hx⟩ := x
    refine IntermediateField.adjoin_induction ℚ
      (p := fun x hx => IsAlgebraic (Algebra.adjoin ℚ s) (⟨x, hx⟩ : E3 u v)) ?_ ?_ ?_ ?_ ?_ hx
    · intro x hx'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      rcases hx' with rfl | rfl | rfl
      · exact hI
      · exact hu
      · exact hv
    · intro q
      have := isAlgebraic_algebraMap (R := Algebra.adjoin ℚ s) (A := E3 u v) (algebraMap ℚ (Algebra.adjoin ℚ s) q)
      convert this using 1
    · intro x y hx hy h1 h2
      exact IsAlgebraic.add h1 h2
    · intro x hx h1
      exact IsAlgebraic.inv h1
    · intro x y hx hy h1 h2
      exact IsAlgebraic.mul h1 h2
  exact Algebra.IsAlgebraic.trdeg_le_cardinalMk ℚ s

section helpers

variable {R K : Type*} [CommRing R] [Nontrivial R] [Field K] [Algebra R K]

theorem alg_of_pow_eq (x : K) (m : ℕ) (hm : 0 < m) (h : x ^ m = 1 ∨ x ^ m = -1) : IsAlgebraic R x := by
  apply IsAlgebraic.of_pow hm
  rcases h with h | h
  · rw [h]; exact isAlgebraic_one
  · rw [h]
    have := isAlgebraic_algebraMap (R := R) (A := K) (-1)
    simpa using this

theorem alg_pow' [IsDomain R] {x : K} (hx : IsAlgebraic R x) (m : ℕ) : IsAlgebraic R (x ^ m) := by
  have h : x ∈ Subalgebra.algebraicClosure R K := hx
  have h2 : x ^ m ∈ Subalgebra.algebraicClosure R K := pow_mem h m
  exact h2

theorem alg_mul' [IsDomain R] {x y : K} (hx : IsAlgebraic R x) (hy : IsAlgebraic R y) :
    IsAlgebraic R (x * y) := by
  have h : x ∈ Subalgebra.algebraicClosure R K := hx
  have h' : y ∈ Subalgebra.algebraicClosure R K := hy
  have h2 : x * y ∈ Subalgebra.algebraicClosure R K := mul_mem h h'
  exact h2

theorem alg_zpow [IsDomain R] {x : K} (hx : IsAlgebraic R x) (n : ℤ) : IsAlgebraic R (x ^ n) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact alg_pow' hx m
  · rw [zpow_neg, zpow_natCast]
    exact IsAlgebraic.inv (alg_pow' hx m)

theorem alg_of_rel [IsDomain R] (a b : ℤ) (x y : K) (hx0 : x ≠ 0) (hx : IsAlgebraic R x) (hb : b ≠ 0) (ε : K)
    (hε : ε = 1 ∨ ε = -1) (h : x ^ a * y ^ b = ε) : IsAlgebraic R y := by
  have hε' : IsAlgebraic R ε := by
    rcases hε with rfl | rfl
    · exact isAlgebraic_one
    · have := isAlgebraic_algebraMap (R := R) (A := K) (-1)
      simpa using this
  have hxa : x ^ a ≠ 0 := zpow_ne_zero a hx0
  have hy : y ^ b = (x ^ (-a)) * ε := by
    rw [zpow_neg]
    field_simp
    rw [mul_comm]; exact h
  have hyalg : IsAlgebraic R (y ^ b) := by
    rw [hy]
    exact alg_mul' (alg_zpow hx (-a)) hε'
  rcases Int.eq_nat_or_neg b with ⟨m, rfl | rfl⟩
  · have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · exact absurd (by simp [h0]) hb
      · exact h0
    rw [zpow_natCast] at hyalg
    exact IsAlgebraic.of_pow hm hyalg
  · have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · exact absurd (by simp [h0]) hb
      · exact h0
    rw [zpow_neg, zpow_natCast] at hyalg
    exact IsAlgebraic.of_pow hm (IsAlgebraic.inv_iff.mp hyalg)

end helpers

theorem iK_sq (u v : ℂ) : iK u v ^ 2 = -1 := by
  apply Subtype.ext
  show I ^ 2 = -1
  exact Complex.I_sq

theorem iK_alg (u v : ℂ) (s : Set (E3 u v)) : IsAlgebraic (Algebra.adjoin ℚ s) (iK u v) :=
  alg_of_pow_eq (iK u v) 2 (by norm_num) (Or.inr (iK_sq u v))

theorem mem_gen {u v : ℂ} (s : Set (E3 u v)) {x : E3 u v} (hx : x ∈ s) :
    IsAlgebraic (Algebra.adjoin ℚ s) x := by
  have h : x = algebraMap (Algebra.adjoin ℚ s) (E3 u v) ⟨x, Algebra.subset_adjoin hx⟩ := rfl
  rw [h]
  exact isAlgebraic_algebraMap _

theorem two_le_card_pair (a b : E3 u v) : Cardinal.mk ({a, b} : Set (E3 u v)) ≤ 2 := by
  have := @Cardinal.mk_insert_le _ ({b} : Set (E3 u v)) a
  rw [Cardinal.mk_singleton] at this
  simpa [one_add_one_eq_two] using this

theorem trdeg_le_two (u v : ℂ) : Algebra.trdeg ℚ (E3 u v) ≤ 2 := by
  have h := trdeg_le_of_gens u v {uK u v, vK u v} (iK_alg u v _)
    (mem_gen _ (by simp)) (mem_gen _ (by simp))
  exact h.trans (two_le_card_pair _ _)

theorem zpow_K (u v : ℂ) (a b : ℤ) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hu : u ≠ 0) (hv : v ≠ 0)
    (h : u ^ a * v ^ b = ε) :
    ∃ εK : E3 u v, (εK = 1 ∨ εK = -1) ∧ uK u v ^ a * vK u v ^ b = εK := by
  have hmem : ε ∈ E3 u v := by
    rcases hε with rfl | rfl
    · exact one_mem _
    · exact neg_mem (one_mem _)
  refine ⟨⟨ε, hmem⟩, ?_, ?_⟩
  · rcases hε with rfl | rfl
    · left; rfl
    · right; rfl
  · apply Subtype.ext
    show u ^ a * v ^ b = ε
    exact h

/-- relation `u^a v^b = +-1` with `b != 0`: transcendence degree at most one. -/
theorem trdeg_le_one_of_rel (u v : ℂ) (a b : ℤ) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hu : u ≠ 0) (hv : v ≠ 0)
    (hb : b ≠ 0) (h : u ^ a * v ^ b = ε) : Algebra.trdeg ℚ (E3 u v) ≤ 1 := by
  obtain ⟨εK, hεK, hK⟩ := zpow_K u v a b ε hε hu hv h
  have hu0 : uK u v ≠ 0 := fun h0 => hu (congrArg Subtype.val h0)
  have hvalg : IsAlgebraic (Algebra.adjoin ℚ ({uK u v} : Set (E3 u v))) (vK u v) :=
    alg_of_rel a b _ _ hu0 (mem_gen _ (by simp)) hb εK hεK hK
  have h1 := trdeg_le_of_gens u v {uK u v} (iK_alg u v _) (mem_gen _ (by simp)) hvalg
  simpa using h1

theorem trdeg_le_one_of_rel' (u v : ℂ) (a b : ℤ) (ε : ℂ) (hε : ε = 1 ∨ ε = -1) (hu : u ≠ 0) (hv : v ≠ 0)
    (ha : a ≠ 0) (h : u ^ a * v ^ b = ε) : Algebra.trdeg ℚ (E3 u v) ≤ 1 := by
  obtain ⟨εK, hεK, hK⟩ := zpow_K u v a b ε hε hu hv h
  have hv0 : vK u v ≠ 0 := fun h0 => hv (congrArg Subtype.val h0)
  have hK' : vK u v ^ b * uK u v ^ a = εK := by rw [mul_comm]; exact hK
  have hualg : IsAlgebraic (Algebra.adjoin ℚ ({vK u v} : Set (E3 u v))) (uK u v) :=
    alg_of_rel b a _ _ hv0 (mem_gen _ (by simp)) ha εK hεK hK'
  have h1 := trdeg_le_of_gens u v {vK u v} (iK_alg u v _) hualg (mem_gen _ (by simp))
  simpa using h1

theorem trdeg_le_zero_of_roots (u v : ℂ) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hu : u ^ m = 1 ∨ u ^ m = -1)
    (hv : v ^ n = 1 ∨ v ^ n = -1) : Algebra.trdeg ℚ (E3 u v) ≤ 0 := by
  have hu' : (uK u v) ^ m = 1 ∨ (uK u v) ^ m = -1 := by
    rcases hu with h | h
    · left; exact Subtype.ext (by show u ^ m = 1; exact h)
    · right; exact Subtype.ext (by show u ^ m = -1; exact h)
  have hv' : (vK u v) ^ n = 1 ∨ (vK u v) ^ n = -1 := by
    rcases hv with h | h
    · left; exact Subtype.ext (by show v ^ n = 1; exact h)
    · right; exact Subtype.ext (by show v ^ n = -1; exact h)
  have h1 := trdeg_le_of_gens u v (∅ : Set (E3 u v)) (iK_alg u v _)
    (alg_of_pow_eq _ m hm hu') (alg_of_pow_eq _ n hn hv')
  simpa using h1

end

end Erdos634.Draft.Wk37L19A

#print axioms Erdos634.Draft.Wk37L19A.trdeg_le_two
#print axioms Erdos634.Draft.Wk37L19A.trdeg_le_one_of_rel
#print axioms Erdos634.Draft.Wk37L19A.trdeg_le_one_of_rel'
#print axioms Erdos634.Draft.Wk37L19A.trdeg_le_zero_of_roots
