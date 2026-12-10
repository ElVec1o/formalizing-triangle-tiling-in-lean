import Mathlib
import Erdos634.Draft.Wk38Trap
import Erdos634.Draft.Wk48A

/-!
# Wk68A: rational symmetric trapezoids and rational trapezoid decompositions (item 15b, atom R0)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 334-335: "A can be decomposed into finitely many nonoverlapping rational symmetric trapezoids of angles
delta and pi - delta"; DCG 19 (1998) 411-425, Lemmas 6-8).

PRINTED.  A polygon is *rational* when its sides are pairwise commensurable (p. 332); the trapezoids of the decomposition of Theorem 2.1 (iii) existence are rational: all sides are
rational multiples of one length `u0`.  Only LENGTHS matter for the consumer (`Lemma 2.2` (iii) of Discrete Math. 140 needs the base `W` and the leg `D` of the isosceles trapezoid
rational in the triangle units; positions and directions are irrelevant).

LEAN.
* `IsRatTrap u0 g d S`: `S` is `frImg O u v (trapCoords (cot th) (qb u0) (ql u0 sin th))` with `th in {g, d}`, `qb, ql` RATIONAL (so: long base `qb u0`, leg `ql u0`, top `(qb - 2 ql cos th) u0`),
  positivity of height, base, top (i.e. an `IsSymTrap g d` whose base and leg are in `Q u0`).
* `TrapDecR u0 g d S n`: `TrapDec` with every piece an `IsRatTrap` (`TrapDecR.toTrapDec`, `.empty`, `.mono`, `.single`, `.union'` for pieces with disjoint interiors).
* Witness `isRatTrap_square`, negative control `not_isRatTrap_zero` (`u0 = 0` gives no trapezoid).
-/

namespace Erdos634.Draft.Wk68

open Erdos634.Geometry Erdos634.Draft.Wk38
open scoped RealInnerProductSpace

/-- a symmetric trapezoid with angles `g, d` whose long base and leg are rational multiples of `u0` -/
def IsRatTrap (u0 g d : ℝ) (S : Set Plane) : Prop :=
  ∃ (θ : ℝ) (O u v : Plane) (qb ql : ℚ), (θ = g ∨ θ = d) ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
    0 < (ql : ℝ) * u0 * Real.sin θ ∧ 0 < (qb : ℝ) * u0 ∧
    0 < (qb : ℝ) * u0 - 2 * ((ql : ℝ) * u0 * Real.sin θ) * cotR θ ∧
    S = frImg O u v (trapCoords (cotR θ) ((qb : ℝ) * u0) ((ql : ℝ) * u0 * Real.sin θ))

theorem IsRatTrap.toSym {u0 g d : ℝ} {S : Set Plane} (h : IsRatTrap u0 g d S) : IsSymTrap g d S := by
  obtain ⟨θ, O, u, v, qb, ql, hθ, hu, hv, huv, hh, hb, ht, hS⟩ := h
  exact ⟨O, u, v, (qb : ℝ) * u0, (ql : ℝ) * u0 * Real.sin θ, cotR θ, hu, hv, huv, by
    rcases hθ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl, hh, hb, ht, hS⟩

/-- `S` is decomposed into at most `n` rational symmetric trapezoids with disjoint interiors -/
def TrapDecR (u0 g d : ℝ) (S : Set Plane) (n : ℕ) : Prop :=
  ∃ F : Finset (Set Plane), F.card ≤ n ∧ (∀ T ∈ F, IsRatTrap u0 g d T) ∧ ⋃₀ (F : Set (Set Plane)) = S ∧
    ∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → Disjoint (interior T) (interior T')

theorem TrapDecR.toTrapDec {u0 g d : ℝ} {S : Set Plane} {n : ℕ} (h : TrapDecR u0 g d S n) : TrapDec g d S n := by
  obtain ⟨F, c, t, u, dj⟩ := h
  exact ⟨F, c, fun T hT => (t T hT).toSym, u, dj⟩

theorem TrapDecR.empty (u0 g d : ℝ) : TrapDecR u0 g d (∅ : Set Plane) 0 :=
  ⟨∅, by simp, by simp, by simp, by simp⟩

theorem TrapDecR.mono {u0 g d : ℝ} {S : Set Plane} {n n' : ℕ} (h : TrapDecR u0 g d S n) (hn : n ≤ n') :
    TrapDecR u0 g d S n' := by
  obtain ⟨F, c, t, u, dj⟩ := h
  exact ⟨F, c.trans hn, t, u, dj⟩

theorem TrapDecR.single {u0 g d : ℝ} {S : Set Plane} (h : IsRatTrap u0 g d S) : TrapDecR u0 g d S 1 := by
  refine ⟨{S}, by simp, ?_, by simp, ?_⟩
  · intro T hT
    rw [Finset.mem_singleton] at hT
    rw [hT]; exact h
  · intro T hT T' hT' hne
    rw [Finset.mem_singleton] at hT hT'
    exact absurd (hT.trans hT'.symm) hne

/-- gluing: decompositions of `S₁`, `S₂` with disjoint interiors give a decomposition of `S₁ ∪ S₂` -/
theorem TrapDecR.union' {u0 g d : ℝ} {S₁ S₂ : Set Plane} {n₁ n₂ : ℕ}
    (h₁ : TrapDecR u0 g d S₁ n₁) (h₂ : TrapDecR u0 g d S₂ n₂) (hd : Disjoint (interior S₁) (interior S₂)) :
    TrapDecR u0 g d (S₁ ∪ S₂) (n₁ + n₂) := by
  classical
  obtain ⟨F₁, c₁, t₁, u₁, d₁⟩ := h₁
  obtain ⟨F₂, c₂, t₂, u₂, d₂⟩ := h₂
  have sub₁ : ∀ T ∈ F₁, T ⊆ S₁ := fun T hT => u₁ ▸ Set.subset_sUnion_of_mem (by exact_mod_cast hT)
  have sub₂ : ∀ T ∈ F₂, T ⊆ S₂ := fun T hT => u₂ ▸ Set.subset_sUnion_of_mem (by exact_mod_cast hT)
  refine ⟨F₁ ∪ F₂, (Finset.card_union_le _ _).trans (Nat.add_le_add c₁ c₂), ?_, ?_, ?_⟩
  · intro T hT
    rcases Finset.mem_union.mp hT with h | h
    · exact t₁ T h
    · exact t₂ T h
  · push_cast
    rw [Set.sUnion_union, u₁, u₂]
  · intro T hT T' hT' hne
    have cross : ∀ A ∈ F₁, ∀ B ∈ F₂, Disjoint (interior A) (interior B) := fun A hA B hB =>
      hd.mono (interior_mono (sub₁ A hA)) (interior_mono (sub₂ B hB))
    rcases Finset.mem_union.mp hT with h | h <;> rcases Finset.mem_union.mp hT' with h' | h'
    · exact d₁ T h T' h' hne
    · exact cross T h T' h'
    · exact (cross T' h' T h).symm
    · exact d₂ T h T' h' hne

/-! ### witness and control -/

/-- witness: the unit square is a rational trapezoid for `g = d = pi/2`, `u0 = 1` -/
theorem isRatTrap_square :
    IsRatTrap 1 (Real.pi / 2) (Real.pi / 2)
      (frImg (0 : Plane) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (trapCoords 0 1 1)) := by
  refine ⟨Real.pi / 2, 0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, 1, 1, Or.inl rfl, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
  · simp [EuclideanSpace.inner_single_left]
  · simp
  · simp
  · simp [cotR]
  · simp [cotR]

theorem isRatTrap_square_dec :
    TrapDecR 1 (Real.pi / 2) (Real.pi / 2)
      (frImg (0 : Plane) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (trapCoords 0 1 1)) 1 :=
  TrapDecR.single isRatTrap_square

/-- negative control: with `u0 = 0` there is no rational trapezoid (the unit is part of the data) -/
theorem not_isRatTrap_zero (g d : ℝ) (S : Set Plane) : ¬ IsRatTrap 0 g d S := by
  rintro ⟨θ, O, u, v, qb, ql, hθ, hu, hv, huv, hh, hb, ht, hS⟩
  simp at hb

end Erdos634.Draft.Wk68
