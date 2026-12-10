import Erdos634.Dissection

/-!
# Wk38Trap: symmetric trapezoids with angles `γ, δ`, decompositions into them (foundation for DCG 19 Lemma 6-8, Prop 1, Thm 3)

NOTE / UNAUDITED.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, Discrete Comput. Geom. 19 (1998) 411-425
(the print's convention: "trapezoid" = symmetric trapezoid with angles `γ`, `δ`, `γ + δ = π`).

Definitions (new; `novelty_check.sh` found no corpus form):
* `cotR θ = cos θ / sin θ`.
* `trapCoords c b h`: the frame region `{0 ≤ y ≤ h, y c ≤ x ≤ b - y c}`; its two legs have slopes `±c`, so the base angle is `arccot c`.
* `frImg O u v R`: the image of a frame region under `(x, y) ↦ O + x u + y v` (`u, v` orthonormal; both orientations allowed, so reflections are allowed).
* `IsSymTrap γ δ S`: `S` is a congruent copy (reflection allowed) of a `trapCoords c b h` with `c = cot γ` or `c = cot δ`
  (so either pair of base angles may be `γ`), `h > 0`, `b > 0` and top base `b - 2 h c > 0`.
* `TrapDec γ δ S n`: `S` is the union of at most `n` pairwise distinct `IsSymTrap` sets with pairwise disjoint interiors
  ("decomposed into at most `n` trapezoids", nonoverlapping = disjoint interiors, the corpus convention).
* `TrapDec.union`: gluing across a separating line.
-/

namespace Erdos634.Draft.Wk38

open Erdos634.Geometry
open scoped RealInnerProductSpace

/-- `cot θ` as `cos θ / sin θ`. -/
noncomputable def cotR (θ : ℝ) : ℝ := Real.cos θ / Real.sin θ

/-- The frame region of a trapezoid with base angle `arccot c`, bottom base `b`, height `h`. -/
def trapCoords (c b h : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ h ∧ q.2 * c ≤ q.1 ∧ q.1 ≤ b - q.2 * c}

/-- The frame region of a parallelogram with slanted sides of slope `c`, base `L`, height `h`. -/
def paraCoords (c L h : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ h ∧ q.2 * c ≤ q.1 ∧ q.1 ≤ L + q.2 * c}

/-- Image of a frame region under `(x, y) ↦ O + x u + y v`. -/
def frImg (O u v : Plane) (R : Set (ℝ × ℝ)) : Set Plane :=
  {z | ∃ q ∈ R, z = O + q.1 • u + q.2 • v}

/-- A symmetric (isosceles) trapezoid with angles `γ` and `δ`: a congruent copy (reflections allowed) of
`trapCoords c b h` with `c = cot γ` or `c = cot δ`, positive height and positive bottom and top bases. -/
def IsSymTrap (γ δ : ℝ) (S : Set Plane) : Prop :=
  ∃ (O u v : Plane) (b h c : ℝ), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧
    (c = cotR γ ∨ c = cotR δ) ∧ 0 < h ∧ 0 < b ∧ 0 < b - 2 * h * c ∧ S = frImg O u v (trapCoords c b h)

/-- `S` is decomposed into at most `n` symmetric trapezoids with angles `γ, δ` with pairwise disjoint interiors. -/
def TrapDec (γ δ : ℝ) (S : Set Plane) (n : ℕ) : Prop :=
  ∃ F : Finset (Set Plane), F.card ≤ n ∧ (∀ T ∈ F, IsSymTrap γ δ T) ∧ ⋃₀ (F : Set (Set Plane)) = S ∧
    ∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → Disjoint (interior T) (interior T')

/-! ### Half-planes and interiors -/

theorem interior_subset_lt {S : Set Plane} {m : Plane} (hm : m ≠ 0) {r : ℝ}
    (hS : S ⊆ {z | ⟪m, z⟫ ≤ r}) : interior S ⊆ {z | ⟪m, z⟫ < r} := by
  intro z hz
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hz
  obtain ⟨ε, hε, hball⟩ := hz
  have hn : 0 < ‖m‖ := norm_pos_iff.mpr hm
  set w : Plane := z + (ε / (2 * ‖m‖)) • m with hw
  have hdist : dist w z < ε := by
    rw [dist_eq_norm, hw, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
    linarith
  have hwS : w ∈ S := hball hdist
  have hle : ⟪m, w⟫ ≤ r := hS hwS
  have hinner : ⟪m, w⟫ = ⟪m, z⟫ + ε * ‖m‖ / 2 := by
    rw [hw, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  show ⟪m, z⟫ < r
  have : 0 < ε * ‖m‖ / 2 := by positivity
  linarith

theorem disjoint_interior_of_halfplanes {S T : Set Plane} {m : Plane} (hm : m ≠ 0) {r : ℝ}
    (hS : S ⊆ {z | ⟪m, z⟫ ≤ r}) (hT : T ⊆ {z | r ≤ ⟪m, z⟫}) :
    Disjoint (interior S) (interior T) := by
  have h1 := interior_subset_lt hm hS
  have hT' : T ⊆ {z | ⟪-m, z⟫ ≤ -r} := by
    intro z hz
    have := hT hz
    simp only [Set.mem_setOf_eq, inner_neg_left] at this ⊢
    linarith
  have h2 := interior_subset_lt (neg_ne_zero.mpr hm) hT'
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have a := h1 hz1
  have b := h2 hz2
  simp only [Set.mem_setOf_eq, inner_neg_left] at a b
  linarith

/-! ### Gluing -/

theorem TrapDec.union {γ δ : ℝ} {S₁ S₂ : Set Plane} {n₁ n₂ : ℕ}
    (h₁ : TrapDec γ δ S₁ n₁) (h₂ : TrapDec γ δ S₂ n₂) {m : Plane} (hm : m ≠ 0) {r : ℝ}
    (hS₁ : S₁ ⊆ {z | ⟪m, z⟫ ≤ r}) (hS₂ : S₂ ⊆ {z | r ≤ ⟪m, z⟫}) :
    TrapDec γ δ (S₁ ∪ S₂) (n₁ + n₂) := by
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
    rcases Finset.mem_union.mp hT with h | h <;> rcases Finset.mem_union.mp hT' with h' | h'
    · exact d₁ T h T' h' hne
    · exact disjoint_interior_of_halfplanes hm ((sub₁ T h).trans hS₁) ((sub₂ T' h').trans hS₂)
    · exact (disjoint_interior_of_halfplanes hm ((sub₁ T' h').trans hS₁) ((sub₂ T h).trans hS₂)).symm
    · exact d₂ T h T' h' hne

/-! ### Non-vacuity and negative control -/

/-- Negative control: the empty set is not a symmetric trapezoid. -/
theorem not_isSymTrap_empty (γ δ : ℝ) : ¬ IsSymTrap γ δ (∅ : Set Plane) := by
  rintro ⟨O, u, v, b, h, c, hu, hv, huv, hc, hh, hb, ht, hS⟩
  have : O ∈ frImg O u v (trapCoords c b h) :=
    ⟨(0, 0), by simp [trapCoords, hh.le, hb.le], by simp⟩
  rw [← hS] at this
  exact this

/-- Witness: the unit square is a symmetric trapezoid with angles `π/2, π/2` (`c = 0`). -/
theorem isSymTrap_square :
    IsSymTrap (Real.pi / 2) (Real.pi / 2)
      (frImg (0 : Plane) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) (trapCoords 0 1 1)) := by
  refine ⟨0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, 1, 1, 0, by simp, by simp, ?_, ?_,
    one_pos, one_pos, by norm_num, rfl⟩
  · simp [EuclideanSpace.inner_single_left]
  · left; simp [cotR]

end Erdos634.Draft.Wk38
