import Mathlib
import Erdos634.Draft.Wk68A
import Erdos634.Draft.Wk38L6

/-!
# Wk68B: rational Lemma 6, frame parallelograms into rational trapezoids (item 15b, atom R2, part 1)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich, DCG 19 (1998) 411-425, Lemma 6 (the proof of `Wk38L6.core2`, `thin4` re-run with rational data); DCG 48 (2012) p. 334-335 (rationality).

* `isRatTrap_mk`: the frame trapezoid with long base `qb u0`, leg `ql u0`, angle `theta in {g, d}`, `cos theta = rc` rational, `qb - 2 ql rc > 0`, is an `IsRatTrap`.
* `core2R`: a frame parallelogram with base `qL u0`, leg `ql u0` and `2 ql |rc| < qL` is TWO rational trapezoids.
* `thin4R`: with `ql |rc| < qL`, FOUR rational trapezoids.
Witnesses: `core2R_witness` (the `3 x 1` rectangle, `u0 = 1`), control `core2R_needs_long` (the hypothesis `2 ql |rc| < qL` is used: for `ql = 1`, `rc = 1`, `qL = 2` it fails, as `2 = 2`).
-/

namespace Erdos634.Draft.Wk68

open Erdos634.Geometry Erdos634.Draft.Wk38
open scoped RealInnerProductSpace

theorem isRatTrap_mk {u0 g d θ : ℝ} {rc qb ql : ℚ} (hθ : θ = g ∨ θ = d) (hcos : Real.cos θ = rc) (hsin : 0 < Real.sin θ)
    (hu0 : 0 < u0) {O u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    (hql : 0 < ql) (hqb : 0 < qb) (hqt : 0 < qb - 2 * ql * rc) :
    IsRatTrap u0 g d (frImg O u v (trapCoords (cotR θ) ((qb : ℝ) * u0) ((ql : ℝ) * u0 * Real.sin θ))) := by
  refine ⟨θ, O, u, v, qb, ql, hθ, hu, hv, huv, ?_, ?_, ?_, rfl⟩
  · have : (0 : ℝ) < ql := by exact_mod_cast hql
    positivity
  · have : (0 : ℝ) < qb := by exact_mod_cast hqb
    positivity
  · have e : (qb : ℝ) * u0 - 2 * ((ql : ℝ) * u0 * Real.sin θ) * cotR θ = ((qb - 2 * ql * rc : ℚ) : ℝ) * u0 := by
      unfold cotR
      push_cast
      rw [← hcos]
      field_simp
    rw [e]
    have : (0 : ℝ) < ((qb - 2 * ql * rc : ℚ) : ℝ) := by exact_mod_cast hqt
    positivity

theorem frame_hc {u0 θ : ℝ} {rc ql : ℚ} (hcos : Real.cos θ = rc) (hsin : 0 < Real.sin θ) :
    (ql : ℝ) * u0 * Real.sin θ * cotR θ = (ql : ℝ) * u0 * rc := by
  unfold cotR
  rw [hcos]
  field_simp

/-- Core case, rational: a frame parallelogram with base `qL u0`, leg `ql u0`, `2 ql |rc| < qL`, is two rational trapezoids. -/
theorem core2R {γ δ u0 θ : ℝ} {rc qL ql : ℚ} (hθ : θ = γ ∨ θ = δ) (hcos : Real.cos θ = rc) (hsin : 0 < Real.sin θ)
    (hu0 : 0 < u0) {O u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    (hql : 0 < ql) (hlong : 2 * ql * |rc| < qL) :
    TrapDecR u0 γ δ (frImg O u v (paraCoords (cotR θ) ((qL : ℝ) * u0) ((ql : ℝ) * u0 * Real.sin θ))) 2 := by
  have hqlR : (0 : ℝ) < ql := by exact_mod_cast hql
  have hc : cotR θ = cotR γ ∨ cotR θ = cotR δ := by
    rcases hθ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  set c := cotR θ with hcdef
  set L : ℝ := (qL : ℝ) * u0 with hL
  set h : ℝ := (ql : ℝ) * u0 * Real.sin θ with hhdef
  have hh : 0 < h := by positivity
  have hhc : h * c = (ql : ℝ) * u0 * rc := frame_hc hcos hsin
  have hlongR : 2 * h * |c| < L := by
    have habs : |c| = |(rc : ℝ)| / Real.sin θ := by
      rw [hcdef]; unfold cotR; rw [abs_div, abs_of_pos hsin, hcos]
    have : 2 * h * |c| = 2 * ((ql : ℝ) * u0) * |(rc : ℝ)| := by
      rw [habs, hhdef]; field_simp
    rw [this, hL]
    have h2 : (2 * (ql : ℝ) * |(rc : ℝ)|) < qL := by exact_mod_cast hlong
    nlinarith
  have hb : |h * c| < L / 2 := by
    rw [abs_mul, abs_of_pos hh]; linarith
  obtain ⟨hb1, hb2⟩ := abs_lt.mp hb
  obtain ⟨b', hb'⟩ : ∃ b' : ℝ, b' = L / 2 + h * c := ⟨_, rfl⟩
  obtain ⟨O', hO'⟩ : ∃ O' : Plane, O' = O + (L + h * c) • u + h • v := ⟨_, rfl⟩
  have hunion : frImg O u v (trapCoords c b' h) ∪ frImg O' (-u) (-v) (trapCoords c b' h)
      = frImg O u v (paraCoords c L h) := by
    ext z
    constructor
    · rintro (⟨q, ⟨q1, q2, q3, q4⟩, rfl⟩ | ⟨q, ⟨q1, q2, q3, q4⟩, rfl⟩)
      · refine ⟨q, ⟨q1, q2, q3, ?_⟩, rfl⟩
        have := key_ineq q1 q2 hb
        rw [hb'] at q4
        nlinarith
      · refine ⟨(L + h * c - q.1, h - q.2), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · simp only; linarith
        · simp only; linarith
        · simp only
          have := key_ineq q1 q2 hb
          rw [hb'] at q4
          nlinarith
        · simp only; nlinarith
        · simp only [hO']; module
    · rintro ⟨q, ⟨q1, q2, q3, q4⟩, rfl⟩
      by_cases hx : q.1 + q.2 * c ≤ b'
      · left
        exact ⟨q, ⟨q1, q2, q3, by linarith⟩, rfl⟩
      · right
        push_neg at hx
        refine ⟨(L + h * c - q.1, h - q.2), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · simp only; linarith
        · simp only; linarith
        · simp only; nlinarith
        · rw [hb'] at hx; simp only; nlinarith
        · simp only [hO']; module
  have hm : u + c • v ≠ 0 := by
    intro h0
    have : ⟪u, u + c • v⟫ = 0 := by rw [h0]; simp
    simp only [inner_add_right, inner_smul_right, huv, real_inner_self_eq_norm_sq, hu] at this
    norm_num at this
  have hdisj : Disjoint (interior (frImg O u v (trapCoords c b' h)))
      (interior (frImg O' (-u) (-v) (trapCoords c b' h))) := by
    refine disjoint_interior_of_halfplanes (m := u + c • v) (r := ⟪u + c • v, O⟫ + b') hm ?_ ?_
    · rintro z ⟨q, ⟨q1, q2, q3, q4⟩, rfl⟩
      show ⟪u + c • v, O + q.1 • u + q.2 • v⟫ ≤ _
      rw [inner_frame hu hv huv]
      nlinarith
    · rintro z ⟨q, ⟨q1, q2, q3, q4⟩, rfl⟩
      have hz : O' + q.1 • (-u) + q.2 • (-v) = O + (L + h * c - q.1) • u + (h - q.2) • v := by
        simp only [hO']; module
      show _ ≤ ⟪u + c • v, O' + q.1 • (-u) + q.2 • (-v)⟫
      rw [hz, inner_frame hu hv huv]
      rw [hb'] at q4 ⊢
      nlinarith
  -- rational data of the two pieces
  set qb : ℚ := qL / 2 + ql * rc with hqb
  have hbq : b' = (qb : ℝ) * u0 := by
    rw [hb', hL, hhc, hqb]; push_cast; ring
  have hqbpos : 0 < qb := by
    have h2 : (2 * (ql : ℝ) * |(rc : ℝ)|) < qL := by exact_mod_cast hlong
    have : -(|(rc : ℝ)|) ≤ rc := neg_abs_le _
    have h3 : (0 : ℝ) < qb := by
      rw [hqb]; push_cast; nlinarith [mul_nonneg hqlR.le (sub_nonneg.mpr this)]
    exact_mod_cast h3
  have hqtpos : 0 < qb - 2 * ql * rc := by
    have h2 : (2 * (ql : ℝ) * |(rc : ℝ)|) < qL := by exact_mod_cast hlong
    have : (rc : ℝ) ≤ |(rc : ℝ)| := le_abs_self _
    have h3 : (0 : ℝ) < qb - 2 * ql * rc := by
      rw [hqb]; push_cast; nlinarith [mul_nonneg hqlR.le (sub_nonneg.mpr this)]
    exact_mod_cast h3
  have hLt : IsRatTrap u0 γ δ (frImg O u v (trapCoords c b' h)) := by
    rw [hbq]
    exact isRatTrap_mk hθ hcos hsin hu0 hu hv huv hql hqbpos hqtpos
  have hRt : IsRatTrap u0 γ δ (frImg O' (-u) (-v) (trapCoords c b' h)) := by
    rw [hbq]
    exact isRatTrap_mk hθ hcos hsin hu0 (by simpa using hu) (by simpa using hv) (by simpa using huv) hql hqbpos hqtpos
  refine ⟨{frImg O u v (trapCoords c b' h), frImg O' (-u) (-v) (trapCoords c b' h)}, Finset.card_le_two, ?_, ?_, ?_⟩
  · intro T hT
    rcases Finset.mem_insert.mp hT with rfl | hT
    · exact hLt
    · rw [Finset.mem_singleton.mp hT]; exact hRt
  · rw [Finset.coe_insert, Finset.coe_singleton, Set.sUnion_insert, Set.sUnion_singleton]
    exact hunion
  · intro T hT T' hT' hne
    rcases Finset.mem_insert.mp hT with rfl | hT <;> rcases Finset.mem_insert.mp hT' with rfl | hT'
    · exact absurd rfl hne
    · rw [Finset.mem_singleton.mp hT']; exact hdisj
    · rw [Finset.mem_singleton.mp hT]; exact hdisj.symm
    · rw [Finset.mem_singleton.mp hT, Finset.mem_singleton.mp hT'] at hne; exact absurd rfl hne

/-- gluing across a separating line for rational decompositions -/
theorem TrapDecR.union {u0 γ δ : ℝ} {S₁ S₂ : Set Plane} {n₁ n₂ : ℕ}
    (h₁ : TrapDecR u0 γ δ S₁ n₁) (h₂ : TrapDecR u0 γ δ S₂ n₂) {m : Plane} (hm : m ≠ 0) {r : ℝ}
    (hS₁ : S₁ ⊆ {z | ⟪m, z⟫ ≤ r}) (hS₂ : S₂ ⊆ {z | r ≤ ⟪m, z⟫}) :
    TrapDecR u0 γ δ (S₁ ∪ S₂) (n₁ + n₂) :=
  h₁.union' h₂ (disjoint_interior_of_halfplanes hm hS₁ hS₂)

/-- Thin case, rational: `ql |rc| < qL` gives four rational trapezoids. -/
theorem thin4R {γ δ u0 θ : ℝ} {rc qL ql : ℚ} (hθ : θ = γ ∨ θ = δ) (hcos : Real.cos θ = rc) (hsin : 0 < Real.sin θ)
    (hu0 : 0 < u0) {O u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    (hql : 0 < ql) (hthin : ql * |rc| < qL) :
    TrapDecR u0 γ δ (frImg O u v (paraCoords (cotR θ) ((qL : ℝ) * u0) ((ql : ℝ) * u0 * Real.sin θ))) 4 := by
  have hqlR : (0 : ℝ) < ql := by exact_mod_cast hql
  set c := cotR θ with hcdef
  set L : ℝ := (qL : ℝ) * u0 with hL
  set h : ℝ := (ql : ℝ) * u0 * Real.sin θ with hhdef
  have hh : 0 < h := by positivity
  have hhc : h * c = (ql : ℝ) * u0 * rc := frame_hc hcos hsin
  have hql2 : 0 < ql / 2 := by positivity
  have hlong : 2 * (ql / 2) * |rc| < qL := by linarith
  have hh2 : h / 2 = ((ql / 2 : ℚ) : ℝ) * u0 * Real.sin θ := by
    rw [hhdef]; push_cast; ring
  obtain ⟨O₂, hO₂⟩ : ∃ O₂ : Plane, O₂ = O + (c * (h / 2)) • u + (h / 2) • v := ⟨_, rfl⟩
  have d₁ := core2R (O := O) hθ hcos hsin hu0 hu hv huv hql2 hlong
  have d₂ := core2R (O := O₂) hθ hcos hsin hu0 hu hv huv hql2 hlong
  rw [← hh2, ← hcdef, ← hL] at d₁ d₂
  have hunion : frImg O u v (paraCoords c L (h / 2)) ∪ frImg O₂ u v (paraCoords c L (h / 2))
      = frImg O u v (paraCoords c L h) := by
    ext z
    constructor
    · rintro (⟨q, ⟨q1, q2, q3, q4⟩, rfl⟩ | ⟨q, ⟨q1, q2, q3, q4⟩, rfl⟩)
      · exact ⟨q, ⟨q1, by linarith, q3, q4⟩, rfl⟩
      · refine ⟨(q.1 + c * (h / 2), q.2 + h / 2), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · simp only; linarith
        · simp only; linarith
        · simp only; nlinarith
        · simp only; nlinarith
        · simp only [hO₂]; module
    · rintro ⟨q, ⟨q1, q2, q3, q4⟩, rfl⟩
      by_cases hx : q.2 ≤ h / 2
      · left
        exact ⟨q, ⟨q1, hx, q3, q4⟩, rfl⟩
      · right
        push_neg at hx
        refine ⟨(q.1 - c * (h / 2), q.2 - h / 2), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
        · simp only; linarith
        · simp only; linarith
        · simp only; nlinarith
        · simp only; nlinarith
        · simp only [hO₂]; module
  have hv0 : v ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hv; exact zero_ne_one hv
  have s₁ : frImg O u v (paraCoords c L (h / 2)) ⊆ {z | ⟪v, z⟫ ≤ ⟪v, O⟫ + h / 2} := by
    rintro z ⟨q, ⟨q1, q2, q3, q4⟩, rfl⟩
    show ⟪v, O + q.1 • u + q.2 • v⟫ ≤ _
    rw [inner_frame_v hu hv huv]; linarith
  have s₂ : frImg O₂ u v (paraCoords c L (h / 2)) ⊆ {z | ⟪v, O⟫ + h / 2 ≤ ⟪v, z⟫} := by
    rintro z ⟨q, ⟨q1, q2, q3, q4⟩, rfl⟩
    have hz : O₂ + q.1 • u + q.2 • v = O + (c * (h / 2) + q.1) • u + (h / 2 + q.2) • v := by
      simp only [hO₂]; module
    show _ ≤ ⟪v, O₂ + q.1 • u + q.2 • v⟫
    rw [hz, inner_frame_v hu hv huv]; linarith
  have := d₁.union d₂ hv0 s₁ s₂
  rw [hunion] at this
  exact this

/-! ### witness and control -/

/-- witness: the `3 x 1` rectangle (`theta = pi/2`, `rc = 0`) is two rational trapezoids -/
theorem core2R_witness :
    TrapDecR 1 (Real.pi / 2) (Real.pi / 2)
      (frImg (0 : Plane) (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
        (paraCoords (cotR (Real.pi / 2)) (((3 : ℚ) : ℝ) * 1) (((1 : ℚ) : ℝ) * 1 * Real.sin (Real.pi / 2)))) 2 := by
  refine core2R (rc := 0) (qL := 3) (ql := 1) (Or.inl rfl) (by simp) (by simp) one_pos (by simp) (by simp) ?_ one_pos (by norm_num)
  simp [EuclideanSpace.inner_single_left]

/-- control: the strict inequality `2 ql |rc| < qL` is the hypothesis of the core case (it fails for `ql = 1, rc = 1, qL = 2`) -/
theorem core2R_needs_long : ¬ (2 * (1 : ℚ) * |(1 : ℚ)| < 2) := by norm_num

end Erdos634.Draft.Wk68
