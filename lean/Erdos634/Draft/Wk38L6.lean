import Erdos634.Draft.Wk38Trap

/-!
# Wk38L6: Laczkovich DCG 19 (1998), Lemma 6 (parallelogram into at most four trapezoids)

NOTE / UNAUDITED.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, Discrete Comput. Geom. 19 (1998), p. 415.

**Printed** (Lemma 6): "Every parallelogram with angles `γ` and `δ` can be decomposed into at most four trapezoids." (`γ, δ` fixed positive,
`γ ≠ π/2`, `γ + δ = π`; "trapezoid" = symmetric trapezoid with angles `γ, δ`.)

**Lean** (`lemma6`): for `0 < γ`, `0 < δ`, `γ + δ = π`, a parallelogram `paraSet A e₁ e₂` with `e₁, e₂ ≠ 0` and angle `∠(e₁, e₂) ∈ {γ, δ}`,
`TrapDec γ δ (paraSet A e₁ e₂) 4`.  The print's hypothesis `γ ≠ π/2` is not needed (rectangles are `c = 0` trapezoids), so this is the print's statement
plus the case `γ = π/2`.  Proof: the print's proof; the frame algebra of the core case (`core2`: longer side `≥ 2 ×` the shorter, centre cut gives two congruent
trapezoids) and the thin case (`thin4`: cut the parallelogram in two parallelograms along the line `y = h/2`, then `core2` twice).
-/

namespace Erdos634.Draft.Wk38

open Erdos634.Geometry
open scoped RealInnerProductSpace

theorem inner_frame {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (c x y : ℝ) (O : Plane) :
    ⟪u + c • v, O + x • u + y • v⟫ = ⟪u + c • v, O⟫ + x + c * y := by
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  simp only [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, huu, hvv, huv, hvu]
  simp
  ring

theorem inner_frame_v {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (x y : ℝ) (O : Plane) :
    ⟪v, O + x • u + y • v⟫ = ⟪v, O⟫ + y := by
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  simp only [inner_add_right, inner_smul_right, hvv, hvu]
  ring

theorem key_ineq {c L h y : ℝ} (hy0 : 0 ≤ y) (hyh : y ≤ h) (hb : |h * c| < L / 2) :
    c * (h - 2 * y) ≤ L / 2 := by
  obtain ⟨hb1, hb2⟩ := abs_lt.mp hb
  rcases le_total 0 c with hc | hc
  · nlinarith [mul_nonneg hy0 hc]
  · nlinarith [mul_nonneg (sub_nonneg.2 hyh) (neg_nonneg.2 hc)]

/-- Core case: a frame parallelogram whose base is `> 2 h |c|` is two congruent trapezoids. -/
theorem core2 {γ δ : ℝ} {O u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    {c L h : ℝ} (hc : c = cotR γ ∨ c = cotR δ) (hh : 0 < h) (hlong : 2 * h * |c| < L) :
    TrapDec γ δ (frImg O u v (paraCoords c L h)) 2 := by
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
  have hLt : IsSymTrap γ δ (frImg O u v (trapCoords c b' h)) :=
    ⟨O, u, v, b', h, c, hu, hv, huv, hc, hh, by rw [hb']; linarith, by rw [hb']; linarith, rfl⟩
  have hRt : IsSymTrap γ δ (frImg O' (-u) (-v) (trapCoords c b' h)) :=
    ⟨O', -u, -v, b', h, c, by simpa using hu, by simpa using hv, by simpa using huv, hc, hh,
      by rw [hb']; linarith, by rw [hb']; linarith, rfl⟩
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

/-- Thin case: a frame parallelogram with `h |c| < L` is at most four trapezoids. -/
theorem thin4 {γ δ : ℝ} {O u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    {c L h : ℝ} (hc : c = cotR γ ∨ c = cotR δ) (hh : 0 < h) (hthin : h * |c| < L) :
    TrapDec γ δ (frImg O u v (paraCoords c L h)) 4 := by
  obtain ⟨O₂, hO₂⟩ : ∃ O₂ : Plane, O₂ = O + (c * (h / 2)) • u + (h / 2) • v := ⟨_, rfl⟩
  have hh2 : 0 < h / 2 := by positivity
  have hlong : 2 * (h / 2) * |c| < L := by linarith
  have d₁ := core2 (O := O) hu hv huv hc hh2 hlong
  have d₂ := core2 (O := O₂) hu hv huv hc hh2 hlong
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

/-- The parallelogram `{A + s e₁ + t e₂ : s, t ∈ [0,1]}`. -/
def paraSet (A e₁ e₂ : Plane) : Set Plane :=
  {z | ∃ s t : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ z = A + s • e₁ + t • e₂}

theorem paraSet_swap (A e₁ e₂ : Plane) : paraSet A e₁ e₂ = paraSet A e₂ e₁ := by
  ext z
  constructor
  · rintro ⟨s, t, a, b, c, d, rfl⟩
    exact ⟨t, s, c, d, a, b, by rw [add_assoc, add_assoc, add_comm (s • e₁)]⟩
  · rintro ⟨s, t, a, b, c, d, rfl⟩
    exact ⟨t, s, c, d, a, b, by rw [add_assoc, add_assoc, add_comm (s • e₂)]⟩

/-- Orthonormal frame adapted to a parallelogram. -/
theorem frame_of {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hsum : γ + δ = Real.pi) {A e₁ e₂ : Plane}
    (h1 : e₁ ≠ 0) (h2 : e₂ ≠ 0)
    (hang : InnerProductGeometry.angle e₁ e₂ = γ ∨ InnerProductGeometry.angle e₁ e₂ = δ) :
    ∃ (u v : Plane) (c h : ℝ), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧ (c = cotR γ ∨ c = cotR δ) ∧ 0 < h ∧
      h * |c| < ‖e₂‖ ∧ paraSet A e₁ e₂ = frImg A u v (paraCoords c ‖e₁‖ h) := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = InnerProductGeometry.angle e₁ e₂ := ⟨_, rfl⟩
  have hθ' : θ = γ ∨ θ = δ := by rw [hθ]; exact hang
  have hsin : 0 < Real.sin θ := by
    rcases hθ' with h | h <;> rw [h] <;> apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
  have hsc := Real.sin_sq_add_cos_sq θ
  have hcos1 : |Real.cos θ| < 1 := by
    apply abs_lt.mpr
    constructor <;> nlinarith
  have hL : 0 < ‖e₁‖ := norm_pos_iff.mpr h1
  have hn : 0 < ‖e₂‖ := norm_pos_iff.mpr h2
  obtain ⟨L, hLd⟩ : ∃ L, L = ‖e₁‖ := ⟨_, rfl⟩
  obtain ⟨n, hnd⟩ : ∃ n, n = ‖e₂‖ := ⟨_, rfl⟩
  rw [← hLd] at hL ⊢
  rw [← hnd] at hn ⊢
  have hinner : ⟪e₁, e₂⟫ = Real.cos θ * (L * n) := by
    rw [hLd, hnd, hθ]; exact (InnerProductGeometry.cos_angle_mul_norm_mul_norm e₁ e₂).symm
  obtain ⟨p, hp⟩ : ∃ p, p = n * Real.cos θ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = n * Real.sin θ := ⟨_, rfl⟩
  have hqpos : 0 < q := by rw [hq]; positivity
  obtain ⟨u, hu⟩ : ∃ u : Plane, u = L⁻¹ • e₁ := ⟨_, rfl⟩
  have hunorm : ‖u‖ = 1 := by
    rw [hu, norm_smul, hLd, norm_inv, norm_norm]; field_simp
  have hue : ⟪u, e₂⟫ = p := by
    rw [hu, inner_smul_left, hinner, hp]; simp only [conj_trivial]; field_simp
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hunorm]; norm_num
  have hres : ‖e₂ - p • u‖ = q := by
    have hsq : ‖e₂ - p • u‖ ^ 2 = q ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, hue, norm_smul, hunorm, ← hnd, Real.norm_eq_abs, hq, hp]
      have this : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith
      have h3 : (|n * Real.cos θ| * 1) ^ 2 = (n * Real.cos θ) ^ 2 := by rw [mul_one, sq_abs]
      have h4 : n ^ 2 * Real.cos θ ^ 2 = n ^ 2 * (1 - Real.sin θ ^ 2) := by rw [this]
      nlinarith [h3, h4]
    exact (sq_eq_sq₀ (norm_nonneg _) hqpos.le).mp hsq
  obtain ⟨v, hv⟩ : ∃ v : Plane, v = q⁻¹ • (e₂ - p • u) := ⟨_, rfl⟩
  have hvnorm : ‖v‖ = 1 := by
    rw [hv, norm_smul, hres, norm_inv, Real.norm_eq_abs, abs_of_pos hqpos]; field_simp
  have huv : ⟪u, v⟫ = 0 := by
    rw [hv, inner_smul_right, inner_sub_right, inner_smul_right, hue, huu]; simp
  have he1 : e₁ = L • u := by
    rw [hu, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
  have he2 : e₂ = p • u + q • v := by
    rw [hv, smul_smul, mul_inv_cancel₀ hqpos.ne', one_smul]; abel
  have hqc : q * (Real.cos θ / Real.sin θ) = p := by rw [hq, hp]; field_simp
  refine ⟨u, v, Real.cos θ / Real.sin θ, q, hunorm, hvnorm, huv, ?_, hqpos, ?_, ?_⟩
  · rcases hθ' with h | h
    · left; rw [← h]; rfl
    · right; rw [← h]; rfl
  · rw [hq, abs_div, abs_of_pos hsin]
    have : n * Real.sin θ * (|Real.cos θ| / Real.sin θ) = n * |Real.cos θ| := by field_simp
    rw [this]
    nlinarith
  · ext z
    constructor
    · rintro ⟨s, t, hs0, hs1, ht0, ht1, rfl⟩
      refine ⟨(s * L + t * p, t * q), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only; positivity
      · simp only; nlinarith
      · simp only
        have : t * q * (Real.cos θ / Real.sin θ) = t * p := by rw [mul_assoc, hqc]
        rw [this]; nlinarith
      · simp only
        have : t * q * (Real.cos θ / Real.sin θ) = t * p := by rw [mul_assoc, hqc]
        rw [this]; nlinarith
      · rw [he1, he2]
        have : s • (L • u) + t • (p • u + q • v) = (s * L + t * p) • u + (t * q) • v := by module
        rw [add_assoc, add_assoc, this]
    · rintro ⟨⟨x, y⟩, ⟨q1, q2, q3, q4⟩, rfl⟩
      simp only at q1 q2 q3 q4 ⊢
      obtain ⟨t, htd⟩ : ∃ t : ℝ, t = y / q := ⟨_, rfl⟩
      have hyc : y * (Real.cos θ / Real.sin θ) = t * p := by
        rw [htd, hp, hq]; field_simp
      have htq : t * q = y := by rw [htd]; field_simp
      have ht0 : 0 ≤ t := by rw [htd]; exact div_nonneg q1 hqpos.le
      have ht1 : t ≤ 1 := by rw [htd]; exact (div_le_one hqpos).mpr q2
      obtain ⟨s, hsd⟩ : ∃ s : ℝ, s = (x - t * p) / L := ⟨_, rfl⟩
      have hsL : s * L = x - t * p := by rw [hsd]; field_simp
      have hs0 : 0 ≤ s := by rw [hsd]; apply div_nonneg _ hL.le; linarith
      have hs1 : s ≤ 1 := by
        rw [hsd, div_le_one hL]; linarith
      refine ⟨s, t, hs0, hs1, ht0, ht1, ?_⟩
      have key : s • (L • u) + t • (p • u + q • v) = x • u + y • v := by
        have e : s • (L • u) + t • (p • u + q • v) = (s * L + t * p) • u + (t * q) • v := by module
        have e2 : s * L + t * p = x := by rw [hsL]; ring
        rw [e, e2, htq]
      rw [he1, he2, add_assoc, add_assoc, key]

/-- Lemma 6 for the case `‖e₂‖ ≤ ‖e₁‖`. -/
theorem lemma6_aux {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hsum : γ + δ = Real.pi) {A e₁ e₂ : Plane}
    (h1 : e₁ ≠ 0) (h2 : e₂ ≠ 0)
    (hang : InnerProductGeometry.angle e₁ e₂ = γ ∨ InnerProductGeometry.angle e₁ e₂ = δ)
    (hle : ‖e₂‖ ≤ ‖e₁‖) : TrapDec γ δ (paraSet A e₁ e₂) 4 := by
  obtain ⟨u, v, c, h, hu, hv, huv, hc, hh, hthin, hset⟩ := frame_of (A := A) hγ hδ hsum h1 h2 hang
  rw [hset]
  exact thin4 hu hv huv hc hh (lt_of_lt_of_le hthin hle)

/-- **Laczkovich, DCG 19 (1998), Lemma 6**: every parallelogram with angles `γ` and `δ` (`γ + δ = π`) can be decomposed
into at most four (symmetric) trapezoids with angles `γ, δ`.  The print's `γ ≠ π/2` is not needed. -/
theorem lemma6 {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hsum : γ + δ = Real.pi) {A e₁ e₂ : Plane}
    (h1 : e₁ ≠ 0) (h2 : e₂ ≠ 0)
    (hang : InnerProductGeometry.angle e₁ e₂ = γ ∨ InnerProductGeometry.angle e₁ e₂ = δ) :
    TrapDec γ δ (paraSet A e₁ e₂) 4 := by
  rcases le_total ‖e₂‖ ‖e₁‖ with hle | hle
  · exact lemma6_aux hγ hδ hsum h1 h2 hang hle
  · rw [paraSet_swap]
    exact lemma6_aux hγ hδ hsum h2 h1 (by rwa [InnerProductGeometry.angle_comm]) hle

end Erdos634.Draft.Wk38
