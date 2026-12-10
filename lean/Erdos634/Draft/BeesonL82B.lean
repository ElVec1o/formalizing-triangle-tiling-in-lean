import Erdos634.Draft.BeesonL82A

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP M2a: no chain edge straddles a point where a chain edge starts along the ray (`no_straddle_ray`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 (i)), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`no_straddle_ray`: if a chain edge `e₁` of `lineChain f c0` has `X` as an endpoint and its other endpoint on the ray `X + s v`, `s > 0`, then no edge `e₂` of the SAME chain,
whose endpoints are `X + a v` and `X + b v`, has `X` in its open interior (the two edges would overlap in more than a point, `sameside_edges_subsingleton`).
`pt_param`: a point of a wall-line is `X + a • (k • v)` for any reference point `X = Q + x • v` of the wall and any `k ≠ 0`.
-/

open Erdos634.Geometry Erdos634.Draft.BeesonL77

namespace Erdos634.Draft.BeesonL82

variable {N : ℕ}

theorem pt_param {Q Y p : Plane} (hv : Y - Q ≠ 0) (h : cross (Y - Q) (p - Q) = 0) {x k : ℝ} (hk : k ≠ 0) :
    ∃ a : ℝ, p = (Q + x • (Y - Q)) + a • (k • (Y - Q)) := by
  refine ⟨(sP (Y - Q) Q p - x) / k, ?_⟩
  have h1 := pt_eq hv h
  rw [smul_smul, div_mul_cancel₀ _ hk, sub_smul]
  conv_lhs => rw [h1]
  abel

theorem coef_eq {X v : Plane} (hv : v ≠ 0) {a b : ℝ} (h : X + a • v = X + b • v) : a = b :=
  smul_left_injective ℝ hv (add_left_cancel h)

theorem pt_on_seg {X v : Plane} {s u : ℝ} (hs : 0 < s) (hu0 : 0 ≤ u) (hu1 : u ≤ s) :
    X + u • v ∈ segment ℝ X (X + s • v) := by
  refine ⟨1 - u / s, u / s, by rw [sub_nonneg]; exact (div_le_one hs).mpr hu1, div_nonneg hu0 hs.le, by ring, ?_⟩
  rw [smul_add, smul_smul]
  have : s ≠ 0 := hs.ne'
  have e1 : u / s * s = u := by field_simp
  rw [e1, ← add_assoc, ← add_smul]; simp

theorem no_straddle_ray (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (c0 : ℝ) (hf : f ≠ 0) {X v : Plane} (hv : v ≠ 0)
    {e₁ e₂ : Fin N × Fin 3} (h₁ : e₁ ∈ D.lineChain f c0) (h₂ : e₂ ∈ D.lineChain f c0) {s : ℝ} (hs : 0 < s)
    (a₁ : ((D.tile e₁.1).pts e₁.2 = X ∧ (D.tile e₁.1).pts (e₁.2 + 1) = X + s • v) ∨
          ((D.tile e₁.1).pts (e₁.2 + 1) = X ∧ (D.tile e₁.1).pts e₁.2 = X + s • v))
    {a b : ℝ} (ha : (D.tile e₂.1).pts e₂.2 = X + a • v) (hb : (D.tile e₂.1).pts (e₂.2 + 1) = X + b • v)
    (hstr : X ∈ openSegment ℝ ((D.tile e₂.1).pts e₂.2) ((D.tile e₂.1).pts (e₂.2 + 1))) : False := by
  obtain ⟨θ1, θ2, hθ1, hθ2, hsum, hx⟩ := hstr
  have hne : (D.tile e₂.1).pts e₂.2 ≠ (D.tile e₂.1).pts (e₂.2 + 1) := fun h =>
    (by decide : ∀ m : Fin 3, m ≠ m + 1) e₂.2 ((D.tile e₂.1).indep.injective h)
  have key : (θ1 * a + θ2 * b) • v = 0 := by
    have h0 : θ1 • (X + a • v) + θ2 • (X + b • v) = X := by rw [← ha, ← hb]; exact hx
    have h3 : (θ1 * a + θ2 * b) • v = (θ1 • (X + a • v) + θ2 • (X + b • v)) - (θ1 + θ2) • X := by module
    rw [h3, h0, hsum, one_smul, sub_self]
  have hab : θ1 * a + θ2 * b = 0 := (smul_eq_zero.mp key).resolve_right hv
  have hab' : a ≠ b := by
    intro h; apply hne; rw [ha, hb, h]
  -- the larger coefficient is positive
  have hpos : 0 < max a b := by
    by_contra hcon
    push Not at hcon
    have h1 : a ≤ 0 := (le_max_left a b).trans hcon
    have h2 : b ≤ 0 := (le_max_right a b).trans hcon
    have h3 : a = 0 := by nlinarith [mul_nonneg hθ1.le (neg_nonneg.mpr h1), mul_nonneg hθ2.le (neg_nonneg.mpr h2)]
    have h4 : b = 0 := by nlinarith [mul_nonneg hθ1.le (neg_nonneg.mpr h1), mul_nonneg hθ2.le (neg_nonneg.mpr h2)]
    exact hab' (h3.trans h4.symm)
  set p := max a b with hp
  have hXmem : X ∈ segment ℝ ((D.tile e₂.1).pts e₂.2) ((D.tile e₂.1).pts (e₂.2 + 1)) :=
    openSegment_subset_segment ℝ _ _ ⟨θ1, θ2, hθ1, hθ2, hsum, hx⟩
  have hPmem : X + p • v ∈ segment ℝ ((D.tile e₂.1).pts e₂.2) ((D.tile e₂.1).pts (e₂.2 + 1)) := by
    rcases max_choice a b with h | h
    · rw [hp, h, ← ha]; exact left_mem_segment _ _ _
    · rw [hp, h, ← hb]; exact right_mem_segment _ _ _
  set m := min s p with hm
  have hm0 : 0 < m := lt_min hs hpos
  have hin2 : X + m • v ∈ (D.tile e₂.1).edge e₂.2 :=
    (convex_segment _ _).segment_subset hXmem hPmem (pt_on_seg hpos hm0.le (min_le_right _ _))
  have hin1 : ∀ u : ℝ, 0 ≤ u → u ≤ s → X + u • v ∈ (D.tile e₁.1).edge e₁.2 := by
    intro u hu0 hu1
    rcases a₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · show X + u • v ∈ segment ℝ _ _
      rw [h1, h2]; exact pt_on_seg hs hu0 hu1
    · show X + u • v ∈ segment ℝ _ _
      rw [h1, h2, segment_symm]; exact pt_on_seg hs hu0 hu1
  by_cases he : e₁ = e₂
  · subst he
    rcases a₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have e1 : a = 0 := coef_eq hv (by rw [← ha, h1, zero_smul, add_zero])
      have e2 : b = s := coef_eq hv (by rw [← hb, h2])
      rw [e1, e2] at hab; nlinarith [mul_pos hθ2 hs]
    · have e1 : b = 0 := coef_eq hv (by rw [← hb, h1, zero_smul, add_zero])
      have e2 : a = s := coef_eq hv (by rw [← ha, h2])
      rw [e1, e2] at hab; nlinarith [mul_pos hθ1 hs]
  · obtain ⟨hP₁, hQ₁, hle₁⟩ := Dissection.mem_lineChain.mp h₁
    obtain ⟨hP₂, hQ₂, hle₂⟩ := Dissection.mem_lineChain.mp h₂
    have hsub := D.sameside_edges_subsingleton f c0 hf he
      ((D.tile e₁.1).carrier_subset_halfplane f c0 hle₁) ((D.tile e₂.1).carrier_subset_halfplane f c0 hle₂)
      (D.lineChain_edge_subset h₁) (D.lineChain_edge_subset h₂)
    have x1 : X + (0:ℝ) • v ∈ (D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2 :=
      ⟨hin1 0 le_rfl hs.le, by simpa using hXmem⟩
    have x2 : X + m • v ∈ (D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2 :=
      ⟨hin1 m hm0.le (min_le_left _ _), hin2⟩
    have := hsub x1 x2
    exact hm0.ne' (coef_eq (X := X) hv this.symm)

end Erdos634.Draft.BeesonL82

#print axioms Erdos634.Draft.BeesonL82.pt_param
#print axioms Erdos634.Draft.BeesonL82.no_straddle_ray
