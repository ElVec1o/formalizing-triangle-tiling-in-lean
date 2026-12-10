import Mathlib
import Erdos634.Draft.Wk68B

/-!
# Wk68B2: rational Lemma 6, parallelograms with rational sides (item 15b, atom R2, part 2)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich, DCG 19 (1998) 411-425, Lemma 6 (proof of `Wk38L6.frame_of`, `lemma6`); DCG 48 (2012) p. 334-335.

* `frame_of'`: `Wk38L6.frame_of` with the angle `theta`, `c = cot theta`, `h = |e2| sin theta` EXPOSED (the original keeps only `c in {cot g, cot d}` and `h > 0`, which loses the rational data).
* `lemma6R`: a parallelogram `paraSet A e1 e2` with `|e1| = q1 u0`, `|e2| = q2 u0` (q1, q2 rational), `cos (angle e1 e2) = rc` rational and `angle in {g, d}` is at most FOUR rational trapezoids.
-/

namespace Erdos634.Draft.Wk68

open Erdos634.Geometry Erdos634.Draft.Wk38
open scoped RealInnerProductSpace

set_option maxHeartbeats 1000000 in
/-- Orthonormal frame adapted to a parallelogram, with the angle, `c = cot theta` and `h = |e2| sin theta` exposed. -/
theorem frame_of' {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hsum : γ + δ = Real.pi) {A e₁ e₂ : Plane}
    (h1 : e₁ ≠ 0) (h2 : e₂ ≠ 0)
    (hang : InnerProductGeometry.angle e₁ e₂ = γ ∨ InnerProductGeometry.angle e₁ e₂ = δ) :
    ∃ (u v : Plane) (θ : ℝ), ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧ (θ = γ ∨ θ = δ) ∧ θ = InnerProductGeometry.angle e₁ e₂ ∧
      0 < Real.sin θ ∧ ‖e₂‖ * Real.sin θ * |cotR θ| < ‖e₂‖ ∧
      paraSet A e₁ e₂ = frImg A u v (paraCoords (cotR θ) ‖e₁‖ (‖e₂‖ * Real.sin θ)) := by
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
  have hcab : n * Real.sin θ * |cotR θ| = n * |Real.cos θ| := by
    unfold cotR; rw [abs_div, abs_of_pos hsin]; field_simp
  have heq : paraCoords (cotR θ) L (n * Real.sin θ) = paraCoords (Real.cos θ / Real.sin θ) L q := by
    rw [hq]; rfl
  refine ⟨u, v, θ, hunorm, hvnorm, huv, hθ', hθ, hsin, ?_, ?_⟩
  · rw [hcab]; nlinarith
  · rw [heq]
    ext z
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

/-- Lemma 6, rational, case `‖e₂‖ ≤ ‖e₁‖`. -/
theorem lemma6R_aux {γ δ u0 : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hsum : γ + δ = Real.pi) (hu0 : 0 < u0) {A e₁ e₂ : Plane}
    (h1 : e₁ ≠ 0) (h2 : e₂ ≠ 0)
    (hang : InnerProductGeometry.angle e₁ e₂ = γ ∨ InnerProductGeometry.angle e₁ e₂ = δ)
    {rc q1 q2 : ℚ} (hcos : Real.cos (InnerProductGeometry.angle e₁ e₂) = rc)
    (hn1 : ‖e₁‖ = (q1 : ℝ) * u0) (hn2 : ‖e₂‖ = (q2 : ℝ) * u0) (hle : ‖e₂‖ ≤ ‖e₁‖) :
    TrapDecR u0 γ δ (paraSet A e₁ e₂) 4 := by
  obtain ⟨u, v, θ, hu, hv, huv, hθ, hθe, hsin, hthin, hset⟩ := frame_of' (A := A) hγ hδ hsum h1 h2 hang
  rw [hset, hn1, hn2]
  rw [hn2] at hthin
  have hcos' : Real.cos θ = rc := by rw [hθe]; exact hcos
  have hq2 : (0 : ℝ) < q2 := by
    have : 0 < ‖e₂‖ := norm_pos_iff.mpr h2
    rw [hn2] at this
    by_contra hneg
    push Not at hneg
    nlinarith
  have hq2' : 0 < q2 := by exact_mod_cast hq2
  have hrc : |cotR θ| * Real.sin θ = |(rc : ℝ)| := by
    unfold cotR; rw [abs_div, abs_of_pos hsin, hcos']; field_simp
  have hlt : q2 * |rc| < q1 := by
    have hle' : (q2 : ℝ) ≤ q1 := by
      rw [hn1, hn2] at hle
      exact le_of_mul_le_mul_right hle hu0
    have hdiv : (q2 : ℝ) * |(rc : ℝ)| < q2 := by
      have : (q2 : ℝ) * u0 * Real.sin θ * |cotR θ| < (q2 : ℝ) * u0 := hthin
      have e : (q2 : ℝ) * u0 * Real.sin θ * |cotR θ| = (q2 : ℝ) * u0 * |(rc : ℝ)| := by
        have e0 : (q2 : ℝ) * u0 * Real.sin θ * |cotR θ| = (q2 : ℝ) * u0 * (|cotR θ| * Real.sin θ) := by ring
        rw [e0, hrc]
      rw [e] at this
      have := lt_of_mul_lt_mul_right (by linarith : (q2 : ℝ) * |(rc : ℝ)| * u0 < q2 * u0) hu0.le
      exact this
    have : (q2 : ℝ) * |(rc : ℝ)| < q1 := lt_of_lt_of_le hdiv hle'
    exact_mod_cast this
  exact thin4R hθ hcos' hsin hu0 hu hv huv hq2' hlt


/-- **Lemma 6, rational (DCG 19 Lemma 6 with the rationality of DCG 48 p. 335).**  A parallelogram with sides `q1 u0`, `q2 u0` and rational cosine of its angle is at most four rational trapezoids. -/
theorem lemma6R {γ δ u0 : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hsum : γ + δ = Real.pi) (hu0 : 0 < u0) {A e₁ e₂ : Plane}
    (h1 : e₁ ≠ 0) (h2 : e₂ ≠ 0)
    (hang : InnerProductGeometry.angle e₁ e₂ = γ ∨ InnerProductGeometry.angle e₁ e₂ = δ)
    {rc q1 q2 : ℚ} (hcos : Real.cos (InnerProductGeometry.angle e₁ e₂) = rc)
    (hn1 : ‖e₁‖ = (q1 : ℝ) * u0) (hn2 : ‖e₂‖ = (q2 : ℝ) * u0) :
    TrapDecR u0 γ δ (paraSet A e₁ e₂) 4 := by
  rcases le_total ‖e₂‖ ‖e₁‖ with hle | hle
  · exact lemma6R_aux hγ hδ hsum hu0 h1 h2 hang hcos hn1 hn2 hle
  · rw [paraSet_swap]
    exact lemma6R_aux hγ hδ hsum hu0 h2 h1 (by rwa [InnerProductGeometry.angle_comm]) (by rwa [InnerProductGeometry.angle_comm])
      hn2 hn1 hle

/-- witness: the `2 x 1` rectangle, `g = d = pi/2`, is at most four rational trapezoids -/
theorem lemma6R_witness :
    TrapDecR 1 (Real.pi / 2) (Real.pi / 2)
      (paraSet 0 (EuclideanSpace.single 0 2 : Plane) (EuclideanSpace.single 1 1)) 4 := by
  have hang : InnerProductGeometry.angle (EuclideanSpace.single 0 2 : Plane) (EuclideanSpace.single 1 1) = Real.pi / 2 := by
    rw [← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two]
    simp [EuclideanSpace.inner_single_left]
  refine lemma6R (rc := 0) (q1 := 2) (q2 := 1) (by positivity) (by positivity) (by ring) one_pos ?_ ?_ (Or.inl hang) ?_ ?_ ?_
  · intro h
    have := congrArg (fun w : Plane => w 0) h
    simp at this
  · intro h
    have := congrArg (fun w : Plane => w 1) h
    simp at this
  · rw [hang]; simp
  · simp
  · simp

end Erdos634.Draft.Wk68
