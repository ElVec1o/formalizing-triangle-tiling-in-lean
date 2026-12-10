import Erdos634.Draft.Wk35FanC

/-!
# Wk35FanD: the fan tiles cover a regular polygon

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012), Theorem 2.1 (vii), p. 335).

`fanTile_cover`: every point `x` of `P.carrier` lies in some tile `(V_k, V_{k+1}, o)`, `k < M`.
Proof: write `x - o = ρ Rot(φ) w` (polar form of the complex number `(x-o)/w`), reduce `φ` modulo `2π` to `t ∈ [0, 2π)`, `k = ⌊t/d⌋`;
then `cross(V_k - o, x - o) = ρ|w|² sin(t - k d) ≥ 0`, `cross(x - o, V_{k+1} - o) = ρ|w|² sin((k+1) d - t) ≥ 0`, and the third
barycentric coordinate is the edge inequality `k` of the carrier.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom Erdos634.Draft.LaczFormal.Thm21

namespace Erdos634.Draft.Wk35

/-- polar form: `x - o = ρ · Rot(φ) w`. -/
theorem polar_form (o0 o1 w0 w1 : ℝ) (hw : 0 < w0 ^ 2 + w1 ^ 2) (r0 r1 : ℝ) :
    ∃ ρ φ : ℝ, 0 ≤ ρ ∧ r0 = ρ * (QX o0 w0 w1 φ - o0) ∧ r1 = ρ * (QY o1 w0 w1 φ - o1) := by
  set W := w0 ^ 2 + w1 ^ 2 with hW
  let z : ℂ := ⟨(r0 * w0 + r1 * w1) / W, (r1 * w0 - r0 * w1) / W⟩
  have hc := Complex.norm_mul_cos_arg z
  have hs := Complex.norm_mul_sin_arg z
  refine ⟨‖z‖, Complex.arg z, norm_nonneg _, ?_, ?_⟩
  · unfold QX
    have e : ‖z‖ * (o0 + Real.cos (Complex.arg z) * w0 - Real.sin (Complex.arg z) * w1 - o0)
        = (‖z‖ * Real.cos (Complex.arg z)) * w0 - (‖z‖ * Real.sin (Complex.arg z)) * w1 := by ring
    rw [e, hc, hs]
    show r0 = (r0 * w0 + r1 * w1) / W * w0 - (r1 * w0 - r0 * w1) / W * w1
    field_simp
    rw [hW]; ring
  · unfold QY
    have e : ‖z‖ * (o1 + Real.sin (Complex.arg z) * w0 + Real.cos (Complex.arg z) * w1 - o1)
        = (‖z‖ * Real.sin (Complex.arg z)) * w0 + (‖z‖ * Real.cos (Complex.arg z)) * w1 := by ring
    rw [e, hc, hs]
    show r1 = (r1 * w0 - r0 * w1) / W * w0 + (r0 * w0 + r1 * w1) / W * w1
    field_simp
    rw [hW]; ring

/-- a sector index: `φ = t + 2π n`, `k d ≤ t < (k+1) d`, `k < M`. -/
theorem sector_index (M : ℕ) (hM : 3 ≤ M) (φ : ℝ) :
    ∃ (k : ℕ) (n : ℤ), k < M ∧ (k : ℝ) * dd M ≤ φ - n * (2 * Real.pi) ∧ φ - n * (2 * Real.pi) < ((k : ℝ) + 1) * dd M := by
  have hM0 : 0 < M := by omega
  have hd := dd_pos M hM0
  have hMd := dd_mul_M M hM0
  have hpi := Real.pi_pos
  set n : ℤ := ⌊φ / (2 * Real.pi)⌋ with hn
  set t : ℝ := φ - n * (2 * Real.pi) with ht
  have t0 : 0 ≤ t := by
    have := Int.floor_le (φ / (2 * Real.pi))
    rw [ht, sub_nonneg]
    calc (n : ℝ) * (2 * Real.pi) ≤ (φ / (2 * Real.pi)) * (2 * Real.pi) := by
          apply mul_le_mul_of_nonneg_right this (by positivity)
      _ = φ := by field_simp
  have t1 : t < 2 * Real.pi := by
    have := Int.lt_floor_add_one (φ / (2 * Real.pi))
    rw [ht]
    have h2 : φ / (2 * Real.pi) * (2 * Real.pi) < ((n : ℝ) + 1) * (2 * Real.pi) :=
      mul_lt_mul_of_pos_right this (by positivity)
    have h3 : φ / (2 * Real.pi) * (2 * Real.pi) = φ := by field_simp
    nlinarith
  refine ⟨⌊t / dd M⌋₊, n, ?_, ?_, ?_⟩
  · rw [Nat.floor_lt (by positivity)]
    rw [div_lt_iff₀ hd]
    rw [← hMd] at t1
    linarith
  · have := Nat.floor_le (show 0 ≤ t / dd M by positivity)
    rw [le_div_iff₀ hd] at this
    exact this
  · have := Nat.lt_floor_add_one (t / dd M)
    rw [div_lt_iff₀ hd] at this
    exact this

section poly
variable {M : ℕ} [NeZero M]

/-- **The fan tiles cover the polygon.** -/
theorem fanTile_cover (hM : 3 ≤ M) {o0 o1 w0 w1 : ℝ} (hw : 0 < w0 ^ 2 + w1 ^ 2) (P : ConvPoly M)
    (hv : ∀ k : Fin M, P.v k = mkPt (FX M o0 w0 w1 k.val) (FY M o1 w0 w1 k.val)) (x : Plane) (hx : x ∈ P.carrier) :
    ∃ k : ℕ, k < M ∧ x ∈ (fanTile M o0 o1 w0 w1 hM hw k).carrier := by
  have hM0 : 0 < M := by omega
  have hd := dd_pos M hM0
  have hsd : 0 < Real.sin (dd M) := sin_dd_pos M hM
  have hdpi := dd_le_pi M hM
  obtain ⟨ρ, φ, hρ, hr0, hr1⟩ := polar_form o0 o1 w0 w1 hw (x 0 - o0) (x 1 - o1)
  obtain ⟨k, n, hk, hk1, hk2⟩ := sector_index M hM φ
  set t := φ - n * (2 * Real.pi) with ht
  -- the two angular conditions
  have s1 : 0 ≤ Real.sin (t - k * dd M) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
    have : t - k * dd M < dd M := by linarith
    linarith
  have s2 : 0 ≤ Real.sin (((k + 1 : ℕ) : ℝ) * dd M - t) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · push_cast; linarith
    · push_cast; nlinarith
  have sφ1 : Real.sin (φ - k * dd M) = Real.sin (t - k * dd M) := by
    have : φ - k * dd M = (t - k * dd M) + n * (2 * Real.pi) := by rw [ht]; ring
    rw [this, Real.sin_add_int_mul_two_pi]
  have sφ2 : Real.sin (((k + 1 : ℕ) : ℝ) * dd M - φ) = Real.sin (((k + 1 : ℕ) : ℝ) * dd M - t) := by
    have : ((k + 1 : ℕ) : ℝ) * dd M - φ = (((k + 1 : ℕ) : ℝ) * dd M - t) + (-n : ℤ) * (2 * Real.pi) := by
      rw [ht]; push_cast; ring
    rw [this, Real.sin_add_int_mul_two_pi]
  have hxe : x = mkPt (x 0) (x 1) := by ext i; fin_cases i <;> simp
  have hkx := (mem_carrier_iff hM P hv x).mp hx ⟨k, hk⟩
  refine ⟨k, hk, ?_⟩
  have hD := det_centre_pos M o0 o1 w0 w1 hM hw k
  have key := mem_carrier_of_dets hD (a := x 0) (b := x 1) ?_ ?_ hkx
  · rw [← hxe] at key; exact key
  · -- det3(x, V_{k+1}, o) = ρ |w|² sin((k+1)d - φ)
    have e : det3 (x 0) (x 1) (FX M o0 w0 w1 (k + 1)) (FY M o1 w0 w1 (k + 1)) o0 o1
        = ρ * ((w0 ^ 2 + w1 ^ 2) * Real.sin (((k + 1 : ℕ) : ℝ) * dd M - φ)) := by
      have h := cross_Q o0 o1 w0 w1 φ (((k + 1 : ℕ) : ℝ) * dd M)
      unfold det3
      have e0 : x 0 = o0 + ρ * (QX o0 w0 w1 φ - o0) := by linarith
      have e1 : x 1 = o1 + ρ * (QY o1 w0 w1 φ - o1) := by linarith
      rw [e0, e1]
      have : FX M o0 w0 w1 (k + 1) = QX o0 w0 w1 (((k + 1 : ℕ) : ℝ) * dd M) := rfl
      have : FY M o1 w0 w1 (k + 1) = QY o1 w0 w1 (((k + 1 : ℕ) : ℝ) * dd M) := rfl
      simp only [FX, FY]
      linear_combination ρ * h
    rw [e, sφ2]
    exact mul_nonneg hρ (mul_nonneg hw.le s2)
  · -- det3(V_k, x, o) = ρ |w|² sin(φ - k d)
    have e : det3 (FX M o0 w0 w1 k) (FY M o1 w0 w1 k) (x 0) (x 1) o0 o1
        = ρ * ((w0 ^ 2 + w1 ^ 2) * Real.sin (φ - k * dd M)) := by
      have h := cross_Q o0 o1 w0 w1 ((k : ℝ) * dd M) φ
      unfold det3
      have e0 : x 0 = o0 + ρ * (QX o0 w0 w1 φ - o0) := by linarith
      have e1 : x 1 = o1 + ρ * (QY o1 w0 w1 φ - o1) := by linarith
      rw [e0, e1]
      simp only [FX, FY]
      linear_combination ρ * h
    rw [e, sφ1]
    exact mul_nonneg hρ (mul_nonneg hw.le s1)

end poly

end Erdos634.Draft.Wk35
