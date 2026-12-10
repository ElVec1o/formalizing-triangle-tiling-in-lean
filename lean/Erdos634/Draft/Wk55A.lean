import Erdos634.Draft.Wk38Trap

/-!
# Wk55A: frames, affine frame changes, and the pentagon of DCG 19 Theorem 3 (case `a < b`)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, Discrete Comput. Geom. 19 (1998) 411-425,
proof of Theorem 3, case `γ = π/3` or `2π/3`: "If `B` is a pentagon, then one of its angles is `π/3` and the others are `2π/3`.  It is easy to check by
inspection that `B` can be decomposed into at most three symmetric trapezoids of angles `π/3` and `2π/3`."  The print does not show the decomposition;
the decomposition below is a CONSTRUCTION WE SUPPLIED (not the print's).

Pentagon family (standard orientation, apex up): `pentCoords L a b` = equilateral triangle of side `L` with apex `(L/2, L√3/2)` and base on `y = 0`, minus the corner
triangles of side `a` (left) and `b` (right); it is a pentagon exactly when `a, b > 0`, `a + b < L`.
* `a < b`: cut along `y = a√3/2`: a bottom trapezoid (bases `L - a - b` and `L - b`, legs `a`) and a top trapezoid (bases `L - a`, `b - a`; legs `L - b`).
-/

namespace Erdos634.Draft.Wk55

open Erdos634.Geometry Erdos634.Draft.Wk38
open scoped RealInnerProductSpace

/-- the pentagon in standard frame coordinates. -/
def pentCoords (L a b : ℝ) : Set (ℝ × ℝ) :=
  {q | 0 ≤ q.2 ∧ q.2 ≤ Real.sqrt 3 * q.1 ∧ a * Real.sqrt 3 ≤ Real.sqrt 3 * q.1 + q.2 ∧
       Real.sqrt 3 * (q.1 - (L - b)) ≤ q.2 ∧ Real.sqrt 3 * q.1 + q.2 ≤ L * Real.sqrt 3}

/-- a rigid change of frame coordinates: `q ↦ p0 + q.1 • w1 + q.2 • w2`. -/
def aff (p0 w1 w2 : ℝ × ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (p0.1 + w1.1 * q.1 + w2.1 * q.2, p0.2 + w1.2 * q.1 + w2.2 * q.2)

theorem frImg_aff (O u v : Plane) (p0 w1 w2 : ℝ × ℝ) (R : Set (ℝ × ℝ)) :
    frImg O u v (aff p0 w1 w2 '' R) =
      frImg (O + p0.1 • u + p0.2 • v) (w1.1 • u + w1.2 • v) (w2.1 • u + w2.2 • v) R := by
  ext z
  constructor
  · rintro ⟨q', ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨q, hq, by simp only [aff]; module⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨aff p0 w1 w2 q, ⟨q, hq, rfl⟩, by simp only [aff]; module⟩

theorem frame_orth {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    {w1 w2 : ℝ × ℝ} (h1 : w1.1 ^ 2 + w1.2 ^ 2 = 1) (h2 : w2.1 ^ 2 + w2.2 ^ 2 = 1)
    (h12 : w1.1 * w2.1 + w1.2 * w2.2 = 0) :
    ‖w1.1 • u + w1.2 • v‖ = 1 ∧ ‖w2.1 • u + w2.2 • v‖ = 1 ∧
      ⟪w1.1 • u + w1.2 • v, w2.1 • u + w2.2 • v⟫ = 0 := by
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · have : ⟪w1.1 • u + w1.2 • v, w1.1 • u + w1.2 • v⟫ = 1 := by
      simp only [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, huu, hvv, huv, hvu,
        RCLike.conj_to_real]
      nlinarith [h1]
    rw [real_inner_self_eq_norm_sq] at this
    nlinarith [norm_nonneg (w1.1 • u + w1.2 • v)]
  · have : ⟪w2.1 • u + w2.2 • v, w2.1 • u + w2.2 • v⟫ = 1 := by
      simp only [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, huu, hvv, huv, hvu,
        RCLike.conj_to_real]
      nlinarith [h2]
    rw [real_inner_self_eq_norm_sq] at this
    nlinarith [norm_nonneg (w2.1 • u + w2.2 • v)]
  · simp only [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, huu, hvv, huv, hvu,
      RCLike.conj_to_real]
    nlinarith [h12]

theorem cotR_pi_div_three : cotR (Real.pi / 3) = Real.sqrt 3 / 3 := by
  unfold cotR
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  field_simp
  have := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  nlinarith

theorem cotR_two_pi_div_three : cotR (2 * Real.pi / 3) = -(Real.sqrt 3 / 3) := by
  unfold cotR
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  field_simp
  have := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  nlinarith

theorem TrapDec_single {γ δ : ℝ} {S : Set Plane} (h : IsSymTrap γ δ S) : TrapDec γ δ S 1 := by
  refine ⟨{S}, by simp, ?_, ?_, ?_⟩
  · intro T hT; rw [Finset.mem_singleton.mp hT]; exact h
  · simp
  · intro T hT T' hT' hne
    rw [Finset.mem_singleton.mp hT, Finset.mem_singleton.mp hT'] at hne
    exact absurd rfl hne

/-- A trapezoid in frame coordinates, moved by a rigid change of frame, is a symmetric trapezoid. -/
theorem isSymTrap_aff {γ δ : ℝ} {O u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
    {p0 w1 w2 : ℝ × ℝ} (h1 : w1.1 ^ 2 + w1.2 ^ 2 = 1) (h2 : w2.1 ^ 2 + w2.2 ^ 2 = 1)
    (h12 : w1.1 * w2.1 + w1.2 * w2.2 = 0) {c b h : ℝ} (hc : c = cotR γ ∨ c = cotR δ)
    (hh : 0 < h) (hb : 0 < b) (ht : 0 < b - 2 * h * c) :
    IsSymTrap γ δ (frImg O u v (aff p0 w1 w2 '' trapCoords c b h)) := by
  rw [frImg_aff]
  obtain ⟨a1, a2, a3⟩ := frame_orth hu hv huv h1 h2 h12
  exact ⟨_, _, _, b, h, c, a1, a2, a3, hc, hh, hb, ht, rfl⟩

end Erdos634.Draft.Wk55
