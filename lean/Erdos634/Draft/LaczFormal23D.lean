import Mathlib
import Erdos634.Dissection
import Erdos634.VertexSector
import Erdos634.Draft.LaczFormal1990N

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 23 (B5), part D: the local area of a rectangle

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), eqs (10)-(12), p.294), Beeson-Zhang.

For `p` in the rectangle `Rect W H` (`0 < W, H`) and small `r`, `vol (Rect W H n ball p r) = (theta/2) r^2` with
`theta = pi/2` at a corner, `pi` on a side, `2 pi` inside (`rect_local`).  This is the right-hand side that the tile local angles
must sum to (`AngleSumDissection` does it for a triangle target only).  Proof: translate to the origin; the set is the intersection of the
ball with at most two coordinate half-planes `{0 <= a z0}`, `{0 <= b z1}` (`a, b in {0, 1, -1}`); a half-plane halves the ball
(`Dissection.volume_halfspace_inter_ball`), and two half-planes quarter it (reflection `z1 -> -z1`, a linear isometry).
-/

open MeasureTheory Set Metric
open scoped ENNReal
open Erdos634.Geometry

namespace Erdos634.Laczkovich.L23D

open Erdos634.Laczkovich.L1990N (Rect)

/-- The linear functional `c0 z0 + c1 z1`. -/
noncomputable def Lc (c0 c1 : ℝ) : Plane →ₗ[ℝ] ℝ where
  toFun z := c0 * z 0 + c1 * z 1
  map_add' x y := by simp only [PiLp.add_apply]; ring
  map_smul' c x := by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem Lc_apply (c0 c1 : ℝ) (z : Plane) : Lc c0 c1 z = c0 * z 0 + c1 * z 1 := rfl

theorem Lc_ne_zero {c0 c1 : ℝ} (h : c0 ≠ 0 ∨ c1 ≠ 0) : Lc c0 c1 ≠ 0 := by
  intro hz
  rcases h with h | h
  · have := LinearMap.congr_fun hz (EuclideanSpace.single 0 1)
    simp [Lc_apply] at this
    exact h this
  · have := LinearMap.congr_fun hz (EuclideanSpace.single 1 1)
    simp [Lc_apply] at this
    exact h this

/-- The coordinate sectors `{0 <= a z0, 0 <= b z1}` of the ball at the origin. -/
def Qd (a b r : ℝ) : Set Plane := {z : Plane | 0 ≤ a * z 0 ∧ 0 ≤ b * z 1} ∩ ball 0 r

theorem measurable_Qd (a b r : ℝ) : MeasurableSet (Qd a b r) := by
  have h0 : Continuous fun z : Plane => z 0 := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous fun z : Plane => z 1 := PiLp.continuous_apply 2 _ 1
  have : {z : Plane | 0 ≤ a * z 0 ∧ 0 ≤ b * z 1} =
      {z : Plane | 0 ≤ a * z 0} ∩ {z : Plane | 0 ≤ b * z 1} := rfl
  unfold Qd
  rw [this]
  exact (((isClosed_le continuous_const (continuous_const.mul h0)).measurableSet).inter
    ((isClosed_le continuous_const (continuous_const.mul h1)).measurableSet)).inter
    isOpen_ball.measurableSet

/-- The reflection `z1 -> -z1`, a linear isometry. -/
noncomputable def fy : Plane ≃ₗᵢ[ℝ] Plane :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 2 => if i = 0 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ)

theorem fy_apply0 (z : Plane) : fy z 0 = z 0 := by
  simp [fy, LinearIsometryEquiv.piLpCongrRight_apply]

theorem fy_apply1 (z : Plane) : fy z 1 = - z 1 := by
  simp [fy, LinearIsometryEquiv.piLpCongrRight_apply]

/-- A half-plane through the origin halves the ball (linear functional `Lc`). -/
theorem half_Qd (a b r : ℝ) (hab : (a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0)) :
    2 * volume (Qd a b r) = volume (ball (0 : Plane) r) := by
  have h := volume_halfspace_inter_ball (Lc a b) (Lc_ne_zero (by tauto)) r
  have e : Qd a b r = {v : Plane | 0 ≤ Lc a b v} ∩ ball 0 r := by
    ext z
    simp only [Qd, mem_inter_iff, mem_setOf_eq, Lc_apply]
    rcases hab with ⟨rfl, hb⟩ | ⟨ha, rfl⟩ <;> simp
  rw [e]; exact h

/-- Four quadrants. -/
theorem quad_Qd (a b r : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    4 * volume (Qd a b r) = volume (ball (0 : Plane) r) := by
  have hE := half_Qd a 0 r (Or.inr ⟨by rcases ha with h | h <;> simp [h], rfl⟩)
  have hmeas := measurable_Qd a 1 r
  have hmeas' := measurable_Qd a (-1) r
  -- the two halves of E
  have hunion : Qd a 1 r ∪ Qd a (-1) r = Qd a 0 r := by
    ext z
    simp only [Qd, mem_union, mem_inter_iff, mem_setOf_eq, zero_mul, le_refl, and_true]
    constructor
    · rintro (⟨⟨h1, _⟩, h2⟩ | ⟨⟨h1, _⟩, h2⟩) <;> exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      rcases le_total 0 (z 1) with h | h
      · exact Or.inl ⟨⟨h1, by linarith⟩, h2⟩
      · exact Or.inr ⟨⟨h1, by linarith⟩, h2⟩
  have hinter : volume (Qd a 1 r ∩ Qd a (-1) r) = 0 := by
    have hker : LinearMap.ker (Lc 0 1) ≠ ⊤ := fun h => Lc_ne_zero (Or.inr one_ne_zero)
      (LinearMap.ker_eq_top.mp h)
    refine measure_mono_null (fun z hz => ?_) (Measure.addHaar_submodule volume _ hker)
    obtain ⟨⟨⟨_, h1⟩, _⟩, ⟨⟨_, h2⟩, _⟩⟩ := hz
    show Lc 0 1 z = 0
    rw [Lc_apply]
    linarith
  -- the reflection fy exchanges them
  have hpre : Qd a (-1) r = fy ⁻¹' Qd a 1 r := by
    ext z
    simp only [Qd, mem_preimage, mem_inter_iff, mem_setOf_eq, Metric.mem_ball, dist_zero_right,
      fy_apply0, fy_apply1, LinearIsometryEquiv.norm_map]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩
  have hvol : volume (Qd a (-1) r) = volume (Qd a 1 r) := by
    rw [hpre]
    exact (fy.measurePreserving).measure_preimage hmeas.nullMeasurableSet
  have hie := measure_union_add_inter (μ := volume) (Qd a 1 r) hmeas'
  rw [hunion, hinter, hvol, add_zero, ← two_mul] at hie
  have h4 : 4 * volume (Qd a 1 r) = volume (ball (0 : Plane) r) := by
    rw [← hE, hie]; ring
  rcases hb with rfl | rfl
  · exact h4
  · rw [hvol]; exact h4

/-- Volume of a coordinate sector, with `a, b in {0, 1, -1}`: `2^k vol = vol ball`, `k` the number of nonzero signs. -/
theorem vol_Qd (a b : ℝ) (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1) :
    ∃ k : ℕ, k ≤ 2 ∧ ((a = 0 ∧ b = 0) → k = 0) ∧ ((a ≠ 0 ∧ b ≠ 0) → k = 2) ∧
      (a = 0 ∧ b ≠ 0 ∨ a ≠ 0 ∧ b = 0 → k = 1) ∧
      ∀ r : ℝ, (2 ^ k : ℝ≥0∞) * volume (Qd a b r) = volume (ball (0 : Plane) r) := by
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · refine ⟨0, by norm_num, fun _ => rfl, fun h => absurd ha0 h.1, fun h => ?_, fun r => ?_⟩
      · rcases h with h | h
        · exact absurd hb0 h.2
        · exact absurd ha0 h.1
      · have : Qd a b r = ball 0 r := by
          ext z; simp [Qd, ha0, hb0]
        simp [this]
    · refine ⟨1, by norm_num, fun h => absurd h.2 hb0, fun h => absurd ha0 h.1, fun _ => rfl, fun r => ?_⟩
      simpa using half_Qd a b r (Or.inl ⟨ha0, hb0⟩)
  · by_cases hb0 : b = 0
    · refine ⟨1, by norm_num, fun h => absurd h.1 ha0, fun h => absurd hb0 h.2, fun _ => rfl, fun r => ?_⟩
      simpa using half_Qd a b r (Or.inr ⟨ha0, hb0⟩)
    · refine ⟨2, by norm_num, fun h => absurd h.1 ha0, fun _ => rfl, fun h => ?_, fun r => ?_⟩
      · rcases h with h | h
        · exact absurd h.1 ha0
        · exact absurd h.2 hb0
      · have := quad_Qd a b r (by rcases ha with h | h | h <;> simp_all) (by rcases hb with h | h | h <;> simp_all)
        simpa [show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num] using this

/-- The sign of the constraint of the rectangle in one coordinate. -/
noncomputable def sgn1 (W t : ℝ) : ℝ := if t = 0 then 1 else if t = W then -1 else 0

theorem sgn1_cases (W t : ℝ) : sgn1 W t = 0 ∨ sgn1 W t = 1 ∨ sgn1 W t = -1 := by
  unfold sgn1; split_ifs <;> simp

theorem rect_preimage (W H : ℝ) (hW : 0 < W) (hH : 0 < H) (p : Plane) (hp : p ∈ Rect W H) {r : ℝ}
    (hr0 : r ≤ W) (hr1 : r ≤ H)
    (hrx : 0 < p 0 → r ≤ p 0) (hrx' : p 0 < W → r ≤ W - p 0)
    (hry : 0 < p 1 → r ≤ p 1) (hry' : p 1 < H → r ≤ H - p 1) :
    (fun v : Plane => p + v) ⁻¹' (Rect W H ∩ ball p r) = Qd (sgn1 W (p 0)) (sgn1 H (p 1)) r := by
  obtain ⟨h0, h1, h2, h3⟩ := hp
  ext v
  have hv0 : |v 0| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 0
  have hv1 : |v 1| ≤ ‖v‖ := by simpa using PiLp.norm_apply_le v 1
  simp only [mem_preimage, mem_inter_iff, Rect, mem_setOf_eq, Metric.mem_ball, dist_eq_norm,
    add_sub_cancel_left, Qd, sub_zero, PiLp.add_apply]
  constructor
  · rintro ⟨⟨a1, a2, a3, a4⟩, a5⟩
    refine ⟨⟨?_, ?_⟩, a5⟩
    · unfold sgn1
      split_ifs with e1 e2
      · linarith
      · linarith
      · simp
    · unfold sgn1
      split_ifs with e1 e2
      · linarith
      · linarith
      · simp
  · rintro ⟨⟨b1, b2⟩, b3⟩
    have hab0 := abs_lt.mp (lt_of_le_of_lt hv0 b3)
    have hab1 := abs_lt.mp (lt_of_le_of_lt hv1 b3)
    refine ⟨⟨?_, ?_, ?_, ?_⟩, b3⟩
    · unfold sgn1 at b1
      split_ifs at b1 with e1 e2
      · linarith
      · have := hrx (by rcases lt_or_eq_of_le h0 with h | h; exact h; exact absurd h.symm e1)
        linarith
      · have := hrx (by rcases lt_or_eq_of_le h0 with h | h; exact h; exact absurd h.symm e1)
        linarith
    · unfold sgn1 at b1
      split_ifs at b1 with e1 e2
      · have := hrx' (by linarith)
        linarith
      · linarith
      · have := hrx' (by rcases lt_or_eq_of_le h1 with h | h; exact h; exact absurd h e2)
        linarith
    · unfold sgn1 at b2
      split_ifs at b2 with e1 e2
      · linarith
      · have := hry (by rcases lt_or_eq_of_le h2 with h | h; exact h; exact absurd h.symm e1)
        linarith
      · have := hry (by rcases lt_or_eq_of_le h2 with h | h; exact h; exact absurd h.symm e1)
        linarith
    · unfold sgn1 at b2
      split_ifs at b2 with e1 e2
      · have := hry' (by linarith)
        linarith
      · linarith
      · have := hry' (by rcases lt_or_eq_of_le h3 with h | h; exact h; exact absurd h e2)
        linarith

/-- **The local area of a rectangle.**  At `p` in `Rect W H`, for all small `r`, the rectangle meets the ball `B(p,r)` in area
`(theta/2) r^2` with `theta = pi/2` (corner), `pi` (side), `2 pi` (inside); `theta = pi/2` at the origin. -/
theorem rect_local (W H : ℝ) (hW : 0 < W) (hH : 0 < H) (p : Plane) (hp : p ∈ Rect W H) :
    ∃ θ : ℝ, (θ = Real.pi / 2 ∨ θ = Real.pi ∨ θ = 2 * Real.pi) ∧
      (p 0 = 0 → p 1 = 0 → θ = Real.pi / 2) ∧
      ∃ r0 : ℝ, 0 < r0 ∧ ∀ r : ℝ, 0 < r → r ≤ r0 →
        volume (Rect W H ∩ ball p r) = ENNReal.ofReal (θ / 2 * r ^ 2) := by
  obtain ⟨k, hk2, hk0, hk2', hk1, hvol⟩ := vol_Qd (sgn1 W (p 0)) (sgn1 H (p 1)) (sgn1_cases W _) (sgn1_cases H _)
  obtain ⟨hp0, hp1, hp2, hp3⟩ := hp
  refine ⟨2 * Real.pi / 2 ^ k, ?_, ?_, ?_⟩
  · interval_cases k <;> first | (left; ring1) | (right; left; ring1) | (right; right; ring1)
  · intro h0 h1
    have a : sgn1 W (p 0) = 1 := by unfold sgn1; simp [h0]
    have b : sgn1 H (p 1) = 1 := by unfold sgn1; simp [h1]
    have := hk2' ⟨by rw [a]; norm_num, by rw [b]; norm_num⟩
    subst this
    ring
  · set A : ℝ := if 0 < p 0 then p 0 else W with hA
    set B : ℝ := if p 0 < W then W - p 0 else W with hB
    set C : ℝ := if 0 < p 1 then p 1 else H with hC
    set D : ℝ := if p 1 < H then H - p 1 else H with hD
    have hApos : 0 < A := by rw [hA]; split_ifs with h <;> linarith
    have hBpos : 0 < B := by rw [hB]; split_ifs with h <;> linarith
    have hCpos : 0 < C := by rw [hC]; split_ifs with h <;> linarith
    have hDpos : 0 < D := by rw [hD]; split_ifs with h <;> linarith
    refine ⟨min (min W H) (min (min A B) (min C D)), lt_min (lt_min hW hH)
      (lt_min (lt_min hApos hBpos) (lt_min hCpos hDpos)), ?_⟩
    intro r hr hrr
    have e1 : r ≤ W := hrr.trans ((min_le_left _ _).trans (min_le_left _ _))
    have e2 : r ≤ H := hrr.trans ((min_le_left _ _).trans (min_le_right _ _))
    have e3 : r ≤ A := hrr.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    have e4 : r ≤ B := hrr.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have e5 : r ≤ C := hrr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have e6 : r ≤ D := hrr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hpre := rect_preimage W H hW hH p ⟨hp0, hp1, hp2, hp3⟩ e1 e2
      (fun h => by rw [hA, if_pos h] at e3; exact e3) (fun h => by rw [hB, if_pos h] at e4; exact e4)
      (fun h => by rw [hC, if_pos h] at e5; exact e5) (fun h => by rw [hD, if_pos h] at e6; exact e6)
    have hv : volume (Rect W H ∩ ball p r) = volume (Qd (sgn1 W (p 0)) (sgn1 H (p 1)) r) := by
      rw [← hpre, measure_preimage_add]
    rw [hv]
    have h2 := hvol r
    rw [Erdos634.Geometry.volume_ball_plane 0 hr.le] at h2
    have hpow : (0 : ℝ) < 2 ^ k := by positivity
    have : volume (Qd (sgn1 W (p 0)) (sgn1 H (p 1)) r)
        = ENNReal.ofReal (Real.pi * r ^ 2 / 2 ^ k) := by
      have h3 : (2 ^ k : ℝ≥0∞) * ENNReal.ofReal (Real.pi * r ^ 2 / 2 ^ k)
          = ENNReal.ofReal (Real.pi * r ^ 2) := by
        rw [show (2 ^ k : ℝ≥0∞) = ENNReal.ofReal (2 ^ k) by
          rw [ENNReal.ofReal_pow (by norm_num)]; simp,
          ← ENNReal.ofReal_mul hpow.le]
        congr 1; field_simp
      have h4 : (2 ^ k : ℝ≥0∞) ≠ 0 := by positivity
      have h5 : (2 ^ k : ℝ≥0∞) ≠ ⊤ := by
        exact ENNReal.pow_ne_top (by norm_num)
      exact (ENNReal.mul_right_inj h4 h5).mp (h2.trans h3.symm)
    rw [this]
    congr 1
    field_simp

end Erdos634.Laczkovich.L23D
