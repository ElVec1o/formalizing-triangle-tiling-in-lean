import Mathlib
import Erdos634.CertCoord
import Erdos634.Draft.L32Fan4C

/-!
# DCG 48 (2012) Remark 2.3, general N, part A: the fan polygon and strict convexity

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Remark 2.3), Beeson-Zhang.  Formalization debt.

Print: "XYZ with XY = XZ, gamma = angle YXZ < pi/(N-2); T_i = XYZ rotated about X by i gamma (i = 0, ..., N-3); the union of the T_i is a
convex N-gon tiled by T_0, ..., T_{N-3}."  Here `m = N - 2` is the number of tiles, `gamma` the apex angle, `X = (0,0)`,
`P_k = (cos(k gamma), sin(k gamma))` for `k = 0, ..., m` (unit legs).  The polygon `X, P_0, P_1, ..., P_m` is the `ConvPoly (m+2)`
`fanPoly`; the proof of strict convexity is uniform in `m` (sine identity, no case split on `m`).
-/

namespace Erdos634.Draft.L32FanN

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21

/-- Point of the unit circle at angle `θ`. -/
noncomputable def PtR (θ : ℝ) : Plane := mkPt (Real.cos θ) (Real.sin θ)

/-- Vertex `0` is the apex `X`, vertex `k+1` is `P_k`. -/
noncomputable def vtx (γ : ℝ) : ℕ → Plane
  | 0 => mkPt 0 0
  | k + 1 => PtR (k * γ)

theorem cross_PtR (x y : ℝ) : cross2 (PtR x) (PtR y) = Real.sin (y - x) := by
  simp only [cross2, PtR, mkPt_zero, mkPt_one, Real.sin_sub]; ring

theorem cross_tri (x y z : ℝ) :
    cross2 (PtR y - PtR x) (PtR z - PtR x) = Real.sin (y - x) + Real.sin (z - y) + Real.sin (x - z) := by
  simp only [cross2, PtR, PiLp.sub_apply, mkPt_zero, mkPt_one, Real.sin_sub]; ring

theorem cross_X1 (x y : ℝ) : cross2 (PtR y - PtR x) (mkPt 0 0 - PtR x) = Real.sin (y - x) := by
  simp only [cross2, PtR, PiLp.sub_apply, mkPt_zero, mkPt_one, Real.sin_sub]; ring

theorem cross_X2 (x y : ℝ) : cross2 (mkPt 0 0 - PtR x) (PtR y - PtR x) = Real.sin (x - y) := by
  simp only [cross2, PtR, PiLp.sub_apply, mkPt_zero, mkPt_one, Real.sin_sub]; ring

theorem PtR_sub_X (y : ℝ) : PtR y - mkPt 0 0 = PtR y := by
  ext i; fin_cases i <;> simp [PtR, mkPt_zero, mkPt_one]

theorem sum_sin_pos {x y z : ℝ} (hxy : x < y) (hyz : y < z) (hz : z - x < Real.pi) :
    0 < Real.sin (y - x) + Real.sin (z - y) + Real.sin (x - z) := by
  have hA : 0 < y - x := by linarith
  have hB : 0 < z - y := by linarith
  have e : x - z = -((y - x) + (z - y)) := by ring
  rw [e, Real.sin_neg, Real.sin_add]
  have s1 : 0 < Real.sin (y - x) := Real.sin_pos_of_pos_of_lt_pi hA (by linarith)
  have s2 : 0 < Real.sin (z - y) := Real.sin_pos_of_pos_of_lt_pi hB (by linarith)
  have c1 : Real.cos (y - x) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith : y - x ≤ Real.pi) hA
    simpa using this
  have c2 : Real.cos (z - y) < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith : z - y ≤ Real.pi) hB
    simpa using this
  nlinarith [mul_pos s1 (sub_pos.2 c2), mul_pos s2 (sub_pos.2 c1)]

variable (m : ℕ) (γ : ℝ)

theorem ang_lt (hg : 0 < γ) (hmg : (m : ℝ) * γ < Real.pi) {t : ℕ} (ht : t ≤ m) : (t : ℝ) * γ < Real.pi :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hg.le) hmg

theorem left_nat (hg : 0 < γ) (hmg : (m : ℝ) * γ < Real.pi) (a b : ℕ) (ha : a ≤ m + 1) (hb : b ≤ m + 1)
    (h1 : b ≠ a) (h2 : b ≠ (if a = m + 1 then 0 else a + 1)) :
    0 < cross2 (vtx γ (if a = m + 1 then 0 else a + 1) - vtx γ a) (vtx γ b - vtx γ a) := by
  rcases a with _ | a
  · -- edge X -> P_0
    have hne : (0 : ℕ) ≠ m + 1 := by omega
    rw [if_neg hne] at h2 ⊢
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    have hb' : b' + 1 ≤ m := by omega
    simp only [vtx, zero_add, Nat.cast_zero, zero_mul, PtR_sub_X]
    push_cast
    rw [cross_PtR]
    have := ang_lt m γ hg hmg hb'
    push_cast at this
    have h3 : 0 < ((b' : ℝ) + 1) * γ := by positivity
    simpa using Real.sin_pos_of_pos_of_lt_pi h3 this
  · by_cases hlast : a + 1 = m + 1
    · -- edge P_m -> X
      have ha' : a = m := by omega
      subst ha'
      rw [if_pos hlast] at h2 ⊢
      rcases b with _ | b
      · exact absurd rfl h2
      · have hbm : b < a := by omega
        simp only [vtx]
        rw [cross_X2]
        have h3 : (0 : ℝ) < (a : ℝ) * γ - b * γ := by
          have : (b : ℝ) < a := by exact_mod_cast hbm
          nlinarith
        have h4 : (a : ℝ) * γ - b * γ < Real.pi := by
          have := ang_lt a γ hg hmg le_rfl
          have : (0 : ℝ) ≤ (b : ℝ) * γ := by positivity
          linarith
        have := Real.sin_pos_of_pos_of_lt_pi (by linarith : (0 : ℝ) < (a : ℝ) * γ - b * γ) h4
        simpa using this
    · -- chord P_a -> P_{a+1}
      have haM : a < m := by omega
      rw [if_neg hlast] at h2 ⊢
      rcases b with _ | b
      · simp only [vtx]
        have : ((a + 1 : ℕ) : ℝ) * γ = (a : ℝ) * γ + γ := by push_cast; ring
        rw [this, cross_X1]
        simpa using Real.sin_pos_of_pos_of_lt_pi hg (by
          have := ang_lt m γ hg hmg (by omega : 1 ≤ m)
          simpa using this)
      · simp only [vtx]
        have hb1 : b ≠ a := fun h => h1 (by omega)
        have hb2 : b ≠ a + 1 := fun h => h2 (by omega)
        have hbm : b ≤ m := by omega
        have e1 : ((a + 1 : ℕ) : ℝ) * γ = (a : ℝ) * γ + γ := by push_cast; ring
        rw [e1, cross_tri]
        have hbl := ang_lt m γ hg hmg hbm
        have hal := ang_lt m γ hg hmg haM.le
        rcases lt_or_gt_of_ne hb2 with hlt | hgt
        · -- b < a + 1, b ≠ a: b < a
          have hba : b < a := by omega
          have hba' : (b : ℝ) * γ < (a : ℝ) * γ := mul_lt_mul_of_pos_right (by exact_mod_cast hba) hg
          have hp := sum_sin_pos (x := (b : ℝ) * γ) (y := (a : ℝ) * γ) (z := (a : ℝ) * γ + γ) hba' (by linarith)
            (by
              have : ((a + 1 : ℕ) : ℝ) * γ < Real.pi := ang_lt m γ hg hmg (by omega)
              rw [e1] at this
              have : (0 : ℝ) ≤ (b : ℝ) * γ := by positivity
              linarith)
          have e2 : Real.sin ((a : ℝ) * γ + γ - (a : ℝ) * γ) = Real.sin γ := by ring_nf
          linarith [hp, e2]
        · have hab : (a : ℝ) * γ + γ < (b : ℝ) * γ := by
            have : ((a + 1 : ℕ) : ℝ) * γ < (b : ℝ) * γ :=
              mul_lt_mul_of_pos_right (by exact_mod_cast hgt) hg
            rw [e1] at this; exact this
          have hp := sum_sin_pos (x := (a : ℝ) * γ) (y := (a : ℝ) * γ + γ) (z := (b : ℝ) * γ) (by linarith) hab
            (by
              have : (0 : ℝ) ≤ (a : ℝ) * γ := by positivity
              linarith)
          exact hp

end Erdos634.Draft.L32FanN
