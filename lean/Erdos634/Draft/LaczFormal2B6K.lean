import Mathlib
import Erdos634.Draft.LaczFormal1990Z3
import Erdos634.Draft.LaczFormal2B6H
import Erdos634.Draft.LaczFormal2B6I
import Erdos634.Draft.LaczFormal2B6J

/-!
# DCG 48 (2012), Theorem 3.6 / Lemma 3.8, right-triangle and `(pi/6,pi/6,2pi/3)` cases for an arbitrary rectangle `pgramSet O u w`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Theorem 3.6, Lemma 3.8), Beeson-Zhang.
`sim_pgram_h`: the normalising similarity of `L1990Z.sim_pgram`, with the height identified as `h' = |w|/|u|`.
`lem38_pgram`: `C : CongruentRegionDissection N` of `pgramSet O u w` (`u perp w`, nonzero), relabelled so the model has a right angle
at `sigma 1` and `alpha = angleAt (sigma 0)` is one of `pi/3, 3pi/8, 3pi/10, 2pi/5, 2pi/7` (the fractions `2/3, 3/4, 3/5, 4/5, 4/7`),
or `pi/4` (isosceles right): then `|w|/|u| = (b/a) cot alpha` or `(b/a) tan alpha` (`a, b > 0` integers); for `pi/4` the ratio
`|w|/|u|` is rational.  `no_rect_pi6_pi6_2pi3_pgram`: no rectangle is tiled with model angles `(pi/6,pi/6,2pi/3)` in any order.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.TilePlacement Erdos634.RegionDissection Erdos634.Laczkovich.L1990S
  Erdos634.Laczkovich.L1990V Erdos634.Laczkovich.L1990N Erdos634.Draft.LaczFormal.Thm21 Erdos634.Laczkovich.L1990X
  Erdos634.Laczkovich.L1990Y Erdos634.Laczkovich.L1990Z Erdos634.Laczkovich.L1990Z3

namespace Erdos634.Laczkovich.L2B6K

theorem sim_pgram_h (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0) (hperp : u 0 * w 0 + u 1 * w 1 = 0) :
    ∃ (A : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (hc : 0 < c) (v : Plane),
      simE A c hc.ne' v '' pgramSet O u w = Rect 1 (‖w‖ / ‖u‖) := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hn2 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := norm_sq_plane' u
  have hw2 : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := norm_sq_plane' w
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hcr : cross2 u w ≠ 0 := by
    intro h
    have : (u 0 ^ 2 + u 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) = (u 0 * w 0 + u 1 * w 1) ^ 2 + (u 0 * w 1 - u 1 * w 0) ^ 2 := by ring
    rw [hperp] at this
    simp only [cross2] at h
    rw [h] at this
    have h1 : 0 < (u 0 ^ 2 + u 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by
      rw [← hn2, ← hw2]; positivity
    nlinarith
  set ε : ℝ := if 0 < cross2 u w then 1 else -1 with hε
  have hε2 : ε ^ 2 = 1 := by rw [hε]; split_ifs <;> norm_num
  have hεc : ε * cross2 u w = |cross2 u w| := by
    rw [hε]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hcr), neg_one_mul]
  set A := PhiIso u hu ε hε2 with hA
  set c : ℝ := 1 / ‖u‖ with hc
  have hcpos : 0 < c := by positivity
  set v : Plane := -(c • A O) with hv
  have hh' : 0 < |cross2 u w| / ‖u‖ ^ 2 := by positivity
  have hcr2 : |cross2 u w| = ‖u‖ * ‖w‖ := by
    have e : (u 0 ^ 2 + u 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) = (u 0 * w 0 + u 1 * w 1) ^ 2 + (u 0 * w 1 - u 1 * w 0) ^ 2 := by ring
    rw [hperp] at e
    have e2 : |cross2 u w| ^ 2 = (‖u‖ * ‖w‖) ^ 2 := by
      rw [sq_abs, mul_pow, hn2, hw2]; simp only [cross2]; linarith
    exact (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp e2
  have hheq : |cross2 u w| / ‖u‖ ^ 2 = ‖w‖ / ‖u‖ := by
    rw [hcr2]; field_simp
  refine ⟨A, c, hcpos, v, ?_⟩
  rw [← hheq]
  have hAu : A u = mkPt ‖u‖ 0 := by
    rw [hA, PhiIso_apply]
    congr 1
    · field_simp; nlinarith [hn2]
    · have h0 : u 0 * u 1 - u 1 * u 0 = 0 := by ring
      simp [h0]
  have hAw : A w = mkPt 0 (ε * cross2 u w / ‖u‖) := by
    rw [hA, PhiIso_apply]
    simp only [cross2, hperp, zero_div]
  have hcAu : c • A u = mkPt 1 0 := by
    rw [hAu, smul_mkPt, hc]; congr 1
    · field_simp
    · simp
  have hcAw : c • A w = mkPt 0 (|cross2 u w| / ‖u‖ ^ 2) := by
    rw [hAw, smul_mkPt, hc, ← hεc]; congr 1
    · simp
    · field_simp
  rw [Rect_eq_pgram 1 _ one_pos hh']
  ext z
  constructor
  · rintro ⟨x, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    refine ⟨s, hs, t, ht, ?_⟩
    rw [simE_apply, hv]
    have : c • A (O + s • u + t • w) = c • A O + s • (c • A u) + t • (c • A w) := by
      simp only [map_add, map_smul, smul_add]
      rw [smul_comm c s, smul_comm c t]
    rw [this, hcAu, hcAw]
    abel
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨O + s • u + t • w, ⟨s, hs, t, ht, rfl⟩, ?_⟩
    rw [simE_apply, hv]
    have : c • A (O + s • u + t • w) = c • A O + s • (c • A u) + t • (c • A w) := by
      simp only [map_add, map_smul, smul_add]
      rw [smul_comm c s, smul_comm c t]
    rw [this, hcAu, hcAw]
    abel



theorem normalize_h {N : ℕ} (C : CongruentRegionDissection N) (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0)
    (hperp : u 0 * w 0 + u 1 * w 1 = 0) (hreg : C.region = pgramSet O u w) :
    ∃ (C' : CongruentRegionDissection N), C'.region = Rect 1 (‖w‖ / ‖u‖) ∧
      ∀ k, angleAt C'.model k = angleAt C.model k := by
  have hN := pgram_pos C O u w hreg
  obtain ⟨A, c, hc, v, himg⟩ := sim_pgram_h O u w hu hw hperp
  exact ⟨simC C hN A c hc v, by rw [simC_region, hreg, himg], simC_angle C hN A c hc v⟩

theorem ratio_pos (u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0) : 0 < ‖w‖ / ‖u‖ :=
  div_pos (norm_pos_iff.mpr hw) (norm_pos_iff.mpr hu)

theorem lem38_pgram {N : ℕ} (C : CongruentRegionDissection N) (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0)
    (hperp : u 0 * w 0 + u 1 * w 1 = 0) (hreg : C.region = pgramSet O u w) (σ : Equiv.Perm (Fin 3))
    (h1 : angleAt C.model (σ 1) = Real.pi / 2)
    (hα : angleAt C.model (σ 0) = Real.pi / 3 ∨ angleAt C.model (σ 0) = 3 * Real.pi / 8 ∨
      angleAt C.model (σ 0) = 3 * Real.pi / 10 ∨ angleAt C.model (σ 0) = 2 * Real.pi / 5 ∨
      angleAt C.model (σ 0) = 2 * Real.pi / 7) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      (‖w‖ / ‖u‖ = (b / a) * (Real.cos (angleAt C.model (σ 0)) / Real.sin (angleAt C.model (σ 0))) ∨
       ‖w‖ / ‖u‖ = (b / a) * (Real.sin (angleAt C.model (σ 0)) / Real.cos (angleAt C.model (σ 0)))) := by
  have r : ∀ k, angleAt (relabelC C σ).model k = angleAt C.model (σ k) := fun k => Erdos634.Laczkovich.L1990Z3.angleAt_relabel _ _ _
  have hreg' : (relabelC C σ).region = pgramSet O u w := hreg
  obtain ⟨C', hC', hang⟩ := normalize_h (relabelC C σ) O u w hu hw hperp hreg'
  have hpos := ratio_pos u w hu hw
  have a1 : angleAt C'.model 1 = Real.pi / 2 := by rw [hang, r]; exact h1
  have a0 : angleAt C'.model 0 = angleAt C.model (σ 0) := by rw [hang, r]
  obtain ⟨a, b, ha, hb, hab⟩ := Erdos634.Laczkovich.L2B6H.lem38_rect C' (by norm_num) hpos hC' a1
    (by rw [a0]; exact hα)
  obtain ⟨l0, l2⟩ := Erdos634.Laczkovich.L2B6H.legs_of_right C'.model a1
  rw [a0] at l0 l2
  set α := angleAt C.model (σ 0) with hαd
  have hh := Erdos634.Draft.LaczFormal.Thm21.sideOpp_pos_aux C'.model 1
  have hsc : 0 < Real.sin α * Real.cos α ∨ True := Or.inr trivial
  have hcpos : 0 < Real.cos α ∧ 0 < Real.sin α := by
    have hs0 := Erdos634.Draft.LaczFormal.Thm21.sideOpp_pos_aux C'.model 0
    have hs2 := Erdos634.Draft.LaczFormal.Thm21.sideOpp_pos_aux C'.model 2
    constructor
    · by_contra hc
      have : sideOpp C'.model 2 ≤ 0 := by rw [l2]; nlinarith
      linarith
    · by_contra hc
      have : sideOpp C'.model 0 ≤ 0 := by rw [l0]; nlinarith
      linarith
  obtain ⟨hc, hs⟩ := hcpos
  refine ⟨a, b, ha, hb, ?_⟩
  have hap : (0 : ℝ) < a := by exact_mod_cast ha
  rcases hab with ⟨x, y⟩ | ⟨x, y⟩
  · left
    rw [l0] at x
    rw [l2] at y
    have h' : sideOpp C'.model 1 = 1 / (a * Real.sin α) := by
      rw [eq_div_iff (by positivity)]; linear_combination (-1 : ℝ) * x
    rw [y, h']; field_simp
  · right
    rw [l2] at x
    rw [l0] at y
    have h' : sideOpp C'.model 1 = 1 / (a * Real.cos α) := by
      rw [eq_div_iff (by positivity)]; linear_combination (-1 : ℝ) * x
    rw [y, h']; field_simp

end Erdos634.Laczkovich.L2B6K
