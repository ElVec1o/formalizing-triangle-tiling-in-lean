import Mathlib
import Erdos634.Draft.BRPFW4L34d4
import Erdos634.BaseBetaE1
import Erdos634.Draft.BRPFW4S7Ctl

/-!
Credit: Michael Beeson and Rosu (Lemma 34, Section 11 standing assumptions), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, Lemma 34 controls e1: three hypotheses of `PrintedL34` are redundant, one is needed  (NOTE/UNAUDITED)
* `hasSides_range`: `HasSides D.model (m k) (k^2 - m^2) (k^2)` already implies `1 <= m` and `m < k` (the model sides are positive lengths).
* `alphaT_irr`: for `1 <= m < k` the angle `alpha = alphaT m k` has `sin (alpha/2) = m/(2k)`, strictly between `0` and `1/2`, so `alpha/pi` is irrational (Niven; `BaseBetaE1.tile_alpha_irrational`).
* `printedL34_reduced`: `PrintedL34` implies the same statement WITHOUT the three hypotheses `1 <= m`, `m < k`, `alpha/pi` irrational.
* `north_control_99`: the hypothesis "the target lies to the north of `S`" (`0 <= cross e (y - P0)`) is NEEDED: on `D99s` with the base traversed from `(33,0)` to `(0,0)` (direction `-eU`, target to the right) every other hypothesis of
  `PrintedL34` holds (sides, alpha irrational, no gamma at a vertex, unit vector, both ends vertices, `L > 0`, both end hypotheses) and the conclusion FAILS (a run needs its third vertices north of the side).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Erdos634.BaseBetaTargetCoord Erdos634.Draft.BRPFW4S7
  Erdos634.Draft.FluxCWitness99 Erdos634.Draft.FluxGridWitness

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

theorem hasSides_range (D : CongruentDissection N) (k m : ℕ)
    (h : Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2)) :
    1 ≤ m ∧ m < k := by
  obtain ⟨τ, h1, h2, h3⟩ := h
  have hinj := D.model.indep.injective
  have hne : ∀ i j : Fin 3, i ≠ j → D.model.pts (τ i) ≠ D.model.pts (τ j) := fun i j hij hh =>
    hij (τ.injective (hinj hh))
  have p1 : 0 < dist (D.model.pts (τ 1)) (D.model.pts (τ 2)) := dist_pos.2 (hne 1 2 (by decide))
  have p2 : 0 < dist (D.model.pts (τ 2)) (D.model.pts (τ 0)) := dist_pos.2 (hne 2 0 (by decide))
  rw [h1] at p1; rw [h2] at p2
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp at p1
    · exact h0
  refine ⟨hm, ?_⟩
  by_contra hcon
  have hkm : k ≤ m := not_lt.mp hcon
  have : (k : ℝ) ≤ m := by exact_mod_cast hkm
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

/-- `cos (alphaT m k) = 1 - m^2 / (2 k^2)` -/
theorem cos_alphaT_gen (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k) :
    Real.cos (alphaT m k) = 1 - (m : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  set cb : ℝ := (m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) / (2 * (k : ℝ) ^ 3) with hcb
  have hcb_eq : baseLen (m : ℝ) (k : ℝ) / (2 * (k : ℝ) ^ 3) = cb := by
    unfold baseLen Nq; rw [hcb]
  have hcb0 : 0 ≤ cb := by rw [hcb]; apply div_nonneg <;> nlinarith [mul_pos hm0 hk]
  have hcb1 : cb ≤ 1 := by
    rw [hcb, div_le_one (by positivity)]
    nlinarith [mul_pos hm0 hk, mul_pos (sub_pos.2 hmk') hk, mul_pos (mul_pos (sub_pos.2 hmk') (sub_pos.2 hmk')) (add_pos hm0 hk)]
  have hβ : betaT m k = Real.arccos cb := by
    show modelBeta (m : ℝ) (k : ℝ) = _
    unfold modelBeta; rw [hcb_eq]
  have cosβ : Real.cos (betaT m k) = cb := by rw [hβ]; exact Real.cos_arccos (by linarith) hcb1
  have hβ0 : 0 ≤ betaT m k := by rw [hβ]; exact Real.arccos_nonneg _
  have hβl : betaT m k ≤ Real.pi / 2 := by rw [hβ]; exact Real.arccos_le_pi_div_two.mpr hcb0
  set c : ℝ := 1 - (m : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2) with hc
  have hc1 : c ≤ 1 := by rw [hc]; have : 0 ≤ (m : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2) := by positivity
                         linarith
  have hc2 : 1 / 2 ≤ c := by
    rw [hc]
    have : (m : ℝ) ^ 2 / (2 * (k : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hca : Real.cos (Real.arccos c) = c := Real.cos_arccos (by linarith) hc1
  have hlt : Real.arccos c ≤ Real.pi / 3 := by
    by_contra h; rw [not_le] at h
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (Real.arccos_le_pi c) h
    rw [Real.cos_pi_div_three, hca] at this
    linarith
  have hpi := Real.pi_pos
  have e1 : Real.cos (3 * Real.arccos c) = Real.cos (Real.pi - 2 * betaT m k) := by
    rw [Real.cos_three_mul, hca, Real.cos_pi_sub, Real.cos_two_mul, cosβ]
    rw [hc, hcb]; field_simp; ring
  have h3 := Real.injOn_cos ⟨by linarith [Real.arccos_nonneg c], by linarith⟩ ⟨by linarith, by linarith⟩ e1
  have hα : alphaT m k = (Real.pi - 2 * betaT m k) / 3 := rfl
  have : alphaT m k = Real.arccos c := by rw [hα]; linarith
  rw [this, hca]

theorem alphaT_irr (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k) : ¬ ∃ q : ℚ, alphaT m k = (q : ℝ) * Real.pi := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hcos := cos_alphaT_gen m k hm hmk
  have hmem : 0 ≤ alphaT m k ∧ alphaT m k ≤ Real.pi := by
    have hα : alphaT m k = (Real.pi - 2 * betaT m k) / 3 := rfl
    have hβ0 : 0 ≤ betaT m k := Real.arccos_nonneg _
    have hβl : betaT m k ≤ Real.pi / 2 := by
      show modelBeta (m : ℝ) (k : ℝ) ≤ _
      unfold modelBeta
      refine Real.arccos_le_pi_div_two.mpr ?_
      apply div_nonneg
      · unfold baseLen Nq; nlinarith [mul_pos hm0 hk]
      · positivity
    constructor <;> linarith [Real.pi_pos]
  apply Erdos634.BaseBetaE1.tile_alpha_irrational m k hm hmk
  have h0 : 0 ≤ Real.sin (alphaT m k / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hmem.1]) (by linarith [hmem.2, Real.pi_pos])
  have hdouble := Real.cos_two_mul (alphaT m k / 2)
  rw [show 2 * (alphaT m k / 2) = alphaT m k by ring, hcos] at hdouble
  have hsc := Real.sin_sq_add_cos_sq (alphaT m k / 2)
  have hs2 : Real.sin (alphaT m k / 2) ^ 2 = ((m : ℝ) / (2 * k)) ^ 2 := by
    field_simp; field_simp at hdouble; nlinarith
  have hpos : 0 < (m : ℝ) / (2 * k) := by positivity
  have hprod : (Real.sin (alphaT m k / 2) - (m : ℝ) / (2 * k)) * (Real.sin (alphaT m k / 2) + (m : ℝ) / (2 * k)) = 0 := by
    linear_combination hs2
  rcases mul_eq_zero.mp hprod with h | h
  · linarith
  · exfalso; linarith

/-- `PrintedL34` without the three redundant hypotheses `1 <= m`, `m < k`, `alpha/pi` irrational -/
theorem printedL34_reduced (H : PrintedL34) :
    ∀ (N : ℕ) (D : CongruentDissection N) (k m : ℕ) (P0 e : Plane) (L : ℝ), Nat.Coprime m k →
      Erdos634.Draft.FDBBaseBetaE1.HasSides D.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2) →
      (∀ t (i : Fin 3), (D.tile t).pts i ∈ Set.range D.target.pts → (D.tile t).localAngle ((D.tile t).pts i) ≠ gammaT m k) →
      ‖e‖ = 1 → P0 ∈ Set.range D.target.pts → P0 + L • e ∈ Set.range D.target.pts → 0 < L →
      (∀ y ∈ D.target.carrier, 0 ≤ cross e (y - P0)) → L34EndW D k m P0 e → L34EndE D k m P0 e L →
      ∃ (u : ℝ) (n : ℕ), 0 ≤ u ∧ u + (n : ℝ) * (k : ℝ) ^ 2 ≤ L ∧ k ≤ n ∧ CRun D ((k : ℝ) ^ 2) (P0 + u • e) e n := by
  intro N D k m P0 e L hco hs hng he hP0 hP1 hL hn hW hE
  obtain ⟨hm, hmk⟩ := hasSides_range D k m hs
  exact H N D k m P0 e L hm hmk hco hs (alphaT_irr m k hm hmk) hng he hP0 hP1 hL hn hW hE

/-! ### the hypothesis "target to the north" is needed -/

theorem cross_neg_left (a v : Plane) : cross (-a) v = - cross a v := by
  simp [cross]; ring

theorem north_control_99 :
    (Erdos634.Draft.FDBBaseBetaE1.HasSides D99s.model (((1 : ℕ) : ℝ) * ((2 : ℕ) : ℝ)) (((2 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2) (((2 : ℕ) : ℝ) ^ 2) ∧
      ¬ (∃ q : ℚ, alphaT 1 2 = (q : ℝ) * Real.pi) ∧
      (∀ t (i : Fin 3), (D99s.tile t).pts i ∈ Set.range D99s.target.pts → (D99s.tile t).localAngle ((D99s.tile t).pts i) ≠ gammaT 1 2) ∧
      ‖-eU‖ = 1 ∧ mkPt 33 0 ∈ Set.range D99s.target.pts ∧ mkPt 33 0 + (33 : ℝ) • (-eU) ∈ Set.range D99s.target.pts ∧ (0 : ℝ) < 33 ∧
      L34EndW D99s 2 1 (mkPt 33 0) (-eU) ∧ L34EndE D99s 2 1 (mkPt 33 0) (-eU) 33) ∧
    ¬ (∀ y ∈ D99s.target.carrier, 0 ≤ cross (-eU) (y - mkPt 33 0)) ∧
    ¬ ∃ (u : ℝ) (n : ℕ), 0 ≤ u ∧ u + (n : ℝ) * ((2 : ℕ) : ℝ) ^ 2 ≤ 33 ∧ 2 ≤ n ∧
      CRun D99s (((2 : ℕ) : ℝ) ^ 2) (mkPt 33 0 + u • (-eU)) (-eU) n := by
  have hP1 : mkPt 33 0 = D99s.target.pts 1 := D99s_target1.symm
  have hP0 : mkPt 33 0 + (33 : ℝ) • (-eU) = D99s.target.pts 0 := by
    rw [D99s_target0]; apply s7_ext <;> simp [eU, mkPt]
  refine ⟨⟨hasSides_model, hirr, hnoG, by rw [norm_neg]; exact norm_eU, ⟨1, D99s_target1⟩, ⟨0, hP0.symm⟩,
    by norm_num, ?_, ?_⟩, ?_, ?_⟩
  · intro i₀ E W hV hd hE hα
    exfalso
    have hang : D99s.target.angleAt 1 = β44 := by rw [target_angleAt]; exact t99_angle1
    apply no_alpha_corner99 1 hang i₀
    rw [← hP1, ← alphaT_eq]; exact hα
  · intro i₀ E W hV hd hE hα
    exfalso
    have hang : D99s.target.angleAt 0 = β44 := by rw [target_angleAt]; exact t99_angle0
    apply no_alpha_corner99 0 hang i₀
    rw [← hP0, ← alphaT_eq]; exact hα
  · intro h
    have hmem : D99s.target.pts 2 ∈ D99s.target.carrier := subset_convexHull ℝ _ ⟨2, rfl⟩
    have := h _ hmem
    rw [D99s_target2, cross_neg_left, cross_eU] at this
    have hs := s15_pos
    simp [mkPt] at this
    linarith
  · rintro ⟨u, n, hu, hun, hn, t, ht⟩
    obtain ⟨W, hV, hcr⟩ := ht 0 (by omega)
    have hW := hV.mem₃
    have h0 := hside 0 W hW
    rw [cross_eU] at h0
    rw [cross_neg_left, cross_eU] at hcr
    have : (mkPt 33 0 + u • (-eU) : Plane) 1 = 0 := by simp [eU, mkPt]
    simp only [PiLp.sub_apply, this, sub_zero] at hcr
    have h0' : 0 ≤ W 1 := by simpa [mkPt] using h0
    linarith

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.hasSides_range
#print axioms Erdos634.Draft.BRPFW4.alphaT_irr
#print axioms Erdos634.Draft.BRPFW4.printedL34_reduced
#print axioms Erdos634.Draft.BRPFW4.north_control_99
