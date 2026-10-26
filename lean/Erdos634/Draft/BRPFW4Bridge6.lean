import Mathlib
import Erdos634.Draft.BRPFW4Bridge4
import Erdos634.Draft.BRPFW4Bridge3

/-!
Credit: Michael Beeson and Rosu (Section 11 standing frame), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4: the normalising isometry is orientation-preserving: `frame_data`  (NOTE/UNAUDITED)
For a side `U + t ev` of the target (target in `0 <= cross ev (y - U)`) the isometry `g` of `frame_any` satisfies `g (U + t ev) = (u + t, 0)` and `(g (U + z)) 1 = cross ev z` for all `z`.
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG Erdos634.MarchInduction
  Erdos634.MarchSlots Erdos634.BaseBetaTargetCoord

set_option maxHeartbeats 1000000 in
theorem frame_data {N : ℕ} (m k : ℕ) (hm1 : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k)
    (D₀ : CongruentDissection N)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    {U ev : Plane} (hev2 : ev 0 ^ 2 + ev 1 ^ 2 = 1) {c : ℝ} (hc : 0 < c)
    (hside : ∀ y ∈ D₀.target.carrier, 0 ≤ cross ev (y - U))
    (hU : U ∈ D₀.target.carrier) (hQ : U + c • ev ∈ D₀.target.carrier) :
    ∃ (D : CongruentDissection N) (g : Plane ≃ᵢ Plane) (u L' ax ay : ℝ)
      (S : SetupG D m k (modelAlpha (m : ℝ) (k : ℝ)) (modelBeta (m : ℝ) (k : ℝ))
        (2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ)) L' ax ay),
      (∀ i m', (D.tile i).pts m' = g ((D₀.tile i).pts m')) ∧
      (∀ t : ℝ, g (U + t • ev) = mkPt (u + t) 0) ∧
      (∀ z : Plane, (g (U + z)) 1 = cross ev z) ∧
      (∀ p : Plane, p ∈ Set.range D₀.target.pts → g p ∈ Set.range D.target.pts) ∧
      (∀ p : Plane, g p ∈ Set.range D.target.pts → p ∈ Set.range D₀.target.pts) := by
  have hev0 : ev ≠ 0 := by
    intro h; rw [h] at hev2; simp at hev2
  have hUQ : U ≠ U + c • ev := by
    intro h
    have : c • ev = 0 := by
      have := congrArg (fun z => z - U) h
      simpa using this.symm
    rcases smul_eq_zero.mp this with h1 | h1
    · exact hc.ne' h1
    · exact hev0 h1
  have hcr1 : cross ev (U - U) = 0 := by simp [cross]
  have hcr2 : cross ev ((U + c • ev) - U) = 0 := by
    simp only [add_sub_cancel_left, cross, PiLp.smul_apply, smul_eq_mul]; ring
  obtain ⟨τ, L, hL, hτ1, hτ0⟩ := exists_side D₀.target hev2 hside hU hQ hcr1 hcr2 hUQ
  obtain ⟨D, g, L', ax, ay, hL', hdistL, hD, hg0, hg1, S, hgT⟩ := frame_any m k hm1 hmk hco D₀ hMod τ
  have hLL : L' = L := by
    rw [← hdistL, dist_eq_norm, hτ1]
    have hn : ‖ev‖ = 1 := by
      have := Erdos634.Geometry.norm_sq_coords ev
      nlinarith [norm_nonneg ev]
    simp [norm_smul, hn, abs_of_pos hL]
  have hg1' : g (D₀.target.pts (τ 0) + L • ev) = mkPt L 0 := by
    rw [← hτ1]; rw [hLL] at hg1; exact hg1
  have hgl := g_on_line g hL hg0 hg1'
  obtain hsm := eq_smul_of_cross_zero hev2 hτ0
  set s0 : ℝ := ev 0 * (D₀.target.pts (τ 0) - U) 0 + ev 1 * (D₀.target.pts (τ 0) - U) 1 with hs0
  set u : ℝ := -s0 with hu
  have hU' : U = D₀.target.pts (τ 0) + u • ev := by
    rw [hu, neg_smul, ← sub_eq_add_neg, ← hsm]; abel
  have hgU : ∀ t : ℝ, g (U + t • ev) = mkPt (u + t) 0 := by
    intro t
    have : U + t • ev = D₀.target.pts (τ 0) + (u + t) • ev := by
      rw [add_smul, ← add_assoc, ← hU']
    rw [this]; exact hgl _
  -- the third vertex is strictly on the left
  have hpmem : ∀ i, D₀.target.pts i ∈ D₀.target.carrier := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
  have hτ2 : 0 < cross ev (D₀.target.pts (τ 2) - U) := by
    rcases lt_or_eq_of_le (hside _ (hpmem (τ 2))) with h | h
    · exact h
    · exfalso
      refine two_vertices_on_line D₀.target (crossL ev) (cross ev U) (crossL_ne_zero hev0) (fun i => ?_)
      have hcr : ∀ y, cross ev (y - U) = cross ev y - cross ev U := fun y => cross_sub_right ev y U
      have h0 : cross ev (D₀.target.pts (τ 0)) = cross ev U := by have := hτ0; rw [hcr] at this; linarith
      have h1 : cross ev (D₀.target.pts (τ 1)) = cross ev U := by
        rw [hτ1]; have : cross ev (D₀.target.pts (τ 0) + L • ev) = cross ev (D₀.target.pts (τ 0)) := by
          simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this, h0]
      have h2 : cross ev (D₀.target.pts (τ 2)) = cross ev U := by have := h.symm; rw [hcr] at this; linarith
      have hcov : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      rw [crossL_apply]
      rcases hcov (τ.symm i) with hj | hj | hj
      · have : i = τ 0 := by rw [← hj, Equiv.apply_symm_apply]
        rw [this]; exact h0
      · have : i = τ 1 := by rw [← hj, Equiv.apply_symm_apply]
        rw [this]; exact h1
      · have : i = τ 2 := by rw [← hj, Equiv.apply_symm_apply]
        rw [this]; exact h2
  -- coordinates of the image of the unit normal
  have dsq : ∀ p q : Plane, dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    intro p q
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.dist_eq, sq_abs]
  set J : Plane := mkPt (-(ev 1)) (ev 0) with hJ
  have hJ0 : (J 0 = -(ev 1)) ∧ (J 1 = ev 0) := ⟨by simp [hJ], by simp [hJ]⟩
  have hgU0 : g U = mkPt u 0 := by have := hgU 0; rw [zero_smul, add_zero] at this; rw [this]; exact mkPt_congr (by ring) rfl
  have hgU1 : g (U + ev) = mkPt (u + 1) 0 := by have := hgU 1; rw [one_smul] at this; exact this
  set q : Plane := g (U + J) with hq
  have hd1 : dist q (g U) ^ 2 = 1 := by
    rw [hq, g.dist_eq, dsq]; simp [hJ0, add_sub_cancel_left]; nlinarith [hev2]
  have hd2 : dist q (g (U + ev)) ^ 2 = 2 := by
    rw [hq, g.dist_eq, dsq]; simp [hJ0]; nlinarith [hev2]
  rw [dsq, hgU0] at hd1
  rw [dsq, hgU1] at hd2
  simp only [mkPt_zero, mkPt_one] at hd1 hd2
  have hq0 : q 0 = u := by linear_combination (1 / 2 : ℝ) * hd1 - (1 / 2 : ℝ) * hd2
  have hq1sq : (q 1) ^ 2 = 1 := by rw [hq0] at hd1; linear_combination hd1
  -- linear part
  have hFg : ∀ z : Plane, g (U + z) = (Erdos634.Ladder.isoAff g).linear z + g U := by
    intro z
    have := (Erdos634.Ladder.isoAff g).map_vadd U z
    simpa [vadd_eq_add, add_comm] using this
  have hAev : (Erdos634.Ladder.isoAff g).linear ev = mkPt 1 0 := by
    have h := hFg ev
    rw [hgU1, hgU0] at h
    have h2 : (Erdos634.Ladder.isoAff g).linear ev = mkPt (u + 1) 0 - mkPt u 0 := eq_sub_of_add_eq h.symm
    rw [h2]
    apply plane_ext <;> simp
  have hAJ : (Erdos634.Ladder.isoAff g).linear J = mkPt 0 (q 1) := by
    have h := hFg J
    rw [← hq, hgU0] at h
    have h2 : (Erdos634.Ladder.isoAff g).linear J = q - mkPt u 0 := eq_sub_of_add_eq h.symm
    rw [h2]
    apply plane_ext
    · simp [hq0]
    · simp
  have hori : ∀ z : Plane, (g (U + z)) 1 = cross ev z * q 1 := by
    intro z
    have hz := decomp_unit hev2 z
    rw [hFg]
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, hAev]
    show ((_ : ℝ) • mkPt 1 0 + (cross ev z) • (Erdos634.Ladder.isoAff g).linear J + g U) 1 = _
    rw [hAJ, hgU0]
    simp [mkPt_one]
  have hay2 : D.target.pts 2 = mkPt ax ay := by rw [S.tgt]; rfl
  have hgτ2 : g (D₀.target.pts (τ 2)) = mkPt ax ay := by rw [hgT (τ 2), Equiv.symm_apply_apply, hay2]
  have hq1 : q 1 = 1 := by
    have h := hori (D₀.target.pts (τ 2) - U)
    rw [add_sub_cancel, hgτ2] at h
    simp only [mkPt_one] at h
    have hay := S.hay
    have hpos : 0 < q 1 := by
      by_contra hneg; push_neg at hneg
      nlinarith [mul_nonneg hτ2.le (neg_nonneg.mpr hneg)]
    nlinarith [hq1sq]
  refine ⟨D, g, u, L', ax, ay, S, hD, hgU, ?_, ?_, ?_⟩
  · intro z; rw [hori, hq1, mul_one]
  · rintro p ⟨i, rfl⟩; exact ⟨τ.symm i, (hgT i).symm⟩
  · rintro p ⟨i, hi⟩
    refine ⟨τ i, g.injective ?_⟩
    rw [hgT (τ i), Equiv.symm_apply_apply, hi]

set_option maxHeartbeats 1000000 in
theorem frame_data2 {N : ℕ} (m k : ℕ) (hm1 : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k)
    (D₀ : CongruentDissection N)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (τ : Equiv.Perm (Fin 3)) {ev : Plane} (hev2 : ev 0 ^ 2 + ev 1 ^ 2 = 1) {L : ℝ} (hL : 0 < L)
    (hτ1 : D₀.target.pts (τ 1) = D₀.target.pts (τ 0) + L • ev)
    (hside : ∀ y ∈ D₀.target.carrier, 0 ≤ cross ev (y - D₀.target.pts (τ 0))) :
    ∃ (D : CongruentDissection N) (g : Plane ≃ᵢ Plane) (L' ax ay : ℝ)
      (S : SetupG D m k (modelAlpha (m : ℝ) (k : ℝ)) (modelBeta (m : ℝ) (k : ℝ))
        (2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ)) L' ax ay),
      L' = L ∧
      (∀ i m', (D.tile i).pts m' = g ((D₀.tile i).pts m')) ∧
      (∀ t : ℝ, g (D₀.target.pts (τ 0) + t • ev) = mkPt t 0) ∧
      (∀ z : Plane, (g (D₀.target.pts (τ 0) + z)) 1 = cross ev z) ∧
      (∀ p : Plane, p ∈ Set.range D₀.target.pts → g p ∈ Set.range D.target.pts) ∧
      (∀ p : Plane, g p ∈ Set.range D.target.pts → p ∈ Set.range D₀.target.pts) ∧
      (Erdos634.Ladder.isoAff g).linear ev = mkPt 1 0 ∧
      (Erdos634.Ladder.isoAff g).linear (mkPt (-(ev 1)) (ev 0)) = mkPt 0 1 := by
  have hev0 : ev ≠ 0 := by
    intro h; rw [h] at hev2; simp at hev2
  have hτ0 : cross ev (D₀.target.pts (τ 0) - (D₀.target.pts (τ 0))) = 0 := by simp [cross]
  obtain ⟨D, g, L', ax, ay, hL', hdistL, hD, hg0, hg1, S, hgT⟩ := frame_any m k hm1 hmk hco D₀ hMod τ
  have hLL : L' = L := by
    rw [← hdistL, dist_eq_norm, hτ1]
    have hn : ‖ev‖ = 1 := by
      have := Erdos634.Geometry.norm_sq_coords ev
      nlinarith [norm_nonneg ev]
    simp [norm_smul, hn, abs_of_pos hL]
  have hg1' : g (D₀.target.pts (τ 0) + L • ev) = mkPt L 0 := by
    rw [← hτ1]; rw [hLL] at hg1; exact hg1
  have hgl := g_on_line g hL hg0 hg1'
  set u : ℝ := 0 with hu
  have hgU : ∀ t : ℝ, g ((D₀.target.pts (τ 0)) + t • ev) = mkPt (u + t) 0 := by
    intro t; rw [hu, zero_add]; exact hgl t
  -- the third vertex is strictly on the left
  have hpmem : ∀ i, D₀.target.pts i ∈ D₀.target.carrier := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
  have hτ2 : 0 < cross ev (D₀.target.pts (τ 2) - (D₀.target.pts (τ 0))) := by
    rcases lt_or_eq_of_le (hside _ (hpmem (τ 2))) with h | h
    · exact h
    · exfalso
      refine two_vertices_on_line D₀.target (crossL ev) (cross ev (D₀.target.pts (τ 0))) (crossL_ne_zero hev0) (fun i => ?_)
      have hcr : ∀ y, cross ev (y - (D₀.target.pts (τ 0))) = cross ev y - cross ev (D₀.target.pts (τ 0)) := fun y => cross_sub_right ev y (D₀.target.pts (τ 0))
      have h0 : cross ev (D₀.target.pts (τ 0)) = cross ev (D₀.target.pts (τ 0)) := rfl
      have h1 : cross ev (D₀.target.pts (τ 1)) = cross ev (D₀.target.pts (τ 0)) := by
        rw [hτ1]; have : cross ev (D₀.target.pts (τ 0) + L • ev) = cross ev (D₀.target.pts (τ 0)) := by
          simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [this, h0]
      have h2 : cross ev (D₀.target.pts (τ 2)) = cross ev (D₀.target.pts (τ 0)) := by have := h.symm; rw [hcr] at this; linarith
      have hcov : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      rw [crossL_apply]
      rcases hcov (τ.symm i) with hj | hj | hj
      · have : i = τ 0 := by rw [← hj, Equiv.apply_symm_apply]
        rw [this]
      · have : i = τ 1 := by rw [← hj, Equiv.apply_symm_apply]
        rw [this]; exact h1
      · have : i = τ 2 := by rw [← hj, Equiv.apply_symm_apply]
        rw [this]; exact h2
  -- coordinates of the image of the unit normal
  have dsq : ∀ p q : Plane, dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    intro p q
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [Real.dist_eq, sq_abs]
  set J : Plane := mkPt (-(ev 1)) (ev 0) with hJ
  have hJ0 : (J 0 = -(ev 1)) ∧ (J 1 = ev 0) := ⟨by simp [hJ], by simp [hJ]⟩
  have hgU0 : g (D₀.target.pts (τ 0)) = mkPt u 0 := by have := hgU 0; rw [zero_smul, add_zero] at this; rw [this]; exact mkPt_congr (by ring) rfl
  have hgU1 : g ((D₀.target.pts (τ 0)) + ev) = mkPt (u + 1) 0 := by have := hgU 1; rw [one_smul] at this; exact this
  set q : Plane := g ((D₀.target.pts (τ 0)) + J) with hq
  have hd1 : dist q (g (D₀.target.pts (τ 0))) ^ 2 = 1 := by
    rw [hq, g.dist_eq, dsq]; simp [hJ0, add_sub_cancel_left]; nlinarith [hev2]
  have hd2 : dist q (g ((D₀.target.pts (τ 0)) + ev)) ^ 2 = 2 := by
    rw [hq, g.dist_eq, dsq]; simp [hJ0]; nlinarith [hev2]
  rw [dsq, hgU0] at hd1
  rw [dsq, hgU1] at hd2
  simp only [mkPt_zero, mkPt_one] at hd1 hd2
  have hq0 : q 0 = u := by linear_combination (1 / 2 : ℝ) * hd1 - (1 / 2 : ℝ) * hd2
  have hq1sq : (q 1) ^ 2 = 1 := by rw [hq0] at hd1; linear_combination hd1
  -- linear part
  have hFg : ∀ z : Plane, g ((D₀.target.pts (τ 0)) + z) = (Erdos634.Ladder.isoAff g).linear z + g (D₀.target.pts (τ 0)) := by
    intro z
    have := (Erdos634.Ladder.isoAff g).map_vadd (D₀.target.pts (τ 0)) z
    simpa [vadd_eq_add, add_comm] using this
  have hAev : (Erdos634.Ladder.isoAff g).linear ev = mkPt 1 0 := by
    have h := hFg ev
    rw [hgU1, hgU0] at h
    have h2 : (Erdos634.Ladder.isoAff g).linear ev = mkPt (u + 1) 0 - mkPt u 0 := eq_sub_of_add_eq h.symm
    rw [h2]
    apply plane_ext <;> simp
  have hAJ : (Erdos634.Ladder.isoAff g).linear J = mkPt 0 (q 1) := by
    have h := hFg J
    rw [← hq, hgU0] at h
    have h2 : (Erdos634.Ladder.isoAff g).linear J = q - mkPt u 0 := eq_sub_of_add_eq h.symm
    rw [h2]
    apply plane_ext
    · simp [hq0]
    · simp
  have hori : ∀ z : Plane, (g ((D₀.target.pts (τ 0)) + z)) 1 = cross ev z * q 1 := by
    intro z
    have hz := decomp_unit hev2 z
    rw [hFg]
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, hAev]
    show ((_ : ℝ) • mkPt 1 0 + (cross ev z) • (Erdos634.Ladder.isoAff g).linear J + g (D₀.target.pts (τ 0))) 1 = _
    rw [hAJ, hgU0]
    simp [mkPt_one]
  have hay2 : D.target.pts 2 = mkPt ax ay := by rw [S.tgt]; rfl
  have hgτ2 : g (D₀.target.pts (τ 2)) = mkPt ax ay := by rw [hgT (τ 2), Equiv.symm_apply_apply, hay2]
  have hq1 : q 1 = 1 := by
    have h := hori (D₀.target.pts (τ 2) - (D₀.target.pts (τ 0)))
    rw [add_sub_cancel, hgτ2] at h
    simp only [mkPt_one] at h
    have hay := S.hay
    have hpos : 0 < q 1 := by
      by_contra hneg; push_neg at hneg
      nlinarith [mul_nonneg hτ2.le (neg_nonneg.mpr hneg)]
    nlinarith [hq1sq]
  refine ⟨D, g, L', ax, ay, S, hLL, hD, fun t => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hgU t; rw [hu, zero_add] at this; exact this
  · intro z; rw [hori, hq1, mul_one]
  · rintro p ⟨i, rfl⟩; exact ⟨τ.symm i, (hgT i).symm⟩
  · rintro p ⟨i, hi⟩
    refine ⟨τ i, g.injective ?_⟩
    rw [hgT (τ i), Equiv.symm_apply_apply, hi]
  · exact hAev
  · rw [hAJ, hq1]


end Erdos634.Draft.BRPFW4
