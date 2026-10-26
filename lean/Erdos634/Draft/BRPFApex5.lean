import Mathlib
import Erdos634.Draft.BRPFApex4
import Erdos634.Draft.BRPFW4S7Wit
import Erdos634.Draft.BRPFCInst

/-!
# BRPFApex5: the apex fan of the isosceles-beta triangle, oriented case  (NOTE/UNAUDITED)
Credit: Michael Beeson and Rosu (Theorem 37 proof), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
`apex_oriented`: with the legs `BP`, `BQ` oriented so that `cross (P - B) (Q - B) > 0`, the printed end hypothesis at the apex `B` holds for the leg `BP` or for the leg `BQ`.
`iso_apex_angle`: the apex angle of the triangle `(k^3, k^3, m (3 k^2 - m^2))` at the vertex opposite the base is `3 alpha`.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

theorem iso_apex_angle (T : Erdos634.Geometry.Tri) (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k) (τ : Equiv.Perm (Fin 3))
    (h1 : dist (T.pts (τ 1)) (T.pts (τ 2)) = (k : ℝ) ^ 3) (h2 : dist (T.pts (τ 2)) (T.pts (τ 0)) = (k : ℝ) ^ 3)
    (h3 : dist (T.pts (τ 0)) (T.pts (τ 1)) = (m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2)) :
    T.angleAt (τ 2) = 3 * alphaT m k := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmk' : (m : ℝ) < k := by exact_mod_cast hmk
  have hY : 0 < (m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) := by
    have : 0 < 3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by nlinarith
    positivity
  have n01 : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  have n02 : τ 0 ≠ τ 2 := τ.injective.ne (by decide)
  have n12 : τ 1 ≠ τ 2 := τ.injective.ne (by decide)
  have B0 : T.angleAt (τ 0) = betaT m k := by
    rw [angleAt_eq_corner _ _ (τ 1) (τ 2) n01 n02 n12]
    have hc := cosAng_eq' (T.pts (τ 1)) (T.pts (τ 0)) (T.pts (τ 2)) ((m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2)) ((k : ℝ) ^ 3)
      ((k : ℝ) ^ 3) ((m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) / (2 * (k : ℝ) ^ 3)) ((dist_comm _ _).trans h3) h2 h1 hY
      (by positivity) (by field_simp; ring)
    exact Real.injOn_cos (cornerAngle_mem' _ _ _) (betaT_mem_gen m k) (hc.trans (cos_betaT_gen m k hm hmk).symm)
  have B1 : T.angleAt (τ 1) = betaT m k := by
    rw [angleAt_eq_corner _ _ (τ 2) (τ 0) n12 n01.symm n02.symm]
    have hc := cosAng_eq' (T.pts (τ 2)) (T.pts (τ 1)) (T.pts (τ 0)) ((k : ℝ) ^ 3) ((m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2))
      ((k : ℝ) ^ 3) ((m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2) / (2 * (k : ℝ) ^ 3)) ((dist_comm _ _).trans h1) h3 h2
      (by positivity) hY (by field_simp; ring)
    exact Real.injOn_cos (cornerAngle_mem' _ _ _) (betaT_mem_gen m k) (hc.trans (cos_betaT_gen m k hm hmk).symm)
  have hs := Erdos634.Draft.LaczFormal.angleAt_sum T
  have hperm : ∀ f : Fin 3 → ℝ, f (τ 0) + f (τ 1) + f (τ 2) = f 0 + f 1 + f 2 := by
    intro f
    have := Equiv.sum_comp τ f
    simpa [Fin.sum_univ_three] using this
  have := hperm (fun j => T.angleAt j)
  simp only at this
  have hrel := rel_gen m k
  linarith

theorem sin_nonneg_imp {x : ℝ} (h1 : -Real.pi < x) (h2 : x < Real.pi) (h : 0 ≤ Real.sin x) : 0 ≤ x := by
  by_contra hx
  push_neg at hx
  have := (sin_neg_iff_of_mem h1 h2).2 hx
  linarith

set_option maxHeartbeats 4000000 in
theorem apex_oriented (D₀ : CongruentDissection N) (m k : ℕ) (hm : 1 ≤ m) (hmk : m < k)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (τ : Equiv.Perm (Fin 3))
    (h1 : dist (D₀.target.pts (τ 1)) (D₀.target.pts (τ 2)) = (k : ℝ) ^ 3)
    (h2 : dist (D₀.target.pts (τ 2)) (D₀.target.pts (τ 0)) = (k : ℝ) ^ 3)
    (h3 : dist (D₀.target.pts (τ 0)) (D₀.target.pts (τ 1)) = (m : ℝ) * (3 * (k : ℝ) ^ 2 - (m : ℝ) ^ 2))
    (hs : 0 < cross (D₀.target.pts (τ 0) - D₀.target.pts (τ 2)) (D₀.target.pts (τ 1) - D₀.target.pts (τ 2))) :
    ApexEnd D₀ k m (D₀.target.pts (τ 2)) (((1 : ℝ) / (k : ℝ) ^ 3) • (D₀.target.pts (τ 0) - D₀.target.pts (τ 2))) ∨
    ApexEnd D₀ k m (D₀.target.pts (τ 2)) (((1 : ℝ) / (k : ℝ) ^ 3) • (D₀.target.pts (τ 1) - D₀.target.pts (τ 2))) := by
  have hα := alphaT_pos_gen m k hm hmk
  have hβ := betaT_pos_gen m k hm hmk
  have hrel := rel_gen m k
  have hpi := Real.pi_pos
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk3 : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
  set T := D₀.target with hT
  set B := T.pts (τ 2) with hB
  set P := T.pts (τ 0) with hP
  set Q := T.pts (τ 1) with hQ
  set ev : Plane := ((1 : ℝ) / (k : ℝ) ^ 3) • (P - B) with hev
  set dC : Plane := ((1 : ℝ) / (k : ℝ) ^ 3) • (Q - B) with hdC
  have hPB : ‖P - B‖ = (k : ℝ) ^ 3 := by
    rw [← dist_eq_norm, dist_comm]; exact h2
  have hQB : ‖Q - B‖ = (k : ℝ) ^ 3 := by
    rw [← dist_eq_norm]; exact h1
  have hnev : ‖ev‖ = 1 := by
    rw [hev, norm_smul, hPB, Real.norm_of_nonneg (by positivity)]; field_simp
  have hndC : ‖dC‖ = 1 := by
    rw [hdC, norm_smul, hQB, Real.norm_of_nonneg (by positivity)]; field_simp
  have hev2 : ev 0 ^ 2 + ev 1 ^ 2 = 1 := by
    have := Erdos634.Geometry.norm_sq_coords ev
    rw [hnev] at this; linarith
  have hang := iso_apex_angle T m k hm hmk τ h1 h2 h3
  -- the frame
  set φ : Plane ≃ᵃⁱ[ℝ] Plane := (frameIso B ev hev2).toRealAffineIsometryEquiv with hφ
  have hφx : ∀ x, φ x = frameIso B ev hev2 x := fun x => rfl
  have hφB : φ B = 0 := by rw [hφx]; exact frameIso_zero B ev hev2
  have hlin : ∀ v : Plane, φ.linearIsometryEquiv v = φ (v + B) := by
    intro v
    have := φ.map_vadd B v
    rw [hφB] at this
    simpa [vadd_eq_add, add_comm] using this.symm
  have hlinev : φ.linearIsometryEquiv ev = mkPt 1 0 := by
    rw [hlin, hφx]
    apply Erdos634.MarchInduction.plane_ext
    · simp only [frameIso_fst, PiLp.add_apply, add_sub_cancel_right, mkPt_zero]; linear_combination hev2
    · simp only [frameIso_snd, add_sub_cancel_right, mkPt_one]; simp [cross]; ring
  set D := isoCD φ D₀ with hD
  have hDpts : ∀ i j, (D.tile i).pts j = φ ((D₀.tile i).pts j) := fun i j => rfl
  have hDmod : D.model = D₀.model := rfl
  -- the unit vector of the second leg in the frame
  set dC' : Plane := φ.linearIsometryEquiv dC with hdC'
  have hdC'x : dC' = φ (dC + B) := hlin dC
  have hdC'1 : dC' 1 = cross ev dC := by rw [hdC'x, hφx, frameIso_snd]; simp
  have hcrossP : cross ev (P - B) = 0 := by
    rw [hev, cross_smul_left]; simp
  have hcrossQ : cross ev (Q - B) = ((1 : ℝ) / (k : ℝ) ^ 3) * cross (P - B) (Q - B) := by
    rw [hev, cross_smul_left]
  have hdC1pos : 0 ≤ dC' 1 := by
    rw [hdC'1, hdC]
    have : cross ev (((1 : ℝ) / (k : ℝ) ^ 3) • (Q - B)) = ((1 : ℝ) / (k : ℝ) ^ 3) * cross ev (Q - B) := by
      simp [cross]; ring
    rw [this, hcrossQ]; positivity
  have hndC' : ‖dC'‖ = 1 := by
    rw [← hndC]; exact φ.linearIsometryEquiv.norm_map dC
  have hdC'0 : dC' ≠ 0 := by
    intro h; rw [h] at hndC'; simp at hndC'
  -- the polar angle of dC'
  have hpdC : pol dC' = 3 * alphaT m k := by
    have hcos : Real.cos (3 * alphaT m k) = dC' 0 := by
      rw [← hang]
      have hae : T.angleAt (τ 2) = InnerProductGeometry.angle (P - B) (Q - B) := by
        rw [angleAt_eq_corner T (τ 2) (τ 0) (τ 1) (τ.injective.ne (by decide)).symm (τ.injective.ne (by decide)).symm
          (τ.injective.ne (by decide))]
        rfl
      rw [hae, InnerProductGeometry.cos_angle, hPB, hQB, hdC'x, hφx, frameIso_fst]
      simp only [PiLp.add_apply, add_sub_cancel_right, hev, hdC, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
      have := Erdos634.Geometry.inner_coords (P - B) (Q - B)
      rw [this]
      simp only [PiLp.sub_apply]
      field_simp
    unfold pol
    rw [hndC', div_one, ← hcos]
    exact Real.arccos_cos (by linarith) (by linarith)
  -- all points of the target are on the left of the first leg and on the right of the second leg
  have hside : ∀ y ∈ T.carrier, 0 ≤ cross ev (y - B) := by
    apply Erdos634.Draft.BRPFW4S7.side_halfplane T ev B
    intro i
    obtain ⟨j, rfl⟩ := τ.surjective i
    have c0 : 0 ≤ cross ev (T.pts (τ 0) - B) := by rw [← hP, hcrossP]
    have c1 : 0 ≤ cross ev (T.pts (τ 1) - B) := by
      rw [← hQ, hcrossQ]; positivity
    have c2 : 0 ≤ cross ev (T.pts (τ 2) - B) := by rw [← hB]; simp [cross]
    fin_cases j
    · exact c0
    · exact c1
    · exact c2
  have hcrQP : cross (Q - B) (P - B) = - cross (P - B) (Q - B) := by simp [cross]; ring
  have hsideC : ∀ y ∈ T.carrier, 0 ≤ cross (-dC) (y - B) := by
    apply Erdos634.Draft.BRPFW4S7.side_halfplane T (-dC) B
    intro i
    obtain ⟨j, rfl⟩ := τ.surjective i
    have c0 : 0 ≤ cross (-dC) (T.pts (τ 0) - B) := by
      rw [← hP, hdC, cross_neg_left, cross_smul_left, hcrQP]
      have : 0 < ((1 : ℝ) / (k : ℝ) ^ 3) := by positivity
      nlinarith
    have c1 : 0 ≤ cross (-dC) (T.pts (τ 1) - B) := by
      rw [← hQ, hdC, cross_neg_left, cross_smul_left, cross_self]; simp
    have c2 : 0 ≤ cross (-dC) (T.pts (τ 2) - B) := by rw [← hB]; simp [cross]
    fin_cases j
    · exact c0
    · exact c1
    · exact c2
  have hy : ∀ i j, 0 ≤ ((D.tile i).pts j) 1 := by
    intro i j
    rw [hDpts, hφx, frameIso_snd]
    exact hside _ (Erdos634.Geometry.tile_subset_target D₀.toDissection i
      (subset_convexHull ℝ _ ⟨j, rfl⟩))
  have hcone : ∀ i j, (D.tile i).pts j ≠ 0 → pol ((D.tile i).pts j) ≤ 3 * alphaT m k := by
    intro i j hne
    have hx : (D₀.tile i).pts j ∈ T.carrier :=
      Erdos634.Geometry.tile_subset_target D₀.toDissection i (subset_convexHull ℝ _ ⟨j, rfl⟩)
    have hcr : 0 ≤ cross ((D.tile i).pts j) dC' := by
      rw [hDpts, hdC'x, hφx, hφx, frameIso_cross]
      have := hsideC _ hx
      rw [cross_neg_left] at this
      have h' : cross ((D₀.tile i).pts j - B) (dC + B - B) = cross ((D₀.tile i).pts j - B) dC := by
        rw [add_sub_cancel_right]
      rw [h']
      have h'' : cross dC ((D₀.tile i).pts j - B) = - cross ((D₀.tile i).pts j - B) dC := by simp [cross]; ring
      rw [h''] at this; linarith
    have hpc := pol_cross hne hdC'0 (hy i j) hdC1pos
    have hpc2 : cross ((D.tile i).pts j) dC' =
        ‖(D.tile i).pts j‖ * 1 * Real.sin (3 * alphaT m k - pol ((D.tile i).pts j)) := by
      rw [hpc, hndC', hpdC]
    have hzn := norm_pos_of_ne hne
    have hsin : 0 ≤ Real.sin (3 * alphaT m k - pol ((D.tile i).pts j)) := by
      by_contra hneg
      push_neg at hneg
      have := mul_neg_of_pos_of_neg hzn hneg
      rw [hpc2] at hcr
      linarith
    obtain ⟨p0, p1⟩ := pol_mem (x := (D.tile i).pts j)
    have := sin_nonneg_imp (x := 3 * alphaT m k - pol ((D.tile i).pts j)) (by linarith) (by linarith) hsin
    linarith
  obtain ⟨t1, t2, t3, h12, h13, h23, a1, a2, a3, -⟩ := apex_tiles D₀ m k hm hmk hMod (τ 2) hang
  have hA' : ∀ t, (D₀.tile t).localAngle B = alphaT m k → (D.tile t).localAngle 0 = alphaT m k := by
    intro t ha
    obtain ⟨kk, hkk⟩ := Erdos634.Draft.BRPFW4.vertex_of_angle (D := D₀) (i := t) (P := B)
      (by rw [ha]; exact hα.ne') (by rw [ha]; linarith)
    have := isoCD_localAngle φ D₀ t kk
    rw [hkk, hφB] at this
    exact this.trans ha
  have core := apex_core D m k hm hmk hMod hy hcone t1 t2 t3 h12 h13 h23 (hA' _ a1) (hA' _ a2) (hA' _ a3) dC' hdC'0 hdC1pos hpdC
  rcases core with hA | hC
  · left
    exact apexEnd_pullback φ D₀ k m B ev (by rw [hφB, hlinev]; exact hA)
  · right
    exact apexEnd_pullback φ D₀ k m B dC (by rw [hφB]; exact hC)

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.iso_apex_angle

#print axioms Erdos634.Draft.BRPFW4.apex_oriented
