import Mathlib
import Erdos634.Draft.BRPFW4L34e5

/-!
Credit: Michael Beeson and Rosu (Lemma 34, Section 11: `gcd(m,k) = 1`), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, Lemma 34 controls e6: `gcd(m, k) = 1` is NEEDED  (NOTE/UNAUDITED)
`coprime_control_99`: `D4` = the 99-tiling scaled by `1/16 * 4`, i.e. `D99s` scaled by 4: its tile is `(8, 12, 16) = (k m, k^2 - m^2, k^2)` with `k = 4`, `m = 2` (NOT coprime, `gcd = 2`).  On its base `[(0,0),(132,0)]`
every hypothesis of `PrintedL34` other than `Nat.Coprime m k` holds (sides, alpha irrational, no gamma at a vertex, unit vector, both ends vertices, `L > 0`, both end hypotheses vacuously at the two beta corners), and the
conclusion (a run of at least `k = 4` `c` edges of length `k^2 = 16`) FAILS: the base of the 99-tiling carries at most two consecutive `c` edges (`base_c_only2`, `decide` on the vertex data).
So `Coprime` is essential for the conclusion `k <= n`: for a non-coprime pair the scaled coprime statement only gives `n >= k / gcd(m, k)` (the lemma for the tile `(k' m', ...)`, `k = d k'`, scaled by `d^2`); that weaker form is not formalized.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Erdos634.BaseBetaTargetCoord Erdos634.Draft.BRPFW4S7
  Erdos634.Draft.FluxCWitness99 Erdos634.Draft.FluxGridWitness Erdos634.Tiling99Bridge Erdos634.Realizable

set_option maxHeartbeats 1600000
set_option maxRecDepth 8000

namespace Erdos634.Draft.BRPFW4

noncomputable def D4 : CongruentDissection Tiling99.tiles.length := scaleDissection 0 4 (by norm_num) D99s

theorem h4 (x : Plane) : homothetyEquiv 0 4 (by norm_num) x = (4 : ℝ) • x := by
  rw [homothetyEquiv_apply, AffineMap.homothety_apply]; simp

theorem D4_tile_pts (i : Fin Tiling99.tiles.length) (k : Fin 3) : (D4.tile i).pts k = (4 : ℝ) • (D99s.tile i).pts k := by
  show homothetyEquiv 0 4 (by norm_num) ((D99s.tile i).pts k) = _
  exact h4 _

theorem D4_target_pts (k : Fin 3) : D4.target.pts k = (4 : ℝ) • D99s.target.pts k := by
  show homothetyEquiv 0 4 (by norm_num) (D99s.target.pts k) = _
  exact h4 _

theorem smul4_inj {x y : Plane} (h : (4 : ℝ) • x = (4 : ℝ) • y) : x = y := by
  have := congrArg (fun z => (1 / 4 : ℝ) • z) h
  simpa [smul_smul] using this

theorem D4_localAngle (t : Fin Tiling99.tiles.length) (k : Fin 3) :
    (D4.tile t).localAngle ((D4.tile t).pts k) = (D99s.tile t).localAngle ((D99s.tile t).pts k) := by
  rw [Tri.localAngle_vertex, Tri.localAngle_vertex]
  show cornerAngle (homothetyEquiv 0 4 (by norm_num) ((D99s.tile t).pts (k + 1)))
      (homothetyEquiv 0 4 (by norm_num) ((D99s.tile t).pts k)) (homothetyEquiv 0 4 (by norm_num) ((D99s.tile t).pts (k + 2))) = _
  exact Erdos634.Draft.ThmDRun.angle_homothety _ _ _ (by norm_num) _ _ _

theorem hasV_D4 {t : Fin Tiling99.tiles.length} {A B W : Plane} (h : HasV D4 t A B W) :
    HasV D99s t ((1 / 4 : ℝ) • A) ((1 / 4 : ℝ) • B) ((1 / 4 : ℝ) • W) := by
  obtain ⟨k, m, j, hkm, hkj, hmj, hk, hm, hj⟩ := h
  rw [D4_tile_pts] at hk hm hj
  refine ⟨k, m, j, hkm, hkj, hmj, ?_, ?_, ?_⟩
  · rw [← hk]; simp [smul_smul]
  · rw [← hm]; simp [smul_smul]
  · rw [← hj]; simp [smul_smul]

theorem betaT24 : betaT 2 4 = betaT 1 2 := by
  show modelBeta ((2 : ℕ) : ℝ) ((4 : ℕ) : ℝ) = modelBeta ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ)
  unfold modelBeta baseLen Nq
  congr 1; norm_num

theorem alphaT24 : alphaT 2 4 = alphaT 1 2 := by
  show modelAlpha ((2 : ℕ) : ℝ) ((4 : ℕ) : ℝ) = modelAlpha ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ)
  unfold modelAlpha
  have := betaT24
  change modelBeta ((2 : ℕ) : ℝ) ((4 : ℕ) : ℝ) = modelBeta ((1 : ℕ) : ℝ) ((2 : ℕ) : ℝ) at this
  rw [this]

theorem gammaT24 : gammaT 2 4 = gammaT 1 2 := by
  unfold gammaT; rw [alphaT24, betaT24]

/-! ### the base of the 99-tiling has at most two consecutive `c` edges -/

theorem base_c_only2 : ∀ (i : Fin Tiling99.tiles.length) (j k : Fin 3),
    ((vertexOf (Tiling99.tiles[i.val]) j).2.2 = (0, 0) ∧ (vertexOf (Tiling99.tiles[i.val]) k).2.2 = (0, 0) ∧
      (vertexOf (Tiling99.tiles[i.val]) k).1 = (vertexOf (Tiling99.tiles[i.val]) j).1 + 64 ∧
      (vertexOf (Tiling99.tiles[i.val]) k).2.1 = (vertexOf (Tiling99.tiles[i.val]) j).2.1) →
    (((vertexOf (Tiling99.tiles[i.val]) j).1 = 400 ∨ (vertexOf (Tiling99.tiles[i.val]) j).1 = 464) ∧
      (vertexOf (Tiling99.tiles[i.val]) j).2.1 = 0) := by
  decide

/-- a vertex of a tile of `D99s` lying on the axis `y = 0` has data `(a, b, 0, 0)` and `x = (a + b sqrt 15)/16` -/
theorem vert_axis (i : Fin Tiling99.tiles.length) (j : Fin 3) (x : ℝ) (h : (D99s.tile i).pts j = mkPt x 0) :
    ∃ a b : ℤ, vertexOf (Tiling99.tiles[i.val]) j = (a, b, 0, 0) ∧ x = ((a : ℝ) + (b : ℝ) * s15) / 16 := by
  obtain ⟨a, b, c, d, hv⟩ : ∃ a b c d : ℤ, vertexOf (Tiling99.tiles[i.val]) j = (a, b, c, d) := ⟨_, _, _, _, rfl⟩
  rw [tile_pt i j a b c d hv] at h
  have h0 := congrArg (fun p : Plane => p 0) h
  have h1 := congrArg (fun p : Plane => p 1) h
  simp only [mkPt, EuclideanSpace.equiv] at h0 h1
  simp at h0 h1
  have e2 : ((c : ℤ) : ℝ) + ((d : ℤ) : ℝ) * s15 = 0 := by linarith
  obtain ⟨u1, u2⟩ := int_sqrt15 _ _ e2
  subst u1; subst u2
  exact ⟨a, b, hv, by linarith⟩

theorem coprime_control_99 :
    (Erdos634.Draft.FDBBaseBetaE1.HasSides D4.model (((2 : ℕ) : ℝ) * ((4 : ℕ) : ℝ))
        (((4 : ℕ) : ℝ) ^ 2 - ((2 : ℕ) : ℝ) ^ 2) (((4 : ℕ) : ℝ) ^ 2) ∧
      ¬ (∃ q : ℚ, alphaT 2 4 = (q : ℝ) * Real.pi) ∧
      (∀ t (i : Fin 3), (D4.tile t).pts i ∈ Set.range D4.target.pts →
        (D4.tile t).localAngle ((D4.tile t).pts i) ≠ gammaT 2 4) ∧
      ‖eU‖ = 1 ∧ mkPt 0 0 ∈ Set.range D4.target.pts ∧ mkPt 0 0 + (132 : ℝ) • eU ∈ Set.range D4.target.pts ∧
      (0 : ℝ) < 132 ∧ (∀ y ∈ D4.target.carrier, 0 ≤ cross eU (y - mkPt 0 0)) ∧
      L34EndW D4 4 2 (mkPt 0 0) eU ∧ L34EndE D4 4 2 (mkPt 0 0) eU 132) ∧
    ¬ Nat.Coprime 2 4 ∧
    ¬ ∃ (u : ℝ) (n : ℕ), 0 ≤ u ∧ u + (n : ℝ) * ((4 : ℕ) : ℝ) ^ 2 ≤ 132 ∧ 4 ≤ n ∧
      CRun D4 (((4 : ℕ) : ℝ) ^ 2) (mkPt 0 0 + u • eU) eU n := by
  have hs := s15_pos
  have hP0 : D4.target.pts 0 = mkPt 0 0 := by
    rw [D4_target_pts, D99s_target0]; apply s7_ext <;> simp [mkPt]
  have hP1 : D4.target.pts 1 = mkPt 0 0 + (132 : ℝ) • eU := by
    rw [D4_target_pts, D99s_target1]; apply s7_ext <;> simp [eU, mkPt] <;> norm_num
  refine ⟨⟨?_, alphaT_irr 2 4 (by norm_num) (by norm_num), ?_, norm_eU, ⟨0, hP0⟩, ⟨1, hP1⟩, by norm_num, ?_, ?_, ?_⟩,
    by decide, ?_⟩
  · obtain ⟨τ, h1, h2, h3⟩ := hasSides_model
    refine ⟨τ, ?_, ?_, ?_⟩
    · show dist (homothetyEquiv 0 4 (by norm_num) (D99s.model.pts (τ 1))) (homothetyEquiv 0 4 (by norm_num) (D99s.model.pts (τ 2))) = _
      rw [homothetyEquiv_dist, h1]; push_cast; norm_num
    · show dist (homothetyEquiv 0 4 (by norm_num) (D99s.model.pts (τ 2))) (homothetyEquiv 0 4 (by norm_num) (D99s.model.pts (τ 0))) = _
      rw [homothetyEquiv_dist, h2]; push_cast; norm_num
    · show dist (homothetyEquiv 0 4 (by norm_num) (D99s.model.pts (τ 0))) (homothetyEquiv 0 4 (by norm_num) (D99s.model.pts (τ 1))) = _
      rw [homothetyEquiv_dist, h3]; push_cast; norm_num
  · intro t i hmem
    obtain ⟨j, hj⟩ := hmem
    rw [D4_target_pts, D4_tile_pts] at hj
    have hj' := smul4_inj hj
    have := hnoG t i ⟨j, hj'⟩
    rw [D4_localAngle, gammaT24]; exact this
  · intro y hy
    have hcar : D4.target.carrier = (homothetyEquiv 0 4 (by norm_num)) '' D99s.target.carrier :=
      Erdos634.DissectionMap.mapTri_carrier _ _
    rw [hcar] at hy
    obtain ⟨y0, hy0, rfl⟩ := hy
    have := hside 0 y0 hy0
    rw [cross_eU] at this ⊢
    show 0 ≤ ((homothetyEquiv 0 4 (by norm_num)) y0 - mkPt 0 0) 1
    rw [h4]; simp [mkPt] at this ⊢; linarith
  · intro i₀ E W hV hd hE hα
    exfalso
    obtain ⟨k0, m0, j0, -, -, -, hk0, -, -⟩ := hV
    have hk0o := hk0
    rw [D4_tile_pts] at hk0
    have hk0' : (D99s.tile i₀).pts k0 = D99s.target.pts 0 := by
      rw [D99s_target0]; apply smul4_inj
      rw [hk0]; apply s7_ext <;> simp [mkPt]
    have hang : D99s.target.angleAt 0 = β44 := by rw [target_angleAt]; exact t99_angle0
    apply no_alpha_corner99 0 hang i₀
    rw [← hk0', ← D4_localAngle, hk0o, hα, alphaT24, alphaT_eq]
  · intro i₀ E W hV hd hE hα
    exfalso
    obtain ⟨k0, m0, j0, -, -, -, hk0, -, -⟩ := hV
    have hk0o := hk0
    rw [D4_tile_pts] at hk0
    have hk0' : (D99s.tile i₀).pts k0 = D99s.target.pts 1 := by
      apply smul4_inj
      rw [hk0, ← D4_target_pts, hP1]
    have hang : D99s.target.angleAt 1 = β44 := by rw [target_angleAt]; exact t99_angle1
    apply no_alpha_corner99 1 hang i₀
    rw [← hk0', ← D4_localAngle, hk0o, hα, alphaT24, alphaT_eq]
  · rintro ⟨u, n, hu, hun, hn, t, ht⟩
    -- three consecutive c edges of the scaled base
    have hc : ((((4 : ℕ) : ℝ)) ^ 2) = 16 := by norm_num
    have key : ∀ i < 3, ∃ (j k : Fin 3) (a b : ℤ), vertexOf (Tiling99.tiles[(t i).val]) j = (a, b, 0, 0) ∧
        vertexOf (Tiling99.tiles[(t i).val]) k = (a + 64, b, 0, 0) ∧
        (u / 4 + 4 * (i : ℝ)) = ((a : ℝ) + (b : ℝ) * s15) / 16 := by
      intro i hi
      obtain ⟨W, hV, -⟩ := ht i (by omega)
      have hV' := hasV_D4 hV
      obtain ⟨j, k, j3, -, -, -, hj, hk, -⟩ := hV'
      have ex1 : (1 / 4 : ℝ) • (mkPt 0 0 + u • eU + ((i : ℝ) * (((4 : ℕ) : ℝ) ^ 2)) • eU) = mkPt (u / 4 + 4 * (i : ℝ)) 0 := by
        apply s7_ext <;> simp [eU, mkPt] <;> ring
      have ex2 : (1 / 4 : ℝ) • (mkPt 0 0 + u • eU + (((i : ℝ) + 1) * (((4 : ℕ) : ℝ) ^ 2)) • eU) = mkPt (u / 4 + 4 * (i : ℝ) + 4) 0 := by
        apply s7_ext <;> simp [eU, mkPt] <;> ring
      rw [ex1] at hj; rw [ex2] at hk
      obtain ⟨a, b, hva, hxa⟩ := vert_axis (t i) j _ hj
      obtain ⟨a', b', hvb, hxb⟩ := vert_axis (t i) k _ hk
      have e1 : ((a' - a - 64 : ℤ) : ℝ) + ((b' - b : ℤ) : ℝ) * s15 = 0 := by push_cast; linarith
      obtain ⟨u1, u2⟩ := int_sqrt15 _ _ e1
      refine ⟨j, k, a, b, hva, ?_, hxa⟩
      have : a' = a + 64 := by omega
      have : b' = b := by omega
      subst_vars; exact hvb
    obtain ⟨j0, k0, a0, b0, hv0, hw0, hx0⟩ := key 0 (by norm_num)
    obtain ⟨j1, k1, a1, b1, hv1, hw1, hx1⟩ := key 1 (by norm_num)
    obtain ⟨j2, k2, a2, b2, hv2, hw2, hx2⟩ := key 2 (by norm_num)
    have r0 := base_c_only2 (t 0) j0 k0 (by rw [hv0, hw0]; simp)
    have r1 := base_c_only2 (t 1) j1 k1 (by rw [hv1, hw1]; simp)
    have r2 := base_c_only2 (t 2) j2 k2 (by rw [hv2, hw2]; simp)
    rw [hv0] at r0; rw [hv1] at r1; rw [hv2] at r2
    simp only at r0 r1 r2
    -- consecutive positions: x_{i+1} = x_i + 4
    have s01 : ((a1 - a0 - 64 : ℤ) : ℝ) + ((b1 - b0 : ℤ) : ℝ) * s15 = 0 := by
      push_cast; simp at hx0 hx1; linarith
    have s12 : ((a2 - a1 - 64 : ℤ) : ℝ) + ((b2 - b1 : ℤ) : ℝ) * s15 = 0 := by
      push_cast; simp at hx1 hx2; linarith
    obtain ⟨v1, v2⟩ := int_sqrt15 _ _ s01
    obtain ⟨v3, v4⟩ := int_sqrt15 _ _ s12
    omega

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.coprime_control_99
