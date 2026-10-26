import Mathlib
import Erdos634.Draft.BRPFW4Bridge4

/-!
Credit: Michael Beeson and Rosu (Lemma 33 and its Remark), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, blocker 2 (M3e): PRINTED Lemma 33 (any orientation of the run, any side of any target)  (NOTE/UNAUDITED)
`printedL33`: `PrintedL33` of `BRPFW4Def` (with the implicit hypotheses `S` is a side of `T` and `1 <= n` made explicit) from the lattice form `lemma33_interiorG2` and the normalising isometry `frame_any`.
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 800000

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG Erdos634.MarchInduction
  Erdos634.MarchSlots Erdos634.BaseBetaTargetCoord

theorem printedL33 : PrintedL33 := by
  intro N D₀ k m U ev j0 n hm1 hmk hco hMod hirr hnoγ hev hj0 hside hn1 hrun hnk hstop ht1 t0 X Y d hd ht0 hX hY hdist
  have hev2 : ev 0 ^ 2 + ev 1 ^ 2 = 1 := by
    have := Erdos634.Geometry.norm_sq_coords ev; rw [hev] at this; linarith
  have hj02 : j0 0 ^ 2 + j0 1 ^ 2 = 1 := by
    have := Erdos634.Geometry.norm_sq_coords j0; rw [hj0] at this; linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hc : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have hbpos : (0 : ℝ) < (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
    have : (m : ℝ) < k := by exact_mod_cast hmk
    have : (0 : ℝ) < m := by exact_mod_cast hm1
    nlinarith
  -- the first tile of the run
  obtain ⟨tr, htr⟩ := hrun
  obtain ⟨W0, hV0, -⟩ := htr 0 (by omega)
  have hV0' : HasV D₀ (tr 0) U (U + ((k : ℝ) ^ 2) • ev) W0 := by simpa using hV0
  have hUmem : U ∈ D₀.target.carrier := by
    obtain ⟨k0, m0, j0', -, -, -, hk0, hm0, -⟩ := hV0'
    rw [← hk0]; exact pts_mem_target' D₀ _ _
  have hQmem : U + ((k : ℝ) ^ 2) • ev ∈ D₀.target.carrier := by
    obtain ⟨k0, m0, j0', -, -, -, hk0, hm0, -⟩ := hV0'
    rw [← hm0]; exact pts_mem_target' D₀ _ _
  have hev0 : ev ≠ 0 := by
    intro h; rw [h] at hev; simp at hev
  have hUQ : U ≠ U + ((k : ℝ) ^ 2) • ev := by
    intro h
    have : ((k : ℝ) ^ 2) • ev = 0 := by
      have := congrArg (fun z => z - U) h
      simpa using this.symm
    rcases smul_eq_zero.mp this with h1 | h1
    · exact hc.ne' h1
    · exact hev0 h1
  have hcr1 : cross ev (U - U) = 0 := by simp [cross]
  have hcr2 : cross ev ((U + ((k : ℝ) ^ 2) • ev) - U) = 0 := by
    simp only [add_sub_cancel_left, cross, PiLp.smul_apply, smul_eq_mul]; ring
  obtain ⟨τ, L, hL, hτ1, hτ0⟩ := exists_side D₀.target hev2 hside hUmem hQmem hcr1 hcr2 hUQ
  obtain ⟨D, g, L', ax, ay, hL', hdistL, hD, hg0, hg1, S, hgT⟩ := frame_any m k hm1 hmk hco D₀ hMod τ
  have hLL : L' = L := by
    rw [← hdistL, dist_eq_norm, hτ1]
    simp [norm_smul, hev, abs_of_pos hL]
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
  have hgU0 : g U = lpG (m : ℝ) (k : ℝ) 1 u 0 0 := by
    have := hgU 0
    rw [zero_smul, add_zero] at this
    rw [this, base_lp]; exact mkPt_congr (by ring) rfl
  have hgUn : ∀ t : ℝ, g (U + (t * (k : ℝ) ^ 2) • ev) = lpG (m : ℝ) (k : ℝ) 1 u t 0 := by
    intro t; rw [hgU, base_lp]
  have C : CtxBase D m k (modelAlpha (m : ℝ) (k : ℝ)) (modelBeta (m : ℝ) (k : ℝ))
      (2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ)) L' ax ay 1 u := ⟨S, Or.inl rfl⟩
  have hεε : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hrel := S.hA.hrel
  have hγeq : gammaT m k = 2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ) := by
    unfold gammaT alphaT betaT; linarith
  -- the run in lattice coordinates
  have hcr : ∀ i : ℕ, i < n → ∃ (t : Fin N) (kk mm : Fin 3), kk ≠ mm ∧
      (D.tile t).pts kk = lpG (m : ℝ) (k : ℝ) 1 u (i : ℝ) 0 ∧
      (D.tile t).pts mm = lpG (m : ℝ) (k : ℝ) 1 u ((i : ℝ) + 1) 0 := by
    intro i hi
    obtain ⟨W, hVi, -⟩ := htr i hi
    obtain ⟨kk, mm, jj, hkm, -, -, hk, hm, -⟩ := hasV_transport g hD hVi
    exact ⟨tr i, kk, mm, hkm, by rw [hk, hgUn], by rw [hm, hgUn]⟩
  have hmem : ∀ i : ℕ, i ≤ n → lpG (m : ℝ) (k : ℝ) 1 u (i : ℝ) 0 ∈ D.target.carrier := by
    intro i hi
    rcases Nat.lt_or_ge i n with h | h
    · obtain ⟨t, kk, mm, -, hk, -⟩ := hcr i h
      rw [← hk]; exact pts_mem_target' D _ _
    · have hin : i = n := le_antisymm hi h
      subst hin
      obtain ⟨t, kk, mm, -, -, hm⟩ := hcr (i - 1) (by omega)
      have : (((i - 1 : ℕ) : ℝ) + 1) = (i : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
      rw [this] at hm
      rw [← hm]; exact pts_mem_target' D _ _
  have hmemx : ∀ i : ℕ, i ≤ n → 0 ≤ u + (i : ℝ) * (k : ℝ) ^ 2 ∧ u + (i : ℝ) * (k : ℝ) ^ 2 ≤ L' := by
    intro i hi
    have := hmem i hi
    rw [base_lp] at this
    exact S.base_range this
  -- T_1 = Delta_{0,0}, the third vertex of T_1
  obtain ⟨hcross1, t1, hV1, hα1⟩ := ht1
  have hV1D := hasV_transport g hD hV1
  have hlat1 : HasV D t1 (lpG (m : ℝ) (k : ℝ) 1 u 0 0) (lpG (m : ℝ) (k : ℝ) 1 u (0 + 1) 0)
      (lpG (m : ℝ) (k : ℝ) 1 u 0 (0 + 1)) := by
    obtain ⟨k1, m1, j1, hkm1, hkj1, hmj1, hk1, hm1', hj1⟩ := hV1
    have hk1' : (D.tile t1).pts k1 = lpG (m : ℝ) (k : ℝ) 1 u 0 0 := by rw [hD, hk1, hgU0]
    have hm1'' : (D.tile t1).pts m1 = lpG (m : ℝ) (k : ℝ) 1 u (0 + 1) 0 := by
      rw [hD, hm1', ← hgUn (0 + 1)]; congr 2; simp
    have hα1D : (D.tile t1).localAngle ((D.tile t1).pts k1) = modelAlpha (m : ℝ) (k : ℝ) := by
      rw [localAngle_transport g hD, hk1]; exact hα1
    exact hasV_of_alpha_c_edge C hkm1 hk1' hm1'' hα1D
  have hb1 : g (U + ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) • j0) = lpG (m : ℝ) (k : ℝ) 1 u 0 (0 + 1) := by
    have h2 := hV1D
    rw [hgU0] at h2
    have e2 : g (U + ((k : ℝ) ^ 2) • ev) = lpG (m : ℝ) (k : ℝ) 1 u (0 + 1) 0 := by
      rw [← hgUn (0 + 1)]; congr 2; simp
    rw [e2] at h2
    exact hasV_third_eq h2 hlat1
  have hT1 : UTG D (m : ℝ) (k : ℝ) 1 u 0 0 := ⟨t1, hlat1⟩
  -- interior points of the run are not vertices of T
  have hQnv : ∀ w : ℕ, 1 ≤ w → w < n → lpG (m : ℝ) (k : ℝ) 1 u (w : ℝ) 0 ∉ Set.range D.target.pts := by
    intro w hw1 hwn
    have h1 := hmemx (w - 1) (by omega)
    have h2 := hmemx (w + 1) (by omega)
    have hw : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by rw [Nat.cast_sub hw1]; simp
    rw [hw] at h1
    push_cast at h2
    have hx0 : 0 < u + (w : ℝ) * (k : ℝ) ^ 2 := by nlinarith [h1.1]
    have hxL : u + (w : ℝ) * (k : ℝ) ^ 2 < L' := by nlinarith [h2.2]
    rw [base_lp]
    exact (S.base_frontier hx0 hxL).2
  -- the sign of the west tile T_0
  have hFg : ∀ z : Plane, g (U + z) = (Erdos634.Ladder.isoAff g).linear z + g U := by
    intro z
    have := (Erdos634.Ladder.isoAff g).map_vadd U z
    simpa [vadd_eq_add, add_comm] using this
  set ψ : Plane →ₗ[ℝ] ℝ := (FXG (m : ℝ) (k : ℝ) 1).comp (Erdos634.Ladder.isoAff g).linear.toLinearMap with hψ
  have hψU : ∀ z : Plane, ψ z = FXG (m : ℝ) (k : ℝ) 1 (g (U + z)) - lvG (m : ℝ) (k : ℝ) 1 u 0 := by
    intro z
    rw [hFg, map_add, ← FXG_lp (e := (m : ℝ)) (f := (k : ℝ)) (x := u) hεε 0 0, ← hgU0]
    simp [hψ]
  have hψj0 : ψ j0 = 0 := by
    have h := hψU (((k : ℝ) ^ 2 - (m : ℝ) ^ 2) • j0)
    rw [hb1, FXG_lp hεε, map_smul, smul_eq_mul] at h
    have : lvG (m : ℝ) (k : ℝ) 1 u 0 = lvG (m : ℝ) (k : ℝ) 1 u (0 : ℝ) := rfl
    have h' : (((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) * ψ j0 = 0 := by rw [h]; ring
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd h0 hbpos.ne'
    · exact h0
  have hgUc : g (U + ((k : ℝ) ^ 2) • ev) = lpG (m : ℝ) (k : ℝ) 1 u (0 + 1) 0 := by
    rw [← hgUn (0 + 1)]; congr 2; simp
  have hψc : 0 < ψ (((k : ℝ) ^ 2) • ev) := by
    rw [hψU, hgUc, FXG_lp hεε]
    have := lvG_lt (e := (m : ℝ)) (f := (k : ℝ)) (ε := 1) (x := u) S.e0 S.hef' (show (0 : ℝ) < 0 + 1 by norm_num)
    linarith
  have hcr0 : cross j0 ev < 0 := by
    have := hcross1; unfold cross at this ⊢; linarith
  have hYψ : ψ (Y - U) < 0 := west_side_sign hj02 hψj0 hc hψc hcr0 (by simpa using hY)
  have hYw : FXG (m : ℝ) (k : ℝ) 1 (g Y) < lvG (m : ℝ) (k : ℝ) 1 u 0 := by
    have := hψU (Y - U)
    rw [add_sub_cancel] at this
    linarith
  -- the west tile T_0 in lattice coordinates
  obtain ⟨k2, m2, j2, hkm2, hkj2, hmj2, hk2, hm2, hj2⟩ := ht0
  have hk2D : (D.tile t0).pts k2 = lpG (m : ℝ) (k : ℝ) 1 u 0 0 := by rw [hD, hk2, hgU0]
  have hY2D : (D.tile t0).pts j2 = g Y := by rw [hD, hj2]
  have hX2D : (D.tile t0).pts m2 = lpG (m : ℝ) (k : ℝ) 1 u 0 (d / ((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) := by
    rw [hD, hm2, hX]
    have hl : U + d • j0 = AffineMap.lineMap U (U + ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) • j0) (d / ((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) := by
      rw [AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul]
      rw [div_mul_cancel₀ _ hbpos.ne']; abel
    rw [hl, g_lineMap, hgU0, hb1, lineMap_lpG]
    exact lpG_congr (by ring) (by ring)
  have hT0 : ∃ (ed : Fin N) (kk mm : Fin 3) (t : ℝ), kk ≠ mm ∧ (D.tile ed).pts kk = lpG (m : ℝ) (k : ℝ) 1 u 0 0 ∧ 0 < t ∧
      (D.tile ed).pts mm = lpG (m : ℝ) (k : ℝ) 1 u 0 t ∧
      (dist ((D.tile ed).pts kk) ((D.tile ed).pts mm) = ((m : ℝ) * k) ∨
        dist ((D.tile ed).pts kk) ((D.tile ed).pts mm) = (k : ℝ) ^ 2) ∧
      (∀ i, FXG (m : ℝ) (k : ℝ) 1 ((D.tile ed).pts i) ≤ lvG (m : ℝ) (k : ℝ) 1 u 0) := by
    refine ⟨t0, k2, m2, d / ((k : ℝ) ^ 2 - (m : ℝ) ^ 2), hkm2, hk2D, div_pos hd hbpos, hX2D, ?_, ?_⟩
    · have hdd : dist ((D.tile t0).pts k2) ((D.tile t0).pts m2) = dist X U := by
        rw [hD, hD, hk2, hm2, g.dist_eq, dist_comm]
      rcases hdist with h | h
      · exact Or.inl (hdd.trans h)
      · exact Or.inr (hdd.trans h)
    · intro i
      rcases fin3_cover k2 m2 j2 hkm2 hkj2 hmj2 i with rfl | rfl | rfl
      · rw [hk2D, FXG_lp hεε]
      · rw [hX2D, FXG_lp hεε]
      · rw [hY2D]; exact hYw.le
  -- U is not beyond the ends of the side; the ray U W enters the interior
  have hmem0 : lpG (m : ℝ) (k : ℝ) 1 u 0 0 ∈ D.target.carrier := by simpa using hmem 0 (by omega)
  have hu0 : 0 ≤ u := by
    have := (hmemx 0 (by omega)).1; simpa using this
  have huL : u < L' := by
    have := (hmemx 1 (by omega)).2; push_cast at this; nlinarith
  have hch : ∀ j : ℕ, 1 ≤ j → lpG (m : ℝ) (k : ℝ) 1 u 0 (j : ℝ) ∈ D.target.carrier →
      openSegment ℝ (lpG (m : ℝ) (k : ℝ) 1 u 0 0) (lpG (m : ℝ) (k : ℝ) 1 u 0 (j : ℝ)) ⊆ interior D.target.carrier := by
    intro j hj hjm
    have hjR : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hh := hhG_pos S.e0 S.hef'
    refine S.interior_seg hmem0 hjm (Or.inr ?_) ?_ (Or.inl ?_)
    · rw [lpG_snd]; exact mul_pos hjR hh
    · by_cases hupos : 0 < u
      · left
        rw [lpG_zero, gA_mk]; nlinarith [S.hay]
      · right
        have hu00 : u = 0 := le_antisymm (not_lt.mp hupos) hu0
        by_contra hneg
        push_neg at hneg
        have hge := (S.mem hjm).2.1
        have hgQ : gA ax ay (lpG (m : ℝ) (k : ℝ) 1 u 0 (j : ℝ)) = 0 := le_antisymm hneg hge
        have hYmem := (S.pts_mem t0 j2).2.1
        rw [hY2D] at hYmem
        have hFY := hYw
        rw [FXG_apply'] at hFY
        unfold lvG at hFY
        unfold gA at hgQ hYmem
        rw [lpG_fst, lpG_snd] at hgQ
        rw [hu00] at hgQ hFY
        have hFY' : hhG (m : ℝ) (k : ℝ) * (g Y) 0 + (uuG (m : ℝ) (k : ℝ) - (k : ℝ) ^ 2) * (g Y) 1 < 0 := by
          simpa using hFY
        have hgQ' : ay * ((j : ℝ) * ((k : ℝ) ^ 2 - uuG (m : ℝ) (k : ℝ))) = ax * ((j : ℝ) * hhG (m : ℝ) (k : ℝ)) := by
          have : ay * (0 + 1 * (((0 : ℝ) + (j : ℝ)) * (k : ℝ) ^ 2 - (j : ℝ) * uuG (m : ℝ) (k : ℝ)))
              - ax * ((j : ℝ) * hhG (m : ℝ) (k : ℝ)) = 0 := hgQ
          linarith
        have hay := S.hay
        have key : (j : ℝ) * (hhG (m : ℝ) (k : ℝ) * (ay * (g Y) 0 - ax * (g Y) 1)) =
            ay * ((j : ℝ) * (hhG (m : ℝ) (k : ℝ) * (g Y) 0 + (uuG (m : ℝ) (k : ℝ) - (k : ℝ) ^ 2) * (g Y) 1)) := by
          have hz : ax * ((j : ℝ) * hhG (m : ℝ) (k : ℝ)) = ay * ((j : ℝ) * ((k : ℝ) ^ 2 - uuG (m : ℝ) (k : ℝ))) := hgQ'.symm
          linear_combination (-(g Y) 1) * hz
        have h1 : 0 ≤ (j : ℝ) * (hhG (m : ℝ) (k : ℝ) * (ay * (g Y) 0 - ax * (g Y) 1)) :=
          mul_nonneg hjR.le (mul_nonneg hh.le hYmem)
        have h2 : ay * ((j : ℝ) * (hhG (m : ℝ) (k : ℝ) * (g Y) 0 + (uuG (m : ℝ) (k : ℝ) - (k : ℝ) ^ 2) * (g Y) 1)) < 0 :=
          mul_neg_of_pos_of_neg hay (mul_neg_of_pos_of_neg hjR hFY')
        linarith
    · rw [lpG_zero, gB_mk]; nlinarith [S.hay]
  -- no tile has gamma at a vertex of T, and the stop
  have hnoγD : ∀ (t : Fin N) (kk : Fin 3), (D.tile t).pts kk ∈ Set.range D.target.pts →
      (D.tile t).localAngle ((D.tile t).pts kk) ≠ 2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ) := by
    intro t kk hr
    obtain ⟨i, hi⟩ := hr
    have h1 : (D₀.tile t).pts kk = D₀.target.pts (τ i) := by
      apply g.injective
      have h3 := hgT (τ i)
      rw [Equiv.symm_apply_apply] at h3
      rw [← hD, ← hi, h3]
    rw [localAngle_transport g hD, ← hγeq]
    exact hnoγ t kk ⟨τ i, h1.symm⟩
  have hVeq : g (U + (((n : ℕ) : ℝ) * (k : ℝ) ^ 2) • ev) = lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 := hgUn n
  have hstopD : lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∈ Set.range D.target.pts ∨
      ∃ (t' : Fin N) (kk mm : Fin 3), kk ≠ mm ∧ (D.tile t').pts kk = lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∧
        (D.tile t').pts mm 1 = 0 ∧ (D.tile t').pts mm ≠ lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∧
        (D.tile t').localAngle (lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0) =
          2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ) := by
    rcases hstop with hV | ⟨t', δ, W, hδ, hHas, hang⟩
    · left
      obtain ⟨i, hi⟩ := hV
      refine ⟨τ.symm i, ?_⟩
      rw [← hgT i, hi, hVeq]
    · right
      obtain ⟨kk, mm, jj, hkm, -, -, hk, hm, -⟩ := hHas
      have hk' : (D.tile t').pts kk = lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 := by rw [hD, hk, hVeq]
      have hm' : (D.tile t').pts mm = mkPt (u + (n : ℝ) * (k : ℝ) ^ 2 + δ) 0 := by
        rw [hD, hm]
        have : U + (((n : ℕ) : ℝ) * (k : ℝ) ^ 2) • ev + δ • ev = U + ((((n : ℕ) : ℝ) * (k : ℝ) ^ 2) + δ) • ev := by
          rw [add_assoc, ← add_smul]
        rw [this, hgU]
        exact mkPt_congr (by ring) rfl
      refine ⟨t', kk, mm, hkm, hk', ?_, ?_, ?_⟩
      · rw [hm']; simp
      · rw [hm', base_lp]
        intro h
        have := congrArg (fun p : Plane => p 0) h
        simp only [mkPt_zero] at this
        linarith
      · rw [← hk', localAngle_transport g hD, hk]
        rw [← hγeq]; exact hang
  have hVnv : (∃ (t' : Fin N) (kk mm : Fin 3), kk ≠ mm ∧ (D.tile t').pts kk = lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∧
        (D.tile t').pts mm 1 = 0 ∧ (D.tile t').pts mm ≠ lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∧
        (D.tile t').localAngle (lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0) =
          2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ)) →
      lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∉ Set.range D.target.pts := by
    rintro ⟨t', kk, mm, hkm, hk, -, -, hang⟩ hr
    exact hnoγD t' kk (by rw [hk]; exact hr) (by rw [hk]; exact hang)
  exact lemma33_interiorG2 C hn1 hnk hT1 hcr hQnv hch hT0 hVnv hnoγD hstopD

end Erdos634.Draft.BRPFW4
