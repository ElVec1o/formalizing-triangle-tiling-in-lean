import Mathlib
import Erdos634.Draft.BRPFW4L34c1
import Erdos634.Draft.BRPFW4Case1
import Erdos634.Draft.BRPFW4Bridge7

/-!
Credit: Michael Beeson and Rosu (Lemma 34, Case 1), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4 S6: PRINTED Lemma 34 Case 1 (`L34Case1` of `BRPFW4L34c1`)  (NOTE/UNAUDITED)
Frame transport of the printed data (`frame_data2`), then `l34_case1`.
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 3000000

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG Erdos634.MarchInduction
  Erdos634.MarchSlots Erdos634.BaseBetaTargetCoord

theorem g_aff (g : Plane ≃ᵢ Plane) (P w : Plane) : g (P + w) = (Erdos634.Ladder.isoAff g).linear w + g P := by
  have := (Erdos634.Ladder.isoAff g).map_vadd P w
  simpa [vadd_eq_add, add_comm] using this

theorem l34Case1 : L34Case1 := by
  intro N D₀ k m P0 e L hm1 hmk hco hyp hEndW u n t hn1 hnk hu hun hrun hstart hstop hα
  obtain ⟨hMod, hirr, hnoγ, hev, hP0v, hP1v, hL, hside⟩ := hyp
  have hev2 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have := Erdos634.Geometry.norm_sq_coords e; rw [hev] at this; linarith
  have hev0 : e ≠ 0 := by intro h; rw [h] at hev; simp at hev
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hc : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  obtain ⟨a, ha⟩ := hP0v
  obtain ⟨b, hb⟩ := hP1v
  have hab : a ≠ b := by
    intro h; subst h
    rw [ha] at hb
    have : L • e = 0 := by
      have := congrArg (fun z => z - D₀.target.pts a) hb
      simpa [ha] using this.symm
    rcases smul_eq_zero.mp this with h1 | h1
    · exact hL.ne' h1
    · exact hev0 h1
  obtain ⟨τ, h0, h1⟩ := exists_perm_of_ne a b hab
  have hτ1 : D₀.target.pts (τ 1) = D₀.target.pts (τ 0) + L • e := by rw [h0, h1, ha, ← hb]
  have hside' : ∀ y ∈ D₀.target.carrier, 0 ≤ cross e (y - D₀.target.pts (τ 0)) := by rw [h0, ha]; exact hside
  obtain ⟨D, g, L', ax, ay, S, hLL, hD, hgU0, hori, hr1, hr2, -, -⟩ := frame_data2 m k hm1 hmk hco D₀ hMod τ hev2 hL hτ1 hside'
  rw [h0, ha] at hgU0
  have hgP : g P0 = mkPt 0 0 := by have := hgU0 0; rw [zero_smul, add_zero] at this; exact this
  have hgU : ∀ s : ℝ, g ((P0 + u • e) + s • e) = mkPt (u + s) 0 := by
    intro s; rw [add_assoc, ← add_smul]; exact hgU0 _
  have hgUn : ∀ s : ℝ, g ((P0 + u • e) + (s * (k : ℝ) ^ 2) • e) = lpG (m : ℝ) (k : ℝ) 1 u s 0 := by
    intro s; rw [hgU, base_lp]
  have C : CtxBase D m k (modelAlpha (m : ℝ) (k : ℝ)) (modelBeta (m : ℝ) (k : ℝ))
      (2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ)) L' ax ay 1 u := ⟨S, Or.inl rfl⟩
  have hεε : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hrel := S.hA.hrel
  have hγeq : gammaT m k = 2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ) := by
    unfold gammaT alphaT betaT; linarith
  -- the run
  have hcr : ∀ i : ℕ, i < n → ∃ (t' : Fin N) (kk mm : Fin 3), kk ≠ mm ∧
      (D.tile t').pts kk = lpG (m : ℝ) (k : ℝ) 1 u (i : ℝ) 0 ∧
      (D.tile t').pts mm = lpG (m : ℝ) (k : ℝ) 1 u ((i : ℝ) + 1) 0 := by
    intro i hi
    obtain ⟨W, hVi, -⟩ := hrun i hi
    obtain ⟨kk, mm, jj, hkm, -, -, hk, hm, -⟩ := hasV_transport g hD hVi
    exact ⟨t i, kk, mm, hkm, by rw [hk, hgUn], by rw [hm, hgUn]⟩
  have hmem : ∀ i : ℕ, i ≤ n → lpG (m : ℝ) (k : ℝ) 1 u (i : ℝ) 0 ∈ D.target.carrier := by
    intro i hi
    rcases Nat.lt_or_ge i n with h | h
    · obtain ⟨t', kk, mm, -, hk, -⟩ := hcr i h
      rw [← hk]; exact pts_mem_target' D _ _
    · have hin : i = n := le_antisymm hi h
      subst hin
      obtain ⟨t', kk, mm, -, -, hm⟩ := hcr (i - 1) (by omega)
      have : (((i - 1 : ℕ) : ℝ) + 1) = (i : ℝ) := by rw [Nat.cast_sub (by omega)]; simp
      rw [this] at hm
      rw [← hm]; exact pts_mem_target' D _ _
  have hmemx : ∀ i : ℕ, i ≤ n → 0 ≤ u + (i : ℝ) * (k : ℝ) ^ 2 ∧ u + (i : ℝ) * (k : ℝ) ^ 2 ≤ L' := by
    intro i hi
    have := hmem i hi
    rw [base_lp] at this
    exact S.base_range this
  -- T_1
  have hT1 : UTG D (m : ℝ) (k : ℝ) 1 u 0 0 := by
    obtain ⟨W0, hV0, -⟩ := hrun 0 (by omega)
    have hV0' : HasV D₀ (t 0) (P0 + u • e) ((P0 + u • e) + ((k : ℝ) ^ 2) • e) W0 := by simpa using hV0
    obtain ⟨k1, m1, j1, hkm1, hkj1, hmj1, hk1, hm1', hj1⟩ := hV0'
    have hk1' : (D.tile (t 0)).pts k1 = lpG (m : ℝ) (k : ℝ) 1 u 0 0 := by
      rw [hD, hk1]; have := hgUn 0; simpa using this
    have hm1'' : (D.tile (t 0)).pts m1 = lpG (m : ℝ) (k : ℝ) 1 u (0 + 1) 0 := by
      rw [hD, hm1']; have := hgUn 1; rw [one_mul] at this; rw [this]; congr 1; simp
    have hα1D : (D.tile (t 0)).localAngle ((D.tile (t 0)).pts k1) = modelAlpha (m : ℝ) (k : ℝ) := by
      rw [localAngle_transport g hD, hk1]; exact hα
    exact ⟨t 0, hasV_of_alpha_c_edge C hkm1 hk1' hm1'' hα1D⟩
  obtain ⟨hnoγD, hstopD, hVnv⟩ := run_gs n S g hD hgU hr1 hr2 hnoγ hstop
  have hD0 : ∀ i m', (D₀.tile i).pts m' = g.symm ((D.tile i).pts m') := by intro i m'; rw [hD, g.symm_apply_apply]
  have hP0g : P0 = g.symm (mkPt 0 0) := by rw [← hgP, g.symm_apply_apply]
  have hend : ∀ (i₀ : Fin N) (E W : Plane), HasV D i₀ (mkPt 0 0) E W →
      dist W (mkPt 0 0) = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 → E = mkPt ((k : ℝ) ^ 2) 0 →
      (D.tile i₀).localAngle (mkPt 0 0) = modelAlpha (m : ℝ) (k : ℝ) →
      ∃ T' : Fin N, T' ≠ i₀ ∧ ∃ (X Y : Plane) (t : ℝ), 0 < t ∧ HasV D T' (mkPt 0 0) X Y ∧
        X = mkPt 0 0 + t • (W - mkPt 0 0) ∧
        (dist X (mkPt 0 0) = (m : ℝ) * k ∨ dist X (mkPt 0 0) = (k : ℝ) ^ 2) := by
    intro i₀ E W hV hdW hE hang
    obtain ⟨kk, mm, jj, hkm, hkj, hmj, hk, hm, hj⟩ := hV
    have hV0 : HasV D₀ i₀ P0 (g.symm E) (g.symm W) :=
      ⟨kk, mm, jj, hkm, hkj, hmj, by rw [hD0, hk, hP0g], by rw [hD0, hm], by rw [hD0, hj]⟩
    have hdW0 : dist (g.symm W) P0 = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
      rw [hP0g, g.symm.dist_eq]; exact hdW
    have hE0 : g.symm E = P0 + ((k : ℝ) ^ 2) • e := by
      rw [hE, ← hgU0, g.symm_apply_apply]
    have hang0 : (D₀.tile i₀).localAngle P0 = alphaT m k := by
      have := localAngle_transport g hD i₀ kk
      rw [hk] at this
      have h2 : (D₀.tile i₀).pts kk = P0 := by rw [hD0, hk, hP0g]
      rw [h2] at this
      rw [← this]; exact hang
    obtain ⟨T', hT'ne, X', Y', t', ht', hV', hX', hd'⟩ := hEndW i₀ _ _ hV0 hdW0 hE0 hang0
    refine ⟨T', hT'ne, g X', g Y', t', ht', ?_, ?_, ?_⟩
    · have := hasV_transport g hD hV'; rwa [hgP] at this
    · have hW : W = (Erdos634.Ladder.isoAff g).linear (g.symm W - P0) + mkPt 0 0 := by
        have := g_aff g P0 (g.symm W - P0)
        rw [add_sub_cancel, g.apply_symm_apply, hgP] at this
        exact this
      have hXg : g X' = t' • (Erdos634.Ladder.isoAff g).linear (g.symm W - P0) + mkPt 0 0 := by
        rw [hX', g_aff, map_smul, hgP]
      generalize hAw : (Erdos634.Ladder.isoAff g).linear (g.symm W - P0) = Aw at hW hXg
      rw [hXg, sub_eq_of_eq_add hW, add_comm]
    · rw [← hgP, g.dist_eq]; exact hd'
  have hgam : ∀ s : ℝ, g (P0 + s • e) = mkPt s 0 := hgU0
  have hstartF : (u = 0 ∧ ∀ (i₀ : Fin N) (E W : Plane), HasV D i₀ (mkPt 0 0) E W →
        dist W (mkPt 0 0) = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 → E = mkPt ((k : ℝ) ^ 2) 0 →
        (D.tile i₀).localAngle (mkPt 0 0) = modelAlpha (m : ℝ) (k : ℝ) →
        ∃ T' : Fin N, T' ≠ i₀ ∧ ∃ (X Y : Plane) (t : ℝ), 0 < t ∧ HasV D T' (mkPt 0 0) X Y ∧
          X = mkPt 0 0 + t • (W - mkPt 0 0) ∧
          (dist X (mkPt 0 0) = (m : ℝ) * k ∨ dist X (mkPt 0 0) = (k : ℝ) ^ 2)) ∨
      (0 < u ∧ ∃ (tB : Fin N) (kB mB : Fin 3) (x' : ℝ), kB ≠ mB ∧ x' < u ∧ (D.tile tB).pts kB = mkPt u 0 ∧
        (D.tile tB).pts mB = mkPt x' 0 ∧ (D.tile tB).localAngle (mkPt u 0) = 2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ)) := by
    rcases hstart with hV | ⟨t', δ, W, hδ, hHas, hang'⟩
    · left
      have h1 := hr1 _ hV
      have hgu : g (P0 + u • e) = mkPt u 0 := hgU0 u
      rw [hgu] at h1
      obtain ⟨i, hi⟩ := h1
      have hi' : (Tg L' ax ay S.hL S.hay).pts i = mkPt u 0 := by rw [← S.tgt]; exact hi
      have hu0 : u = 0 := by
        have hc' : (0 : ℝ) < n * (k : ℝ) ^ 2 := by
          have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
          positivity
        fin_cases i
        · exact ((mkPt_inj (show (mkPt 0 0 : Plane) = mkPt u 0 from hi')).1).symm
        · exfalso
          have := (mkPt_inj (show (mkPt L' 0 : Plane) = mkPt u 0 from hi')).1
          linarith
        · exfalso
          have := (mkPt_inj (show (mkPt ax ay : Plane) = mkPt u 0 from hi')).2
          linarith [S.hay]
      exact ⟨hu0, hend⟩
    · right
      obtain ⟨kk, mm, jj, hkm, -, -, hk, hm, -⟩ := hasV_transport g hD hHas
      have hgu : g (P0 + u • e) = mkPt u 0 := hgU0 u
      have hgd : g ((P0 + u • e) - δ • e) = mkPt (u - δ) 0 := by
        have := hgU (-δ)
        rw [neg_smul, ← sub_eq_add_neg] at this
        rw [this]; exact mkPt_congr (by ring) rfl
      have hk' : (D.tile t').pts kk = mkPt u 0 := by rw [hk, hgu]
      have hm' : (D.tile t').pts mm = mkPt (u - δ) 0 := by rw [hm, hgd]
      have hmem' : mkPt (u - δ) 0 ∈ D.target.carrier := by rw [← hm']; exact pts_mem_target' D _ _
      have hb := (S.base_range hmem').1
      refine ⟨by linarith, t', kk, mm, u - δ, hkm, by linarith, hk', hm', ?_⟩
      have := localAngle_transport g hD t' kk
      rw [hk'] at this
      have h2 : (D₀.tile t').pts kk = P0 + u • e := by
        obtain ⟨kk', mm', jj', hkm', -, -, hk0, -, -⟩ := hHas
        rw [hD0, hk, g.symm_apply_apply]
      rw [h2] at this
      rw [this, hang', hγeq]
  exact l34_case1 S hn1 hnk hcr hmem hmemx hT1 hnoγD hstopD hstartF

end Erdos634.Draft.BRPFW4
