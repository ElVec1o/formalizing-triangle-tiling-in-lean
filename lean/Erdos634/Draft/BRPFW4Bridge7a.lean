import Mathlib
import Erdos634.Draft.BRPFW4Bridge6
import Erdos634.Draft.BRPFW4Bridge5

/-!
Credit: Michael Beeson and Rosu (Lemmas 32, 33), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4: the run, the stop and the gamma-hypothesis in lattice coordinates (`run_lattice`)  (NOTE/UNAUDITED)
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG Erdos634.MarchInduction
  Erdos634.MarchSlots Erdos634.BaseBetaTargetCoord

theorem run_frame {N : ℕ} (k m : ℕ) (U ev : Plane) (n : ℕ)
    (hm1 : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k) (D₀ : CongruentDissection N)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (hev : ‖ev‖ = 1) (hside : ∀ y ∈ D₀.target.carrier, 0 ≤ cross ev (y - U)) (hn1 : 1 ≤ n)
    (hrun : CRun D₀ ((k : ℝ) ^ 2) U ev n) (hnk : n < k) :
    ∃ (D : CongruentDissection N) (g : Plane ≃ᵢ Plane) (u L' ax ay : ℝ)
      (S : SetupG D m k (modelAlpha (m : ℝ) (k : ℝ)) (modelBeta (m : ℝ) (k : ℝ)) (2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ)) L' ax ay),
      (∀ i m', (D.tile i).pts m' = g ((D₀.tile i).pts m')) ∧
      (∀ t : ℝ, g (U + t • ev) = mkPt (u + t) 0) ∧
      (∀ z : Plane, (g (U + z)) 1 = cross ev z) ∧
      (∀ p : Plane, p ∈ Set.range D₀.target.pts → g p ∈ Set.range D.target.pts) ∧
      (∀ p : Plane, g p ∈ Set.range D.target.pts → p ∈ Set.range D₀.target.pts) ∧
      (∀ i : ℕ, i < n → ∃ (t : Fin N) (kk mm : Fin 3), kk ≠ mm ∧
        (D.tile t).pts kk = lpG (m : ℝ) (k : ℝ) 1 u (i : ℝ) 0 ∧
        (D.tile t).pts mm = lpG (m : ℝ) (k : ℝ) 1 u ((i : ℝ) + 1) 0) ∧
      (∀ i : ℕ, i ≤ n → lpG (m : ℝ) (k : ℝ) 1 u (i : ℝ) 0 ∈ D.target.carrier) ∧
      (∀ i : ℕ, i ≤ n → 0 ≤ u + (i : ℝ) * (k : ℝ) ^ 2 ∧ u + (i : ℝ) * (k : ℝ) ^ 2 ≤ L') := by
  have hev2 : ev 0 ^ 2 + ev 1 ^ 2 = 1 := by
    have := Erdos634.Geometry.norm_sq_coords ev; rw [hev] at this; linarith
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
  obtain ⟨D, g, u, L', ax, ay, S, hD, hgU, hori, hr1, hr2⟩ :=
    frame_data m k hm1 hmk hco D₀ hMod hev2 hc hside hUmem hQmem
  have hgU0 : g U = lpG (m : ℝ) (k : ℝ) 1 u 0 0 := by
    have := hgU 0
    rw [zero_smul, add_zero] at this
    rw [this, base_lp]; exact mkPt_congr (by ring) rfl
  have hgUn : ∀ t : ℝ, g (U + (t * (k : ℝ) ^ 2) • ev) = lpG (m : ℝ) (k : ℝ) 1 u t 0 := by
    intro t; rw [hgU, base_lp]
  have hgU0 : g U = lpG (m : ℝ) (k : ℝ) 1 u 0 0 := by
    have := hgU 0
    rw [zero_smul, add_zero] at this
    rw [this, base_lp]; exact mkPt_congr (by ring) rfl
  have hgUn : ∀ t : ℝ, g (U + (t * (k : ℝ) ^ 2) • ev) = lpG (m : ℝ) (k : ℝ) 1 u t 0 := by
    intro t; rw [hgU, base_lp]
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
  exact ⟨D, g, u, L', ax, ay, S, hD, hgU, hori, hr1, hr2, hcr, hmem, hmemx⟩

theorem run_qnv {N : ℕ} {D : CongruentDissection N} {m k : ℕ} {α β γ L' ax ay u : ℝ}
    (S : SetupG D m k α β γ L' ax ay) (n : ℕ)
    (hmem : ∀ i : ℕ, i ≤ n → lpG (m : ℝ) (k : ℝ) 1 u (i : ℝ) 0 ∈ D.target.carrier)
    (hmemx : ∀ i : ℕ, i ≤ n → 0 ≤ u + (i : ℝ) * (k : ℝ) ^ 2 ∧ u + (i : ℝ) * (k : ℝ) ^ 2 ≤ L') :
    (∀ w : ℕ, 1 ≤ w → w < n → lpG (m : ℝ) (k : ℝ) 1 u (w : ℝ) 0 ∉ Set.range D.target.pts) ∧
    (∀ w : ℕ, 1 ≤ w → w ≤ n → lpG (m : ℝ) (k : ℝ) 1 u (w : ℝ) 0 ∈ frontier D.target.carrier) := by
  have hc : (0 : ℝ) < (k : ℝ) ^ 2 := by have := S.f0; positivity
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
  -- frontier of the run points
  have hQf : ∀ w : ℕ, 1 ≤ w → w ≤ n → lpG (m : ℝ) (k : ℝ) 1 u (w : ℝ) 0 ∈ frontier D.target.carrier := by
    intro w hw1 hwn
    have h0 : (lpG (m : ℝ) (k : ℝ) 1 u (w : ℝ) 0) 1 = 0 := by rw [lpG_snd]; ring
    refine Erdos634.Draft.ThmDRun.frontier_of_dir (f := fun q => q 1) D.target.isCompact.isClosed
      (fun y hy => (S.mem hy).1) (hmem w hwn) h0 (EuclideanSpace.single 1 (-1)) ?_
    intro s hs
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single_apply]
    simp [h0, hs]
  exact ⟨hQnv, hQf⟩

theorem run_gs {N : ℕ} {D₀ D : CongruentDissection N} {m k : ℕ} {L' ax ay u : ℝ} {U ev : Plane} (n : ℕ)
    (S : SetupG D m k (modelAlpha (m : ℝ) (k : ℝ)) (modelBeta (m : ℝ) (k : ℝ)) (2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ)) L' ax ay)
    (g : Plane ≃ᵢ Plane) (hD : ∀ i m', (D.tile i).pts m' = g ((D₀.tile i).pts m'))
    (hgU : ∀ t : ℝ, g (U + t • ev) = mkPt (u + t) 0)
    (hr1 : ∀ p : Plane, p ∈ Set.range D₀.target.pts → g p ∈ Set.range D.target.pts)
    (hr2 : ∀ p : Plane, g p ∈ Set.range D.target.pts → p ∈ Set.range D₀.target.pts)
    (hnoγ : ∀ t (i : Fin 3), (D₀.tile t).pts i ∈ Set.range D₀.target.pts → (D₀.tile t).localAngle ((D₀.tile t).pts i) ≠ gammaT m k)
    (hstop : StoppedAt D₀ (gammaT m k) (U + ((n : ℝ) * (k : ℝ) ^ 2) • ev) ev) :
      (∀ (t : Fin N) (kk : Fin 3), (D.tile t).pts kk ∈ Set.range D.target.pts →
        (D.tile t).localAngle ((D.tile t).pts kk) ≠ 2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ)) ∧
      (lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∈ Set.range D.target.pts ∨
        ∃ (t' : Fin N) (kk mm : Fin 3), kk ≠ mm ∧ (D.tile t').pts kk = lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∧
          (D.tile t').pts mm 1 = 0 ∧ (D.tile t').pts mm ≠ lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∧
          (D.tile t').localAngle (lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0) = 2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ)) ∧
      ((∃ (t' : Fin N) (kk mm : Fin 3), kk ≠ mm ∧ (D.tile t').pts kk = lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∧
        (D.tile t').pts mm 1 = 0 ∧ (D.tile t').pts mm ≠ lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∧
        (D.tile t').localAngle (lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0) = 2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ)) →
        lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∉ Set.range D.target.pts) := by
  have hrel := S.hA.hrel
  have hγeq : gammaT m k = 2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ) := by
    unfold gammaT alphaT betaT; linarith
  have hgUn : ∀ t : ℝ, g (U + (t * (k : ℝ) ^ 2) • ev) = lpG (m : ℝ) (k : ℝ) 1 u t 0 := by
    intro t; rw [hgU, base_lp]
  -- no tile has gamma at a vertex of T, and the stop
  have hnoγD : ∀ (t : Fin N) (kk : Fin 3), (D.tile t).pts kk ∈ Set.range D.target.pts →
      (D.tile t).localAngle ((D.tile t).pts kk) ≠ 2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ) := by
    intro t kk hr
    have h1 : (D₀.tile t).pts kk ∈ Set.range D₀.target.pts := by
      apply hr2
      rw [← hD]; exact hr
    rw [localAngle_transport g hD, ← hγeq]
    exact hnoγ t kk h1
  have hVeq : g (U + (((n : ℕ) : ℝ) * (k : ℝ) ^ 2) • ev) = lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 := hgUn n
  have hstopD : lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∈ Set.range D.target.pts ∨
      ∃ (t' : Fin N) (kk mm : Fin 3), kk ≠ mm ∧ (D.tile t').pts kk = lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∧
        (D.tile t').pts mm 1 = 0 ∧ (D.tile t').pts mm ≠ lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∧
        (D.tile t').localAngle (lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0) =
          2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ) := by
    rcases hstop with hV | ⟨t', δ, W, hδ, hHas, hang⟩
    · left
      have := hr1 _ hV
      rw [hVeq] at this; exact this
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
  exact ⟨hnoγD, hstopD, hVnv⟩

theorem run_lattice {N : ℕ} (k m : ℕ) (U ev : Plane) (n : ℕ)
    (hm1 : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k) (D₀ : CongruentDissection N)
    (hMod : Erdos634.Draft.FDBBaseBetaE1.HasSides D₀.model ((m : ℝ) * k) ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) ((k : ℝ) ^ 2))
    (hnoγ : ∀ t (i : Fin 3), (D₀.tile t).pts i ∈ Set.range D₀.target.pts → (D₀.tile t).localAngle ((D₀.tile t).pts i) ≠ gammaT m k)
    (hev : ‖ev‖ = 1) (hside : ∀ y ∈ D₀.target.carrier, 0 ≤ cross ev (y - U)) (hn1 : 1 ≤ n)
    (hrun : CRun D₀ ((k : ℝ) ^ 2) U ev n) (hnk : n < k)
    (hstop : StoppedAt D₀ (gammaT m k) (U + ((n : ℝ) * (k : ℝ) ^ 2) • ev) ev) :
    ∃ (D : CongruentDissection N) (g : Plane ≃ᵢ Plane) (u L' ax ay : ℝ)
      (S : SetupG D m k (modelAlpha (m : ℝ) (k : ℝ)) (modelBeta (m : ℝ) (k : ℝ)) (2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ)) L' ax ay),
      (∀ i m', (D.tile i).pts m' = g ((D₀.tile i).pts m')) ∧
      (∀ t : ℝ, g (U + t • ev) = mkPt (u + t) 0) ∧
      (∀ z : Plane, (g (U + z)) 1 = cross ev z) ∧
      (∀ i : ℕ, i < n → ∃ (t : Fin N) (kk mm : Fin 3), kk ≠ mm ∧
        (D.tile t).pts kk = lpG (m : ℝ) (k : ℝ) 1 u (i : ℝ) 0 ∧
        (D.tile t).pts mm = lpG (m : ℝ) (k : ℝ) 1 u ((i : ℝ) + 1) 0) ∧
      (∀ i : ℕ, i ≤ n → lpG (m : ℝ) (k : ℝ) 1 u (i : ℝ) 0 ∈ D.target.carrier) ∧
      (∀ w : ℕ, 1 ≤ w → w < n → lpG (m : ℝ) (k : ℝ) 1 u (w : ℝ) 0 ∉ Set.range D.target.pts) ∧
      (∀ w : ℕ, 1 ≤ w → w ≤ n → lpG (m : ℝ) (k : ℝ) 1 u (w : ℝ) 0 ∈ frontier D.target.carrier) ∧
      (∀ (t : Fin N) (kk : Fin 3), (D.tile t).pts kk ∈ Set.range D.target.pts →
        (D.tile t).localAngle ((D.tile t).pts kk) ≠ 2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ)) ∧
      (lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∈ Set.range D.target.pts ∨
        ∃ (t' : Fin N) (kk mm : Fin 3), kk ≠ mm ∧ (D.tile t').pts kk = lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∧
          (D.tile t').pts mm 1 = 0 ∧ (D.tile t').pts mm ≠ lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∧
          (D.tile t').localAngle (lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0) = 2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ)) ∧
      ((∃ (t' : Fin N) (kk mm : Fin 3), kk ≠ mm ∧ (D.tile t').pts kk = lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∧
        (D.tile t').pts mm 1 = 0 ∧ (D.tile t').pts mm ≠ lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∧
        (D.tile t').localAngle (lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0) = 2 * modelAlpha (m : ℝ) (k : ℝ) + modelBeta (m : ℝ) (k : ℝ)) →
        lpG (m : ℝ) (k : ℝ) 1 u (n : ℝ) 0 ∉ Set.range D.target.pts) := by
  obtain ⟨D, g, u, L', ax, ay, S, hD, hgU, hori, hr1, hr2, hcr, hmem, hmemx⟩ :=
    run_frame k m U ev n hm1 hmk hco D₀ hMod hev hside hn1 hrun hnk
  obtain ⟨hQnv, hQf⟩ := run_qnv S n hmem hmemx
  obtain ⟨h1, h2, h3⟩ := run_gs n S g hD hgU hr1 hr2 hnoγ hstop
  exact ⟨D, g, u, L', ax, ay, S, hD, hgU, hori, hcr, hmem, hQnv, hQf, h1, h2, h3⟩

end Erdos634.Draft.BRPFW4
