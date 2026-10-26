import Mathlib
import Erdos634.Draft.BRPFW4L34c1
import Erdos634.Draft.BRPFW4Case3C
import Erdos634.Draft.BRPFW4Case1P

/-!
Credit: Michael Beeson and Rosu (Lemma 34, Case 3), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4 S6: PRINTED Lemma 34 Case 3 (`L34Case3` of `BRPFW4L34c1`)  (NOTE/UNAUDITED)
Normalise the side (`frame_data2`); the first tile of the run is `C2` (beta at the west end), the last is `C1`, so some `C2` is followed by a `C1`: at their common point `X` the two `alpha` angles leave the sector
`alpha + 2 beta`, filled by three tiles (`sector_outer`): either the tile next to the ray along the `b` edge of the east tile (`East3`, `east3_false`) or the tile next to the ray along the `b` edge of the west tile
(`West3`, `west3_false`, by the reflection in the line through `X` perpendicular to the side) has `beta` at `X`; printed Lemma 33 is contradicted either way.
-/

open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 4000000

namespace Erdos634.Draft.BRPFW4

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Set Erdos634.Draft.SideRunG Erdos634.MarchInduction
  Erdos634.MarchSlots Erdos634.BaseBetaTargetCoord

theorem cross_shift3 (e P0 W : Plane) (u : ℝ) : cross e (W - (P0 + u • e)) = cross e (W - P0) := by
  simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem l34Case3 : L34Case3 := by
  intro N D₀ k m P0 e L hm1 hmk hco hyp hEndW hEndE u n t hn1 hnk hu hun hrun hstartS hstopE hangS hangE
  obtain ⟨hMod, hirr, hnoγ, hev, hP0v, hP1v, hL, hside⟩ := hyp
  have hev2 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have := Erdos634.Geometry.norm_sq_coords e; rw [hev] at this; linarith
  have hev0 : e ≠ 0 := by intro h; rw [h] at hev; simp at hev
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set c : ℝ := (k : ℝ) ^ 2 with hc
  have hcpos : 0 < c := by rw [hc]; positivity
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
  obtain ⟨D, g, L', ax, ay, S, hLL, hD, hgU0, hori, hr1, hr2, hAe, hAJ⟩ := frame_data2 m k hm1 hmk hco D₀ hMod τ hev2 hL hτ1 hside'
  rw [h0, ha] at hgU0
  have hD0 : ∀ i m', (D₀.tile i).pts m' = g.symm ((D.tile i).pts m') := by intro i m'; rw [hD, g.symm_apply_apply]
  set α : ℝ := modelAlpha (m : ℝ) (k : ℝ) with hαdef
  set β : ℝ := modelBeta (m : ℝ) (k : ℝ) with hβdef
  have hαT : α = alphaT m k := rfl
  have hrel := S.hA.hrel
  have hbpos := S.b_pos
  -- the tiles of the run in the frame
  have hpt : ∀ s : ℝ, g (P0 + s • e) = mkPt s 0 := hgU0
  have hshift : ∀ i : ℕ, (P0 + u • e) + ((i : ℝ) * c) • e = P0 + (u + (i : ℝ) * c) • e := by
    intro i; rw [add_assoc, ← add_smul]
  have hshift1 : ∀ i : ℕ, (P0 + u • e) + ((((i : ℝ) + 1)) * c) • e = P0 + (u + ((i : ℝ) + 1) * c) • e := by
    intro i; rw [add_assoc, ← add_smul]
  have hHas : ∀ i : ℕ, i < n → ∃ W : Plane, HasV D₀ (t i) (P0 + (u + (i : ℝ) * c) • e) (P0 + (u + ((i : ℝ) + 1) * c) • e) W ∧
      0 < cross e (W - P0) := by
    intro i hi
    obtain ⟨W, hV, hnW⟩ := hrun i hi
    refine ⟨W, ?_, ?_⟩
    · rw [hshift, hshift1] at hV; exact hV
    · rw [cross_shift3] at hnW; exact hnW
  have hFr : ∀ i : ℕ, i < n → ∃ W : Plane, HasV D (t i) (mkPt (u + (i : ℝ) * c) 0) (mkPt (u + ((i : ℝ) + 1) * c) 0) W := by
    intro i hi
    obtain ⟨W, hV, -⟩ := hHas i hi
    have := hasV_transport g hD hV
    rw [hpt, hpt] at this
    exact ⟨_, this⟩
  have hdAB : ∀ i : ℕ, dist (mkPt (u + (i : ℝ) * c) 0 : Plane) (mkPt (u + ((i : ℝ) + 1) * c) 0) = c := by
    intro i
    have := dist_mkPt_base (u + (i : ℝ) * c) c hcpos.le
    rw [show u + (i : ℝ) * c + c = u + ((i : ℝ) + 1) * c by ring] at this; exact this
  -- the angles at the ends of the run tiles, in the frame and in `D₀`
  have hLeft : ∀ i : ℕ, i < n → (D.tile (t i)).localAngle (mkPt (u + (i : ℝ) * c) 0) =
      (D₀.tile (t i)).localAngle (P0 + (u + (i : ℝ) * c) • e) := by
    intro i hi
    obtain ⟨W, hV, -⟩ := hHas i hi
    obtain ⟨k0, m0, j0, -, -, -, hk0, -, -⟩ := hV
    have h1 := localAngle_transport g hD (t i) k0
    have e1 : (D.tile (t i)).pts k0 = mkPt (u + (i : ℝ) * c) 0 := by rw [hD, hk0, hpt]
    rw [e1, hk0] at h1; exact h1
  have hRight : ∀ i : ℕ, i < n → (D.tile (t i)).localAngle (mkPt (u + ((i : ℝ) + 1) * c) 0) =
      (D₀.tile (t i)).localAngle (P0 + (u + ((i : ℝ) + 1) * c) • e) := by
    intro i hi
    obtain ⟨W, hV, -⟩ := hHas i hi
    obtain ⟨k0, m0, j0, -, -, -, -, hm0, -⟩ := hV
    have h1 := localAngle_transport g hD (t i) m0
    have e1 : (D.tile (t i)).pts m0 = mkPt (u + ((i : ℝ) + 1) * c) 0 := by rw [hD, hm0, hpt]
    rw [e1, hm0] at h1; exact h1
  have hty : ∀ i : ℕ, i < n →
      ((D.tile (t i)).localAngle (mkPt (u + (i : ℝ) * c) 0) = β ∧ (D.tile (t i)).localAngle (mkPt (u + ((i : ℝ) + 1) * c) 0) = α) ∨
      ((D.tile (t i)).localAngle (mkPt (u + (i : ℝ) * c) 0) = α ∧ (D.tile (t i)).localAngle (mkPt (u + ((i : ℝ) + 1) * c) 0) = β) := by
    intro i hi
    obtain ⟨W, hV⟩ := hFr i hi
    rcases c_tile_dists S hV (hdAB i) with ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩
    · exact Or.inl ⟨h3, h4⟩
    · exact Or.inr ⟨h3, h4⟩
  have hαβ := S.hA.hαβ
  have hangS' : (D.tile (t 0)).localAngle (mkPt (u + ((0 : ℕ) : ℝ) * c) 0) = β := by
    rw [hLeft 0 (by omega)]
    have : P0 + (u + ((0 : ℕ) : ℝ) * c) • e = P0 + u • e := by simp
    rw [this, hangS]; rfl
  have hangE' : (D.tile (t (n - 1))).localAngle (mkPt (u + (((n - 1 : ℕ) : ℝ) + 1) * c) 0) = β := by
    rw [hRight (n - 1) (by omega)]
    have : P0 + (u + (((n - 1 : ℕ) : ℝ) + 1) * c) • e = (P0 + u • e) + ((n : ℝ) * c) • e := by
      rw [add_assoc, ← add_smul]; congr 3; rw [Nat.cast_sub hn1]; simp
    rw [this, hangE]; rfl
  -- a `C2` followed by a `C1`
  have hR0 : (D.tile (t 0)).localAngle (mkPt (u + (((0 : ℕ) : ℝ) + 1) * c) 0) = α := by
    rcases hty 0 (by omega) with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exfalso; rw [hangS'] at h; exact hαβ h.symm
  obtain ⟨j, hj, hRj, hnR⟩ : ∃ j : ℕ, j + 1 < n ∧ (D.tile (t j)).localAngle (mkPt (u + ((j : ℝ) + 1) * c) 0) = α ∧
      ¬ (D.tile (t (j + 1))).localAngle (mkPt (u + (((j + 1 : ℕ) : ℝ) + 1) * c) 0) = α := by
    by_contra hno
    push_neg at hno
    have hall : ∀ i : ℕ, i + 1 ≤ n → (D.tile (t i)).localAngle (mkPt (u + ((i : ℝ) + 1) * c) 0) = α := by
      intro i
      induction i with
      | zero => intro _; simpa using hR0
      | succ i ih => intro hi; exact hno i (by omega) (ih (by omega))
    have := hall (n - 1) (by omega)
    rw [hangE'] at this; exact hαβ this.symm
  have hEty : (D.tile (t (j + 1))).localAngle (mkPt (u + ((j + 1 : ℕ) : ℝ) * c) 0) = α := by
    rcases hty (j + 1) hj with ⟨-, h⟩ | ⟨h, -⟩
    · exfalso; exact hnR h
    · exact h
  -- the junction point
  have hxcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
  set x : ℝ := u + ((j : ℝ) + 1) * c with hx
  have hu0 : 0 ≤ u := hu
  have hx0 : 0 < x := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [hx]; nlinarith
  have hxL : x < L' := by
    rw [hLL]
    have hn2 : ((j : ℝ) + 2) ≤ n := by exact_mod_cast (by omega : j + 2 ≤ n)
    nlinarith
  have C' : CtxBase D m k α β (2 * α + β) L' ax ay 1 x := ⟨S, Or.inl rfl⟩
  have hεε : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hxc : x + c = u + (((j : ℝ) + 1) + 1) * c := by rw [hx]; ring
  -- `Delta_{x,0}` is the tile `t (j+1)`
  have hUTG : HasV D (t (j + 1)) (lpG (m : ℝ) (k : ℝ) 1 x 0 0) (lpG (m : ℝ) (k : ℝ) 1 x (0 + 1) 0)
      (lpG (m : ℝ) (k : ℝ) 1 x 0 (0 + 1)) := by
    obtain ⟨WE, hVE⟩ := hFr (j + 1) hj
    rw [hxcast] at hVE hEty
    obtain ⟨kk, mm, jj, hkm, hkj, hmj, hk, hm, hjw⟩ := hVE
    have hk' : (D.tile (t (j + 1))).pts kk = lpG (m : ℝ) (k : ℝ) 1 x 0 0 := by
      rw [hk, lpG_zero]
    have hm' : (D.tile (t (j + 1))).pts mm = lpG (m : ℝ) (k : ℝ) 1 x (0 + 1) 0 := by
      rw [hm, base_lp]; exact mkPt_congr (by rw [hx]; ring) rfl
    have hang' : (D.tile (t (j + 1))).localAngle ((D.tile (t (j + 1))).pts kk) = α := by
      rw [hk]; exact hEty
    exact hasV_of_alpha_c_edge C' hkm hk' hm' hang'
  have hWfr : ∃ (tW : Fin N) (kW mW : Fin 3), kW ≠ mW ∧ (D.tile tW).pts kW = mkPt x 0 ∧
      (D.tile tW).pts mW = mkPt (x - c) 0 ∧ (D.tile tW).localAngle (mkPt x 0) = α := by
    obtain ⟨WW, hVW⟩ := hFr j (by omega)
    obtain ⟨kA, kB, jW, hkm, hkj, hmj, hkA, hkB, hjW⟩ := hVW
    refine ⟨t j, kB, kA, hkm.symm, ?_, ?_, ?_⟩
    · rw [hkB, hx]
    · rw [hkA]; exact mkPt_congr (by rw [hx]; ring) rfl
    · have : mkPt (x) 0 = (mkPt (u + ((j : ℝ) + 1) * c) 0 : Plane) := by rw [hx]
      rw [this]; exact hRj
  have pe : ∀ a b : ℝ, a = b → P0 + a • e = P0 + b • e := fun a b h => by rw [h]
  have hsum : ∀ a b : ℝ, (P0 + a • e) + b • e = P0 + (a + b) • e := fun a b => by rw [add_assoc, ← add_smul]
  have hside'' : ∀ y ∈ D₀.target.carrier, 0 ≤ cross e (y - (P0 + x • e)) := by
    intro y hy; rw [cross_shift3]; exact hside y hy
  have hn' : ((n - (j + 1) : ℕ) : ℝ) = (n : ℝ) - ((j : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rcases sector_outer S hx0 hxL ⟨t (j + 1), hUTG⟩ hWfr with ⟨G, kk, jG, jG', h1, h2, h3, hk, hpm, hpj, hang⟩ |
      ⟨G, kk, jG, jG', h1, h2, h3, hk, hpm, hpj, hang⟩
  · -- the outer tile is east
    have hE1 : P0 + (u + ((j + 1 : ℕ) : ℝ) * c) • e = P0 + x • e := pe _ _ (by rw [hxcast])
    have hE2 : P0 + (u + (((j + 1 : ℕ) : ℝ) + 1) * c) • e = (P0 + x • e) + c • e := by
      rw [hsum]; exact pe _ _ (by rw [hxcast, hx]; ring)
    obtain ⟨WE, hVE0, hnWE⟩ := hHas (j + 1) hj
    rw [hE1, hE2] at hVE0
    have hnWE' : 0 < cross e (WE - (P0 + x • e)) := by rw [cross_shift3]; exact hnWE
    have hEast : East3 D₀ k m (P0 + x • e) e :=
      east_convert hαT S g hD hev2 hpt hAe hAJ x hVE0 hnWE' hUTG h1 h2 h3 hk hpm hpj hang
    have hnv : 1 ≤ n - (j + 1) := by omega
    have hrun' : CRun D₀ c (P0 + x • e) e (n - (j + 1)) := by
      refine ⟨fun s => t (j + 1 + s), fun s hs => ?_⟩
      obtain ⟨W, hV, hnW⟩ := hHas (j + 1 + s) (by omega)
      have q1 : P0 + (u + ((j + 1 + s : ℕ) : ℝ) * c) • e = (P0 + x • e) + ((s : ℝ) * c) • e := by
        rw [hsum]; exact pe _ _ (by rw [hx]; push_cast; ring)
      have q2 : P0 + (u + (((j + 1 + s : ℕ) : ℝ) + 1) * c) • e = (P0 + x • e) + (((s : ℝ) + 1) * c) • e := by
        rw [hsum]; exact pe _ _ (by rw [hx]; push_cast; ring)
      rw [q1, q2] at hV
      exact ⟨W, hV, by rw [cross_shift3]; exact hnW⟩
    have hstop' : StoppedAt D₀ (gammaT m k) ((P0 + x • e) + (((n - (j + 1) : ℕ) : ℝ) * c) • e) e := by
      have q : (P0 + x • e) + (((n - (j + 1) : ℕ) : ℝ) * c) • e = (P0 + u • e) + ((n : ℝ) * c) • e := by
        rw [hsum, hsum]; exact pe _ _ (by rw [hx, hn']; ring)
      rw [q]; exact hstopE
    exact east3_false D₀ k m (P0 + x • e) e hm1 hmk hco hMod hirr hnoγ hev hside'' (n - (j + 1)) hnv (by omega) hrun' hstop' hEast
  · -- the outer tile is west
    obtain ⟨W2, hVW0, hnW2⟩ := hHas j (by omega)
    have hW1 : P0 + (u + (j : ℝ) * c) • e = (P0 + x • e) - c • e := by
      rw [sub_eq_add_neg, ← neg_smul, hsum]; exact pe _ _ (by rw [hx]; ring)
    have hW2 : P0 + (u + ((j : ℝ) + 1) * c) • e = P0 + x • e := pe _ _ (by rw [hx])
    rw [hW1, hW2] at hVW0
    have hVW : HasV D₀ (t j) (P0 + x • e) ((P0 + x • e) - c • e) W2 := hVW0.swap
    have hnW2' : 0 < cross e (W2 - (P0 + x • e)) := by rw [cross_shift3]; exact hnW2
    have hRj' : (D.tile (t j)).localAngle (mkPt x 0) = α := hRj
    have hWest : West3 D₀ k m (P0 + x • e) e :=
      west_convert hαT S g hD hev2 hpt hAe hAJ x hVW hnW2' hRj' h1 h2 h3 hk hpm hpj hang
    have hU : (P0 + x • e) - (((j + 1 : ℕ) : ℝ) * c) • e = P0 + u • e := by
      rw [sub_eq_add_neg, ← neg_smul, hsum]; exact pe _ _ (by rw [hx, hxcast]; ring)
    have hrun'' : CRunT D₀ c ((P0 + x • e) - (((j + 1 : ℕ) : ℝ) * c) • e) e (j + 1) t := by
      rw [hU]; intro i hi; exact hrun i (by omega)
    have hstart'' : StoppedAtStart D₀ (gammaT m k) ((P0 + x • e) - (((j + 1 : ℕ) : ℝ) * c) • e) e := by
      rw [hU]; exact hstartS
    exact west3_false D₀ k m (P0 + x • e) e hm1 hmk hco hMod hirr hnoγ hev hside'' (j + 1) (by omega) (by omega) t hrun'' hstart'' hWest

end Erdos634.Draft.BRPFW4
