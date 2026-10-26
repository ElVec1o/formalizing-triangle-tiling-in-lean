import Mathlib
import Erdos634.Draft.BRPFW4L34c2

/-!
Credit: Michael Beeson and Rosu (Lemma 34, Case 2 = mirror image of Case 1), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, Lemma 34 helper pieces c3: Case 2 from Case 1 by the reflection of the side  (NOTE/UNAUDITED)
`case2_of_case1 : L34Case1 -> L34Case2`.  The dissection is moved by the reflection `phi = mirrorIso e (P0 + (L/2) e)`: it keeps `P0, e, L` as a side with the target to the north, swaps the two ends (west end hypothesis of the image = east end hypothesis of the original), reverses the run (`t' i = t (n-1-i)`, `u' = L - u - n k^2`) and exchanges the two stopped ends.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.SideRun Erdos634.DissectionMap

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

theorem isoCD_localAngle_hasV (φ : Plane ≃ᵃⁱ[ℝ] Plane) {D : CongruentDissection N} {t : Fin N} {A B C : Plane}
    (h : HasV D t A B C) : ((isoCD φ D).tile t).localAngle (φ A) = (D.tile t).localAngle A := by
  obtain ⟨k, m, j, -, -, -, hk, -, -⟩ := h
  rw [← hk]; exact isoCD_localAngle φ D t k

theorem case2_of_case1 : L34Case1 → L34Case2 := by
  intro H1 N D k m P0 e L hm1 hmk hco hyp hEndE u n t hn1 hnk hu hun hrun hstS hstE hang
  obtain ⟨hs, hirr, hng, he, hP0, hP1, hL, hnorth⟩ := hyp
  set m0 : Plane := P0 + (L / 2) • e with hm0
  set φ : Plane ≃ᵃⁱ[ℝ] Plane := mirrorIso e m0 with hφdef
  set D' : CongruentDissection N := isoCD φ D with hD'
  have hφ : ∀ s : ℝ, φ (P0 + s • e) = P0 + (L - s) • e := fun s => mirror_line he P0 L s
  have hφ0 : φ P0 = P0 + L • e := by
    have := hφ 0; simpa using this
  have hφL : φ (P0 + L • e) = P0 := by
    have := hφ L; simpa using this
  have hinv : ∀ x, φ (φ x) = x := fun x => mirror_involutive m0 x he
  have hsub : ∀ x y, φ x - φ y = rhoLin e (x - y) := fun x y => mirror_sub he m0 x y
  have hrhoe : ∀ c : ℝ, rhoLin e (c • e) = -(c • e) := by
    intro c; rw [map_smul, rho_e he]; module
  set c : ℝ := (k : ℝ) ^ 2 with hc
  set u' : ℝ := L - u - (n : ℝ) * c with hu'
  -- the hypotheses for the image
  have hyp' : L34Hyp D' k m P0 e L := by
    refine ⟨hs, hirr, ?_, he, ?_, ?_, hL, ?_⟩
    · intro t' i hmem
      obtain ⟨j, hj⟩ := hmem
      have hj' : D.target.pts j = (D.tile t').pts i := φ.injective hj
      have := hng t' i ⟨j, hj'⟩
      rw [isoCD_tile_pts, isoCD_localAngle]
      exact this
    · obtain ⟨j, hj⟩ := hP1
      exact ⟨j, by rw [isoCD_target_pts, hj, hφL]⟩
    · obtain ⟨j, hj⟩ := hP0
      exact ⟨j, by rw [isoCD_target_pts, hj, hφ0]⟩
    · intro y hy
      have hcar : D'.target.carrier = φ.toAffineEquiv '' D.target.carrier := mapTri_carrier _ _
      rw [hcar] at hy
      obtain ⟨y0, hy0, rfl⟩ := hy
      have h1 : φ.toAffineEquiv y0 - P0 = rhoLin e (y0 - (P0 + L • e)) := by
        rw [← hsub]; show φ y0 - P0 = φ y0 - φ (P0 + L • e); rw [hφL]
      rw [h1, cross_rho he]
      have := hnorth y0 hy0
      have e2 : cross e (y0 - (P0 + L • e)) = cross e (y0 - P0) := by
        simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e2]; exact this
  -- the west end hypothesis of the image
  have hEndW' : L34EndW D' k m P0 e := by
    intro i₀ E W hV hd hE hα
    have hV' : HasV D i₀ (P0 + L • e) (φ E) (φ W) := by
      rw [← isoCD_hasV_iff φ, hφL, hinv, hinv]; exact hV
    have hd' : dist (φ W) (P0 + L • e) = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
      rw [← hφ0, φ.dist_map]; exact hd
    have hE' : φ E = (P0 + L • e) - ((k : ℝ) ^ 2) • e := by
      rw [hE, ← hc]
      have := hφ c
      rw [this]; module
    have hα' : (D.tile i₀).localAngle (P0 + L • e) = alphaT m k := by
      obtain ⟨k0, m1, j0, h1, h2, h3, hk0, -, -⟩ := hV'
      have hP : P0 = φ ((D.tile i₀).pts k0) := by rw [hk0, hφL]
      rw [hP, isoCD_localAngle] at hα
      rw [← hk0]; exact hα
    obtain ⟨T', hne, X, Y, tt, htt, hVT, hX, hdist⟩ := hEndE i₀ (φ E) (φ W) hV' hd' hE' hα'
    refine ⟨T', hne, φ X, φ Y, tt, htt, ?_, ?_, ?_⟩
    · have := isoCD_hasV φ hVT
      rwa [hφL] at this
    · have h1 : φ X - P0 = tt • (W - P0) := by
        have e1 : φ X - φ (P0 + L • e) = rhoLin e (X - (P0 + L • e)) := hsub _ _
        rw [hφL] at e1
        rw [e1, hX]
        have e2 : (P0 + L • e) + tt • (φ W - (P0 + L • e)) - (P0 + L • e) = tt • (φ W - (P0 + L • e)) := by abel
        rw [e2, map_smul]
        have e3 : rhoLin e (φ W - (P0 + L • e)) = W - P0 := by
          rw [← hsub, hinv, hφL]
        rw [e3]
      rw [← h1]; abel
    · have h2 : dist (φ X) P0 = dist X (P0 + L • e) := by
        have := φ.dist_map X (P0 + L • e)
        rw [hφL] at this; exact this
      rw [h2]; exact hdist
  -- the reversed run
  set t' : ℕ → Fin N := fun i => t (n - 1 - i) with ht'
  have hcast : ∀ i : ℕ, i < n → ((n - 1 - i : ℕ) : ℝ) = (n : ℝ) - 1 - i := by
    intro i hi
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have hVn : φ ((P0 + u • e) + ((n : ℝ) * c) • e) = P0 + u' • e := by
    have : (P0 + u • e) + ((n : ℝ) * c) • e = P0 + (u + (n : ℝ) * c) • e := by module
    rw [this, hφ]; congr 2; rw [hu']; ring
  have hVn' : φ (P0 + u • e) = (P0 + u' • e) + ((n : ℝ) * c) • e := by
    rw [show P0 + u • e = P0 + u • e from rfl, hφ]
    have : (P0 + u' • e) + ((n : ℝ) * c) • e = P0 + (u' + (n : ℝ) * c) • e := by module
    rw [this]; congr 2; rw [hu']; ring
  have hrun' : CRunT D' c (P0 + u' • e) e n t' := by
    intro i hi
    obtain ⟨W, hV, hnW⟩ := hrun (n - 1 - i) (by omega)
    have hc1 := hcast i hi
    refine ⟨φ W, ?_, ?_⟩
    · have hA : φ ((P0 + u • e) + (((n - 1 - i : ℕ) : ℝ) * c) • e)
          = (P0 + u' • e) + (((i : ℝ) + 1) * c) • e := by
        have : (P0 + u • e) + (((n - 1 - i : ℕ) : ℝ) * c) • e = P0 + (u + (((n - 1 - i : ℕ) : ℝ)) * c) • e := by module
        have this2 : (P0 + u' • e) + (((i : ℝ) + 1) * c) • e = P0 + (u' + ((i : ℝ) + 1) * c) • e := by module
        rw [this, hφ, this2, hc1, hu']; congr 2; ring
      have hB : φ ((P0 + u • e) + ((((n - 1 - i : ℕ) : ℝ) + 1) * c) • e)
          = (P0 + u' • e) + (((i : ℝ)) * c) • e := by
        have : (P0 + u • e) + ((((n - 1 - i : ℕ) : ℝ) + 1) * c) • e = P0 + (u + ((((n - 1 - i : ℕ) : ℝ)) + 1) * c) • e := by module
        have this2 : (P0 + u' • e) + (((i : ℝ)) * c) • e = P0 + (u' + ((i : ℝ)) * c) • e := by module
        rw [this, hφ, this2, hc1, hu']; congr 2; ring
      have := (isoCD_hasV φ hV).swap
      rw [hA, hB] at this
      exact this
    · have e1 : φ W - (P0 + u' • e) = rhoLin e (W - ((P0 + u • e) + ((n : ℝ) * c) • e)) := by
        rw [← hVn, ← hsub]
      rw [e1, cross_rho he]
      have e2 : cross e (W - ((P0 + u • e) + ((n : ℝ) * c) • e)) = cross e (W - (P0 + u • e)) := by
        simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [e2]; exact hnW
  have hstS' : StoppedAtStart D' (gammaT m k) (P0 + u' • e) e := by
    rcases hstE with hv | ⟨t1, δ, W, hδ, hV, hγ⟩
    · left
      obtain ⟨j, hj⟩ := hv
      refine ⟨j, ?_⟩
      rw [isoCD_target_pts, hj, hVn]
    · right
      refine ⟨t1, δ, φ W, hδ, ?_, ?_⟩
      · have h1 := isoCD_hasV φ hV
        have h2 : φ ((P0 + u • e) + ((n : ℝ) * c) • e + δ • e) = (P0 + u' • e) - δ • e := by
          have e1 : φ ((P0 + u • e) + ((n : ℝ) * c) • e + δ • e) - φ ((P0 + u • e) + ((n : ℝ) * c) • e)
              = rhoLin e (δ • e) := by rw [hsub]; congr 1; abel
          rw [hVn] at e1
          rw [hrhoe] at e1
          have := eq_add_of_sub_eq e1
          rw [this]; module
        rw [hVn, h2] at h1
        exact h1
      · have := isoCD_localAngle_hasV φ hV
        rw [hVn] at this
        rw [this]; exact hγ
  have hstE' : StoppedAt D' (gammaT m k) ((P0 + u' • e) + ((n : ℝ) * c) • e) e := by
    rw [← hVn']
    rcases hstS with hv | ⟨t1, δ, W, hδ, hV, hγ⟩
    · left
      obtain ⟨j, hj⟩ := hv
      refine ⟨j, ?_⟩
      rw [isoCD_target_pts, hj]
    · right
      refine ⟨t1, δ, φ W, hδ, ?_, ?_⟩
      · have h1 := isoCD_hasV φ hV
        have h2 : φ ((P0 + u • e) - δ • e) = φ (P0 + u • e) + δ • e := by
          have e1 : φ ((P0 + u • e) - δ • e) - φ (P0 + u • e) = rhoLin e (-(δ • e)) := by
            rw [hsub]; congr 1; abel
          rw [map_neg, hrhoe] at e1
          have := eq_add_of_sub_eq e1
          rw [this]; simp only [neg_neg]; abel
        rw [h2] at h1
        exact h1
      · have := isoCD_localAngle_hasV φ hV
        rw [this]; exact hγ
  -- the first tile of the image is the last tile of the original
  have hα' : (D'.tile (t' 0)).localAngle (P0 + u' • e) = alphaT m k := by
    obtain ⟨W, hV, -⟩ := hrun (n - 1) (by omega)
    have hB : (P0 + u • e) + ((((n - 1 : ℕ) : ℝ) + 1) * c) • e = (P0 + u • e) + ((n : ℝ) * c) • e := by
      congr 3; rw [Nat.cast_sub hn1]; simp
    rw [hB] at hV
    have := isoCD_localAngle_hasV φ hV.swap
    rw [hVn] at this
    have e0 : t' 0 = t (n - 1) := by simp [ht']
    rw [e0, this]; exact hang
  exact H1 N D' k m P0 e L hm1 hmk hco hyp' hEndW' u' n t' hn1 hnk (by rw [hu']; nlinarith) (by rw [hu']; linarith)
    hrun' hstS' hstE' hα'

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.case2_of_case1
