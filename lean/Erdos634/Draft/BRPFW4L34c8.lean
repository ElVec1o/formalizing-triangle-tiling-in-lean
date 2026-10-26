import Mathlib
import Erdos634.Draft.BRPFW4L34c7
import Erdos634.Draft.BRPFW4Wit2

/-!
Credit: Michael Beeson and Rosu (Lemma 34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4, Lemma 34 helper pieces c8: witness and negative control for the mirror and the bridge  (NOTE/UNAUDITED)
* `mirror_run`: the reversal of a run under the reflection `mirrorIso e (P0 + (L/2) e)`: `CRunT D c (P0 + u e) e n t` gives `CRunT (isoCD phi D) c (P0 + (L - u - n c) e) e n (i -> t (n-1-i))` (the step of `case2_of_case1`).
* `mirror_run_witness`: it applied to the real one-tile dissection `twD` of the tile `(2,3,4)` (`BRPFW4Wit1.crun_witness`), side `[(0,0),(4,0)]`.
* `twD_gamma_obstruction`: the standing assumption "no tile has its gamma angle at a vertex of `T`" FAILS on the one-tile dissection `twD` (a tiling of a triangle similar to the tile, whose gamma vertex is a vertex of `T`): a negative control for the premise.
  (The premise IS satisfied by the scaled 99-tiling `BRPFW4S7Wit.D99s`: see `BRPFW4L34c9.l34Hyp_witness`.)
-/

open scoped Classical
open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.SideRun Erdos634.BaseBetaTargetCoord

namespace Erdos634.Draft.BRPFW4

variable {N : ℕ}

theorem mirror_run {e : Plane} (he : ‖e‖ = 1) (D : CongruentDissection N) (P0 : Plane) (L u c : ℝ) (n : ℕ)
    (t : ℕ → Fin N) (hrun : CRunT D c (P0 + u • e) e n t) :
    CRunT (isoCD (mirrorIso e (P0 + (L / 2) • e)) D) c (P0 + (L - u - (n : ℝ) * c) • e) e n (fun i => t (n - 1 - i)) := by
  set φ : Plane ≃ᵃⁱ[ℝ] Plane := mirrorIso e (P0 + (L / 2) • e) with hφdef
  have hφ : ∀ s : ℝ, φ (P0 + s • e) = P0 + (L - s) • e := fun s => mirror_line he P0 L s
  have hsub : ∀ x y, φ x - φ y = rhoLin e (x - y) := fun x y => mirror_sub he _ x y
  set u' : ℝ := L - u - (n : ℝ) * c with hu'
  have hcast : ∀ i : ℕ, i < n → ((n - 1 - i : ℕ) : ℝ) = (n : ℝ) - 1 - i := by
    intro i hi
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have hVn : φ ((P0 + u • e) + ((n : ℝ) * c) • e) = P0 + u' • e := by
    have : (P0 + u • e) + ((n : ℝ) * c) • e = P0 + (u + (n : ℝ) * c) • e := by module
    rw [this, hφ]; congr 2; rw [hu']; ring
  intro i hi
  obtain ⟨W, hV, hnW⟩ := hrun (n - 1 - i) (by omega)
  have hc1 := hcast i hi
  refine ⟨φ W, ?_, ?_⟩
  · have hA : φ ((P0 + u • e) + (((n - 1 - i : ℕ) : ℝ) * c) • e)
        = (P0 + u' • e) + (((i : ℝ) + 1) * c) • e := by
      have this1 : (P0 + u • e) + (((n - 1 - i : ℕ) : ℝ) * c) • e = P0 + (u + (((n - 1 - i : ℕ) : ℝ)) * c) • e := by module
      have this2 : (P0 + u' • e) + (((i : ℝ) + 1) * c) • e = P0 + (u' + ((i : ℝ) + 1) * c) • e := by module
      rw [this1, hφ, this2, hc1, hu']; congr 2; ring
    have hB : φ ((P0 + u • e) + ((((n - 1 - i : ℕ) : ℝ) + 1) * c) • e)
        = (P0 + u' • e) + (((i : ℝ)) * c) • e := by
      have this1 : (P0 + u • e) + ((((n - 1 - i : ℕ) : ℝ) + 1) * c) • e = P0 + (u + ((((n - 1 - i : ℕ) : ℝ)) + 1) * c) • e := by module
      have this2 : (P0 + u' • e) + (((i : ℝ)) * c) • e = P0 + (u' + ((i : ℝ)) * c) • e := by module
      rw [this1, hφ, this2, hc1, hu']; congr 2; ring
    have := (isoCD_hasV φ hV).swap
    rw [hA, hB] at this
    exact this
  · have e1 : φ W - (P0 + u' • e) = rhoLin e (W - ((P0 + u • e) + ((n : ℝ) * c) • e)) := by
      rw [← hVn, ← hsub]
    rw [e1, cross_rho he]
    have e2 : cross e (W - ((P0 + u • e) + ((n : ℝ) * c) • e)) = cross e (W - (P0 + u • e)) := by
      simp only [cross, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [e2]; exact hnW

/-- the mirror of the run witness of the one-tile dissection `twD` -/
theorem mirror_run_witness :
    ∃ t' : ℕ → Fin 1, CRunT (isoCD (mirrorIso e1 (mkPt 0 0 + ((4 : ℝ) / 2) • e1)) twD) ((2 : ℕ) ^ 2 : ℝ)
      (mkPt 0 0 + ((4 : ℝ) - 0 - ((1 : ℕ) : ℝ) * ((2 : ℕ) ^ 2 : ℝ)) • e1) e1 1 t' := by
  obtain ⟨t, ht⟩ := crun_witness
  have ht' : CRunT twD ((2 : ℕ) ^ 2 : ℝ) (mkPt 0 0 + (0 : ℝ) • e1) e1 1 t := by
    intro i hi; simpa using ht i hi
  exact ⟨_, mirror_run norm_e1 twD (mkPt 0 0) 4 0 _ 1 t ht'⟩

/-- the standing assumption "no tile has gamma at a vertex of `T`" fails on the one-tile dissection of the tile `(2,3,4)` -/
theorem twD_gamma_obstruction :
    ¬ (∀ t (i : Fin 3), (twD.tile t).pts i ∈ Set.range twD.target.pts →
        (twD.tile t).localAngle ((twD.tile t).pts i) ≠ gammaT 1 2) := by
  intro h
  have hmem : (twD.tile 0).pts 2 ∈ Set.range twD.target.pts := ⟨2, rfl⟩
  have h2 := h 0 2 hmem
  apply h2
  have hA := angleData_tw
  have hrel := hA.hrel
  rw [Tri.localAngle_vertex]
  have e1' : cornerAngle ((twD.tile 0).pts 0) ((twD.tile 0).pts 2) ((twD.tile 0).pts 1) = 2 * alphaT 1 2 + betaT 1 2 := gamma_tw
  have h3 : (2 + 1 : Fin 3) = 0 := by decide
  have h4 : (2 + 2 : Fin 3) = 1 := by decide
  unfold gammaT
  rw [h3, h4, e1']
  linarith

end Erdos634.Draft.BRPFW4

#print axioms Erdos634.Draft.BRPFW4.mirror_run
#print axioms Erdos634.Draft.BRPFW4.mirror_run_witness
#print axioms Erdos634.Draft.BRPFW4.twD_gamma_obstruction
