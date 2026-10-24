import Erdos634.Draft.BeesonFan8FactC

/-!
# SpokeLabels 8, part 11: the line functional of the edge `PR` and the angles of Tile 1 from its `c` edge

NOTE, UNAUDITED.  Credit: Beeson-Rosu Lemma 31, Beeson 1206.2229 Lemma 8, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

* `exists_line_functional`: for a triangle `T` and a vertex index `qa`, a nonzero linear `f` and a number `c` with `f = c` at the two other vertices and `f = c - 1` at `T.pts qa`
  (the supporting line through the edge opposite `qa`, `T` on the side `f <= c`).
* `beta_c_edge`: Tile 1 with `beta` at `pts a` and `|pts a, pts pa| = c` has `alpha` at `pts pa`, `gamma` at the third vertex `pts ra` and `|pts pa, pts ra| = b`.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem exists_line_functional (T : Tri) (qa : Fin 3) :
    ∃ (f : Plane →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ (∀ j, j ≠ qa → f (T.pts j) = c) ∧ f (T.pts qa) = c - 1 := by
  set g := T.basis.coord qa with hg
  have hlin : ∀ y, g.linear y = g y - g 0 := by
    intro y
    have := g.map_vadd 0 y
    simp at this; linarith
  have e1 : ∀ j, j ≠ qa → g (T.pts j) = 0 := fun j hj => T.basis.coord_apply_ne (Ne.symm hj)
  have e2 : g (T.pts qa) = 1 := T.basis.coord_apply_eq qa
  refine ⟨-g.linear, g 0, ?_, fun j hj => ?_, ?_⟩
  · intro h
    have := congrArg (fun f : Plane →ₗ[ℝ] ℝ => f (T.pts qa)) h
    simp only [LinearMap.neg_apply, LinearMap.zero_apply, hlin, e2] at this
    -- -(1 - g 0) = 0 and also at another vertex -(0 - g 0) = 0 give 1 = 0
    have j0 : ∃ j, j ≠ qa := by
      by_cases h0 : qa = 0
      · exact ⟨1, by rw [h0]; decide⟩
      · exact ⟨0, fun h' => h0 h'.symm⟩
    obtain ⟨j, hj⟩ := j0
    have := congrArg (fun f : Plane →ₗ[ℝ] ℝ => f (T.pts j)) h
    simp only [LinearMap.neg_apply, LinearMap.zero_apply, hlin, e1 j hj] at this
    linarith
  · simp only [LinearMap.neg_apply, hlin, e1 j hj]; ring
  · simp only [LinearMap.neg_apply, hlin, e2]; ring

theorem beta_c_edge (D : CongruentDissection N) (i : Fin N) (a pa ra : Fin 3) (hpa : pa ≠ a) (hra : ra ≠ a) (hpr : pa ≠ ra)
    (h01 : mA D 0 ≠ mA D 1) (h02 : mA D 0 ≠ mA D 2) (h12 : mA D 1 ≠ mA D 2)
    (hβ : (D.tile i).localAngle ((D.tile i).pts a) = mA D 1)
    (hc : dist ((D.tile i).pts a) ((D.tile i).pts pa) = dist (D.model.pts 0) (D.model.pts 1))
    (hac : dist (D.model.pts 1) (D.model.pts 2) ≠ dist (D.model.pts 0) (D.model.pts 1)) :
    (D.tile i).localAngle ((D.tile i).pts pa) = mA D 0 ∧ (D.tile i).localAngle ((D.tile i).pts ra) = mA D 2 ∧
      dist ((D.tile i).pts pa) ((D.tile i).pts ra) = dist (D.model.pts 0) (D.model.pts 2) := by
  obtain ⟨σ, hang, hd⟩ := tile_sigma D i
  have hinj : ∀ k k' : Fin 3, mA D k = mA D k' → k = k' := by
    intro k k' h
    fin_cases k <;> fin_cases k' <;> first | rfl | (exfalso; first | exact h01 h | exact h01 h.symm | exact h02 h | exact h02 h.symm | exact h12 h | exact h12 h.symm)
  have hka : σ.symm a = 1 := by
    apply hinj
    have := hang (σ.symm a)
    rw [Equiv.apply_symm_apply, hβ] at this
    exact this.symm
  have hkp : σ.symm pa ≠ 1 := fun h => hpa (σ.symm.injective (h.trans hka.symm))
  have hkr : σ.symm ra ≠ 1 := fun h => hra (σ.symm.injective (h.trans hka.symm))
  have hkpr : σ.symm pa ≠ σ.symm ra := fun h => hpr (σ.symm.injective h)
  have hdc := hd 1 (σ.symm pa)
  rw [show σ 1 = a by rw [← hka]; simp, Equiv.apply_symm_apply] at hdc
  have hkp0 : σ.symm pa = 0 := by
    generalize σ.symm pa = kp at *
    fin_cases kp
    · rfl
    · exact absurd rfl hkp
    · exfalso; exact hac (hdc.trans hc)
  have hkr2 : σ.symm ra = 2 := by
    rw [hkp0] at hkpr
    generalize σ.symm ra = kr at *
    fin_cases kr
    · exact absurd rfl hkpr
    · exact absurd rfl hkr
    · rfl
  refine ⟨?_, ?_, ?_⟩
  · have := hang (σ.symm pa); rw [Equiv.apply_symm_apply, hkp0] at this; exact this
  · have := hang (σ.symm ra); rw [Equiv.apply_symm_apply, hkr2] at this; exact this
  · have := hd (σ.symm pa) (σ.symm ra)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hkp0, hkr2] at this
    exact this.symm

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.exists_line_functional
#print axioms Erdos634.Draft.BeesonFan.beta_c_edge
