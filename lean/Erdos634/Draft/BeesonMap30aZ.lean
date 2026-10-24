import Mathlib
import Erdos634.Draft.BeesonMap18b
import Erdos634.Draft.FluxCancel
import Erdos634.Draft.FluxTurn
import Erdos634.Draft.LaczFormalFluxPolyWit

/-!
# Beeson-Zhang (arXiv 2604.01314v1), Lemma 4.4: `Φ(T)` equals the sum of `Φ` over the boundary segments

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, Sect. 4.2, Lemma 4.4; `Φ` introduced by Laczkovich, DCG 48 (2012) p. 351),
Beeson-Rosu, Zhang, Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed: for a tiling `T` by `(α, β, 2π/3)` with non-commensurable angles, `Φ(T)` (sum of `Φ(PQ)` over all directed tile edges, `Φ(PQ) = |PQ| Φ(θ)`,
`Φ(j π/3 + k α) = (-1)^j`) equals the sum of `Φ(PQ)` over the counterclockwise boundary segments.

Here `phiW α d = Φ(arg d)` as a real weight on the unit directions `Dir` (`0` off `A`; the printed Lemma 4.2 puts every tile edge direction in `A`, and
`Φ` is `2π`-periodic on `A`, so the representative `arg ∈ (-π, π]` is immaterial).  `phiW_odd` is the content `Φ(θ+π) = -Φ(θ)` (Lemma 4.3 with `π = 3·π/3`).
`lemma44_poly`: for ANY dissection of a strictly convex polygon into triangles (no congruence, not edge to edge needed), `Σ_tiles flux phiW = P.flux phiW`.
`lemma44_cd`: the same for a `CongruentDissection` (triangle target).  Proof: the corpus's `flux_cancel` for an odd weight; the printed maximal-line grouping is
`interior_flux_zero`.  NOT here: Lemma 4.2 (directions lie in `A`; the statement above holds with `Φ := 0` off `A`, and agrees with the printed `Φ` on `A`).
Witness: `wit_lemma44` on the unit-square tiling with `α = 1` (so `phiW` is a genuine weight with `phiW (1,0) = 1`, `phiW (-1,0) = -1`).
-/

open Erdos634 Erdos634.RegionDissection Erdos634.Geometry Erdos634.BeesonCol6 Erdos634.Draft.BeesonMap18b

namespace Erdos634.Draft.BeesonMap30aZ

theorem phi_not {α θ : ℝ} (h : ¬ InA α θ) : Phi α θ = 0 := by
  unfold Phi; rw [dif_neg h]

/-- `π` shifted by any odd multiple (`Φ(θ + (2m+1)π) = -Φ(θ)`) , in `A`. -/
theorem phi_shift_odd {α : ℝ} (hα : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) (θ : ℝ) (m : ℤ) :
    (InA α θ ↔ InA α (θ + (2 * m + 1) * Real.pi)) ∧
      Phi α (θ + (2 * m + 1) * Real.pi) = - Phi α θ := by
  have hψ : InA α ((2 * m + 1) * Real.pi) := ⟨6 * m + 3, 0, by push_cast; ring⟩
  have hψ' : InA α (-((2 * m + 1) * Real.pi)) := ⟨-(6 * m + 3), 0, by push_cast; ring⟩
  have hphi : Phi α ((2 * m + 1) * Real.pi) = -1 := by
    have : ((2 * m + 1) * Real.pi : ℝ) = ((6 * m + 3 : ℤ) : ℝ) * (Real.pi / 3) + ((0 : ℤ) : ℝ) * α := by
      push_cast; ring
    rw [this, phi_eq hα]
    unfold sg
    have : ¬ Even (6 * m + 3) := by rw [Int.not_even_iff_odd]; exact ⟨3 * m + 1, by ring⟩
    simp [this]
  refine ⟨⟨fun h => (phi_mul hα h hψ).1, fun h => ?_⟩, ?_⟩
  · have := (phi_mul hα h hψ').1
    simpa using this
  · by_cases h : InA α θ
    · rw [(phi_mul hα h hψ).2, hphi]; ring
    · have h' : ¬ InA α (θ + (2 * m + 1) * Real.pi) := by
        intro h2
        apply h
        have := (phi_mul hα h2 hψ').1
        simpa using this
      rw [phi_not h, phi_not h']; simp

/-- The Beeson-Zhang `Φ` as a real weight on unit directions. -/
noncomputable def phiW (α : ℝ) (d : Dir) : ℝ := (Phi α (Complex.arg (toC d.1)) : ℝ)

theorem phiW_odd {α : ℝ} (hα : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) (d : Dir) :
    phiW α (Dir.neg d) = - phiW α d := by
  have h := Dir.angle_neg d
  unfold Dir.angle at h
  rw [← Real.Angle.coe_add, Real.Angle.angle_eq_iff_two_pi_dvd_sub] at h
  obtain ⟨m, hm⟩ := h
  have e : Complex.arg (toC (Dir.neg d).1) = Complex.arg (toC d.1) + (2 * m + 1) * Real.pi := by
    linarith
  unfold phiW
  rw [e, (phi_shift_odd hα _ m).2]
  push_cast; ring

section Poly
open Erdos634.Draft.LaczFormal.Thm21

/-- **Beeson-Zhang Lemma 4.4, convex polygon target.** -/
theorem lemma44_poly {M N : ℕ} [NeZero M] (P : ConvPoly M) (R : RegionDissection N) (hR : R.region = P.carrier)
    {α : ℝ} (hα : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) :
    ∑ i, (R.tile i).flux (phiW α) = P.flux (phiW α) :=
  P.flux_cancel R hR _ (phiW_odd hα)

end Poly

/-- **Beeson-Zhang Lemma 4.4, triangle target (real congruent dissection).** -/
theorem lemma44_cd {N : ℕ} (D : CongruentDissection N) {α : ℝ} (hα : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) :
    ∑ i, (D.tile i).flux (phiW α) = D.target.flux (phiW α) :=
  D.flux_cancel _ (phiW_odd hα)

/-- Witness: unit-square tiling, `α = 1`. -/
theorem wit_lemma44 :
    (¬ ∃ q : ℚ, (1 : ℝ) = (q : ℝ) * Real.pi) ∧
    ∑ i, (Erdos634.Draft.LaczFormal.Thm21.sqTiling.C.toRegionDissection.tile i).flux (phiW 1) =
      Erdos634.Draft.LaczFormal.Thm21.sqTiling.P.flux (phiW 1) :=
  ⟨Erdos634.BeesonCol6.phi_wit.1,
    lemma44_poly _ _ Erdos634.Draft.LaczFormal.Thm21.sqTiling.region_eq Erdos634.BeesonCol6.phi_wit.1⟩

/-- `phiW 1` is not identically zero: it is `+1` on the direction `(1,0)`, `-1` on `(-1,0)`. -/
theorem phiW_pos_dir : ∃ d : Dir, phiW 1 d = 1 ∧ phiW 1 (Dir.neg d) = -1 := by
  have hα := Erdos634.BeesonCol6.phi_wit.1
  have hn : ‖(!₂[(1 : ℝ), 0] : Plane)‖ = 1 := by simp [EuclideanSpace.norm_eq]
  refine ⟨⟨!₂[(1 : ℝ), 0], hn⟩, ?_, ?_⟩
  · have : Complex.arg (toC (!₂[(1 : ℝ), 0] : Plane)) = 0 := by
      rw [toC_apply]; simp
    show ((Phi 1 (Complex.arg (toC (!₂[(1 : ℝ), 0] : Plane))) : ℤ) : ℝ) = 1
    rw [this]
    have h0 : (0 : ℝ) = ((0 : ℤ) : ℝ) * (Real.pi / 3) + ((0 : ℤ) : ℝ) * 1 := by simp
    rw [h0, phi_eq hα]; simp [sg]
  · rw [phiW_odd hα]
    have : Complex.arg (toC (!₂[(1 : ℝ), 0] : Plane)) = 0 := by
      rw [toC_apply]; simp
    show - ((Phi 1 (Complex.arg (toC (!₂[(1 : ℝ), 0] : Plane))) : ℤ) : ℝ) = -1
    rw [this]
    have h0 : (0 : ℝ) = ((0 : ℤ) : ℝ) * (Real.pi / 3) + ((0 : ℤ) : ℝ) * 1 := by simp
    rw [h0, phi_eq hα]; simp [sg]

end Erdos634.Draft.BeesonMap30aZ

#print axioms Erdos634.Draft.BeesonMap30aZ.phiW_odd
#print axioms Erdos634.Draft.BeesonMap30aZ.lemma44_poly
#print axioms Erdos634.Draft.BeesonMap30aZ.lemma44_cd
#print axioms Erdos634.Draft.BeesonMap30aZ.wit_lemma44
#print axioms Erdos634.Draft.BeesonMap30aZ.phiW_pos_dir
