import Mathlib
import Erdos634.Draft.Wk54A
import Erdos634.Draft.Wk54B
import Erdos634.Draft.Wk54C
import Erdos634.Draft.Wk37T20

/-!
# Wk54D: Laczkovich, Combinatorica 10 (1990), Theorem 21 (pp. 294-296): geometry-side lemmas (the theorem itself is `Wk54E.thm21`) (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 21), Beeson-Zhang (the vertex-angle layer `svertex_A`, `ssum_cnt_vtx`, which already gives the print's equations (10), (11), (12) at EVERY tile vertex).

Printed Theorem 21.  "Let `Delta` be a triangle with angles `alpha <= beta <= gamma`, and let `P` be a convex polygon with angles `delta_i`.  If `Delta` tiles `P` then either
(i) there is an `i` such that `delta_i in {alpha, beta, gamma, pi - alpha, pi - beta, pi - gamma, 2 gamma}`, or (ii) `r_P = r_Delta <= 1`."
Formalization (readings R1-R4 of SUBATOM.md): `D : SimRD N` (similar tiles, reflections allowed), `P : ConvPoly M` (strictly convex, `delta_i < pi`), `D.region = P.carrier`;
`alpha beta gamma` are the model angles sorted (`alpha <= beta <= gamma`, realised by a permutation of the model corners); `r_P = rPoly P.angle`, `r_Delta = rAng alpha beta gamma`.
-/

open scoped Classical

namespace Erdos634.Draft.Wk54D

open Real Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal.RG Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.Graph
open Erdos634.Draft.Wk37L19B Erdos634.Draft.Wk37T20 Erdos634.Draft.Wk54A Erdos634.Draft.Wk54B Erdos634.Draft.Wk54C

theorem mem_LAng_fn (a : Fin 3 → ℝ) (l : Fin 3) : a l ∈ LAng (a 0) (a 1) (a 2) := by
  have h := mem_L (a 0) (a 1) (a 2) l
  have e : ![a 0, a 1, a 2] l = a l := by fin_cases l <;> rfl
  rwa [e] at h

theorem LAng_perm (a : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    LAng (a (σ 0)) (a (σ 1)) (a (σ 2)) = LAng (a 0) (a 1) (a 2) := by
  unfold LAng
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> exact mem_LAng_fn a _
  · refine Submodule.span_le.mpr ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have key : ∀ l : Fin 3, a l ∈ Submodule.span ℚ ({a (σ 0), a (σ 1), a (σ 2)} : Set ℝ) := by
      intro l
      have hl : l = σ (σ.symm l) := by simp
      rw [hl]
      generalize σ.symm l = j
      fin_cases j <;> exact Submodule.subset_span (by simp)
    rcases hx with rfl | rfl | rfl <;> exact key _

theorem sAsum_abc {N : ℕ} (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3)) (σ : Equiv.Perm (Fin 3)) (X : Plane) :
    sAsum D idx X = (scnt D idx X (σ 0) : ℝ) * D.model.angleAt (σ 0) + (scnt D idx X (σ 1) : ℝ) * D.model.angleAt (σ 1)
      + (scnt D idx X (σ 2) : ℝ) * D.model.angleAt (σ 2) := by
  unfold sAsum
  rw [← Equiv.sum_comp σ (fun l => (scnt D idx X l : ℝ) * D.model.angleAt l)]
  simp [Fin.sum_univ_three]

/-- `r_P = 0`: every polygon angle is a rational multiple of `pi` (the first half of the proof of `Wk37T20.thm20_iv`) -/
theorem angles_rat_of_rPoly_zero {M : ℕ} [NeZero M] (P : ConvPoly M) (h0 : rPoly P.angle = 0) (i : Fin M) :
    ∃ r : ℚ, P.angle i = (r : ℝ) * Real.pi := by
  set Lp := Submodule.span ℚ (Set.range P.angle) with hLp
  have hsum := poly_angle_sum P
  have hpiLp : Real.pi ∈ Lp := by
    have hM : 1 ≤ M - 2 := by have := P.three_le; omega
    have hsm : ∑ i : Fin M, P.angle i ∈ Lp :=
      Submodule.sum_mem _ (fun i _ => Submodule.subset_span ⟨i, rfl⟩)
    have h2 := Submodule.smul_mem Lp (((M - 2 : ℕ) : ℚ)⁻¹) hsm
    rw [hsum, Rat.smul_def] at h2
    have hne : ((M - 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : M - 2 ≠ 0)
    rw [show (((((M - 2 : ℕ) : ℚ)⁻¹ : ℚ)) : ℝ) = (((M - 2 : ℕ) : ℝ))⁻¹ by push_cast; rfl] at h2
    rwa [show ((((M - 2 : ℕ) : ℝ))⁻¹) * (((M - 2 : ℕ) : ℝ) * Real.pi) = Real.pi by field_simp] at h2
  have h0' : Module.finrank ℚ Lp - 1 = 0 := h0
  have hfin : Module.finrank ℚ Lp ≤ 1 := by omega
  haveI : Module.Finite ℚ Lp := Module.Finite.span_of_finite ℚ (Set.finite_range _)
  have hpi0 : (⟨Real.pi, hpiLp⟩ : Lp) ≠ 0 := fun h => Real.pi_pos.ne' (congrArg Subtype.val h)
  have hfin1 : Module.finrank ℚ Lp = 1 := by
    have : 0 < Module.finrank ℚ Lp := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hpi0⟩
    omega
  have hone := (finrank_eq_one_iff_of_nonzero' _ hpi0).mp hfin1
  obtain ⟨r, hr⟩ := hone ⟨P.angle i, Submodule.subset_span ⟨i, rfl⟩⟩
  refine ⟨r, ?_⟩
  have := congrArg Subtype.val hr
  simp only [Submodule.coe_smul] at this
  rw [← this, Rat.smul_def]

/-- `r_Delta = 1` forbids two independent rational relations `a alpha + b beta = s pi`, `A alpha + B beta = t pi` (the print's Cases 1, 2). -/
theorem noRat_of_rAng_one (α β γ : ℝ) (hs : α + β + γ = π) (h : rAng α β γ = 1) : NoRat α β := by
  intro a b A B s t hdet h1 h2
  have hpi := Real.pi_pos
  have hd : ((a * B - b * A : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hdet
  have hα : α = (((B : ℚ) * s - b * t) / ((a * B - b * A : ℤ) : ℚ) : ℚ) * π := by
    push_cast at hd ⊢
    rw [div_mul_eq_mul_div, eq_div_iff hd]
    linear_combination (B : ℝ) * h1 - (b : ℝ) * h2
  have hβ : β = (((a : ℚ) * t - A * s) / ((a * B - b * A : ℤ) : ℚ) : ℚ) * π := by
    push_cast at hd ⊢
    rw [div_mul_eq_mul_div, eq_div_iff hd]
    linear_combination (a : ℝ) * h2 - (A : ℝ) * h1
  set x : ℚ := ((B : ℚ) * s - b * t) / ((a * B - b * A : ℤ) : ℚ) with hx
  set y : ℚ := ((a : ℚ) * t - A * s) / ((a * B - b * A : ℤ) : ℚ) with hy
  have hle : LAng α β γ ≤ Submodule.span ℚ ({π} : Set ℝ) := by
    unfold LAng
    refine Submodule.span_le.mpr ?_
    have hmem : ∀ z : ℚ, (z : ℝ) * π ∈ Submodule.span ℚ ({π} : Set ℝ) := by
      intro z
      have := Submodule.smul_mem (Submodule.span ℚ ({π} : Set ℝ)) z (Submodule.subset_span (Set.mem_singleton π))
      rwa [Rat.smul_def] at this
    intro u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl
    · rw [hα]; exact hmem x
    · rw [hβ]; exact hmem y
    · have : u = ((1 - x - y : ℚ) : ℝ) * π := by push_cast; linear_combination hs - hα - hβ
      rw [this]; exact hmem _
  have hpi0 : π ≠ 0 := hpi.ne'
  have h1' : Module.finrank ℚ (Submodule.span ℚ ({π} : Set ℝ)) = 1 := finrank_span_singleton hpi0
  have := Submodule.finrank_mono hle
  unfold rAng at h
  omega

end Erdos634.Draft.Wk54D

#print axioms Erdos634.Draft.Wk54D.LAng_perm
#print axioms Erdos634.Draft.Wk54D.sAsum_abc
#print axioms Erdos634.Draft.Wk54D.angles_rat_of_rPoly_zero
#print axioms Erdos634.Draft.Wk54D.noRat_of_rAng_one
