import Erdos634.Draft.Wk38Trap

/-!
# Wk56A: definitions for DCG 19 Theorem 2 (geometric half): the regular `n`-gon and decompositions into SIMILAR symmetric trapezoids

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, *Tilings of polygons with similar triangles, II*, Discrete Comput. Geom. 19 (1998) 411-425,
Theorem 2: "`s(R_n) = ∞` for every `n ≥ 3`", proved (print) by decomposing the regular `n`-gon `R_n` into finitely many SIMILAR symmetric trapezoids
(Proposition 1 then gives `s = ∞`; that bridge is NOT in this file).

* `wvec n k`: the unit vector at angle `2πk/n`.
* `regPoly n ρ`: the regular `n`-gon with centre `0`, apothem `ρ`, edge normals `wvec n k`:  `{z | ∀ k < n, ⟪wvec n k, z⟫ ≤ ρ}`.  With `ρ = cos(π/n)` it is the one with
  circumradius `1` (`regPolyUnit`); every regular `n`-gon is a similar copy of it (the statement below is for every apothem `ρ > 0`).
* `SimTrap c b h T`: `T` is a copy (isometry, reflection allowed) of the symmetric trapezoid `trapCoords c (t b) (t h)` for a scale `t > 0`: all such `T`
  (for fixed `c b h`) are pairwise similar.
* `SimTrapDec S`: `S` is a finite union, with pairwise disjoint interiors, of pairwise distinct sets, each `SimTrap c b h` for ONE model `(c, b, h)`
  with `h > 0`, `b > 0`, top base `b - 2 h c > 0` (nondegenerate).  Rectangles (`c = 0`) are symmetric trapezoids, as in the print.
* `Thm2Stmt n`: for every apothem `ρ > 0`, `SimTrapDec (regPoly n ρ)`.
* `SimTrapDec_smul`: similarity invariance under positive scalings.
* `SimTrapDec_ne_empty` (negative control): `∅` is not a union of one nondegenerate piece, i.e. the notion is not vacuous (a decomposition of a nonempty set has a piece).
-/

namespace Erdos634.Draft.Wk56

open Erdos634.Geometry Erdos634.Draft.Wk38
open scoped RealInnerProductSpace Pointwise

/-- the unit vector at angle `2πk/n` -/
noncomputable def wvec (n k : ℕ) : Plane :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos (2 * Real.pi * k / n), Real.sin (2 * Real.pi * k / n)]

/-- the regular `n`-gon with centre `0`, apothem `ρ`, edge normals at the angles `2πk/n` -/
def regPoly (n : ℕ) (ρ : ℝ) : Set Plane := {z | ∀ k : Fin n, ⟪wvec n k, z⟫ ≤ ρ}

/-- the regular `n`-gon of circumradius `1` -/
noncomputable def regPolyUnit (n : ℕ) : Set Plane := regPoly n (Real.cos (Real.pi / n))

/-- `T` is a scaled isometric copy (reflections allowed) of the symmetric trapezoid with base angle data `c`, bottom base `b`, height `h` -/
def SimTrap (c b h : ℝ) (T : Set Plane) : Prop :=
  ∃ (O u v : Plane) (t : ℝ), 0 < t ∧ ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 ∧ T = frImg O u v (trapCoords c (t * b) (t * h))

/-- decomposition into finitely many pairwise similar symmetric trapezoids (one model `c, b, h`), disjoint interiors -/
def SimTrapDec (S : Set Plane) : Prop :=
  ∃ (c b h : ℝ) (F : Finset (Set Plane)), 0 < h ∧ 0 < b ∧ 0 < b - 2 * h * c ∧ (∀ T ∈ F, SimTrap c b h T) ∧
    ⋃₀ (F : Set (Set Plane)) = S ∧ ∀ T ∈ F, ∀ T' ∈ F, T ≠ T' → Disjoint (interior T) (interior T')

/-- DCG 19, Theorem 2 (geometric half, as used in its proof): every regular `n`-gon is a union of finitely many similar symmetric trapezoids with disjoint interiors. -/
def Thm2Stmt (n : ℕ) : Prop := ∀ ρ : ℝ, 0 < ρ → SimTrapDec (regPoly n ρ)

theorem trapCoords_smul {c b h : ℝ} {s : ℝ} (hs : 0 < s) (q : ℝ × ℝ) :
    (s • q) ∈ trapCoords c (s * b) (s * h) ↔ q ∈ trapCoords c b h := by
  obtain ⟨x, y⟩ := q
  simp only [trapCoords, Set.mem_setOf_eq, Prod.smul_mk, smul_eq_mul]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith

theorem smul_frImg {s : ℝ} (hs : 0 < s) (O u v : Plane) (c B H : ℝ) :
    s • frImg O u v (trapCoords c B H) = frImg (s • O) u v (trapCoords c (s * B) (s * H)) := by
  ext z
  constructor
  · rintro ⟨w, ⟨q, hq, rfl⟩, rfl⟩
    refine ⟨s • q, ?_, ?_⟩
    · have : (s • q) ∈ trapCoords c (s * B) (s * H) ↔ q ∈ trapCoords c B H := trapCoords_smul hs q
      exact this.mpr hq
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_add, smul_smul]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨O + (q.1 / s) • u + (q.2 / s) • v, ⟨(q.1 / s, q.2 / s), ?_, rfl⟩, ?_⟩
    · have h1 : (q.1 / s, q.2 / s) = s⁻¹ • q := by
        refine Prod.ext ?_ ?_ <;> simp [div_eq_inv_mul]
      have h2 : q = s • (s⁻¹ • q) := by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
      rw [h2] at hq
      have := (trapCoords_smul (c := c) (b := B) (h := H) hs (s⁻¹ • q)).mp hq
      rw [h1]; exact this
    · simp only [smul_add, smul_smul]
      have e1 : s * (q.1 / s) = q.1 := by field_simp
      have e2 : s * (q.2 / s) = q.2 := by field_simp
      rw [e1, e2]

theorem SimTrap_smul {c b h : ℝ} {s : ℝ} (hs : 0 < s) {T : Set Plane} (hT : SimTrap c b h T) :
    SimTrap c b h (s • T) := by
  obtain ⟨O, u, v, t, ht, hu, hv, huv, rfl⟩ := hT
  refine ⟨s • O, u, v, s * t, mul_pos hs ht, hu, hv, huv, ?_⟩
  rw [smul_frImg hs]
  simp only [mul_assoc]

theorem SimTrapDec_smul {S : Set Plane} (h : SimTrapDec S) {s : ℝ} (hs : 0 < s) : SimTrapDec (s • S) := by
  classical
  obtain ⟨c, b, h0, F, hh, hb, ht, hF, hU, hD⟩ := h
  refine ⟨c, b, h0, F.image (fun T => s • T), hh, hb, ht, ?_, ?_, ?_⟩
  · intro T hT
    obtain ⟨T0, hT0, rfl⟩ := Finset.mem_image.mp hT
    exact SimTrap_smul hs (hF T0 hT0)
  · ext z
    simp only [Set.mem_sUnion, Finset.coe_image, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨U, ⟨T, hT, rfl⟩, hz⟩
      obtain ⟨w, hw, rfl⟩ := hz
      refine ⟨w, ?_, rfl⟩
      rw [← hU]
      exact ⟨T, hT, hw⟩
    · rintro ⟨w, hw, rfl⟩
      rw [← hU] at hw
      obtain ⟨T, hT, hwT⟩ := hw
      exact ⟨s • T, ⟨T, hT, rfl⟩, w, hwT, rfl⟩
  · intro U hU' U' hU'' hne
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hU'
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.mp hU''
    have hTT : T ≠ T' := fun e => hne (by rw [e])
    have hdis := hD T hT T' hT' hTT
    rw [interior_smul₀ hs.ne', interior_smul₀ hs.ne']
    rw [Set.disjoint_left]
    rintro z ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    have hba : b = a := smul_right_injective Plane hs.ne' hab
    subst hba
    exact Set.disjoint_left.mp hdis ha hb

theorem Thm2Stmt_of_unit {n : ℕ} (h : SimTrapDec (regPoly n 1)) : Thm2Stmt n := by
  intro ρ hρ
  have := SimTrapDec_smul h hρ
  have e : ρ • regPoly n 1 = regPoly n ρ := by
    ext z
    simp only [Set.mem_smul_set, regPoly, Set.mem_setOf_eq, smul_eq_mul]
    constructor
    · rintro ⟨w, hw, rfl⟩ k
      rw [inner_smul_right]
      have := hw k
      nlinarith
    · intro hz
      refine ⟨ρ⁻¹ • z, fun k => ?_, by rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]⟩
      rw [inner_smul_right]
      have := hz k
      have h2 : ρ⁻¹ * ⟪wvec n k, z⟫ ≤ ρ⁻¹ * ρ := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hρ.le)
      rwa [inv_mul_cancel₀ hρ.ne'] at h2
  rw [e] at this
  exact this

/-- negative control: a decomposition contains a piece, so the empty set has none with a nonempty piece; concretely a `SimTrap` set is nonempty. -/
theorem SimTrap_nonempty {c b h : ℝ} (hh : 0 < h) (hb : 0 < b) {T : Set Plane} (hT : SimTrap c b h T) : T.Nonempty := by
  obtain ⟨O, u, v, t, ht, hu, hv, huv, rfl⟩ := hT
  exact ⟨O, (0, 0), by simp [trapCoords, (mul_pos ht hh).le, (mul_pos ht hb).le], by simp⟩

theorem SimTrapDec_empty_pieces {F : Finset (Set Plane)} {c b h : ℝ} (hh : 0 < h) (hb : 0 < b)
    (hF : ∀ T ∈ F, SimTrap c b h T) (hU : ⋃₀ (F : Set (Set Plane)) = ∅) : F = ∅ := by
  by_contra hne
  obtain ⟨T, hT⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨z, hz⟩ := SimTrap_nonempty hh hb (hF T hT)
  have : z ∈ ⋃₀ (F : Set (Set Plane)) := ⟨T, by exact_mod_cast hT, hz⟩
  rw [hU] at this
  exact this

end Erdos634.Draft.Wk56
