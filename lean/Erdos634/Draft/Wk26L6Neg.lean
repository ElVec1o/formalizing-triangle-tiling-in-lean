import Mathlib
import Erdos634.Draft.Wk24L6Print

/-!
# Wk26L6Neg: the eps = -1 witness for the printed Laczkovich 1990 Lemma 6 (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 6, p. 287).

`Wk24L6Print.lemma6_witness` had `eps = 1` only.  Here: `K = Q(sqrt 2)` as `QuadraticAlgebra Q 2 0`, the two real embeddings `i1 (w) = sqrt 2`, `i2 (w) = -sqrt 2`,
`F = fieldRange i1 : Subfield R`, `phi : F ->+* R` the conjugation `i2 o i1^{-1}`.  The triangle `(0,0),(1,0),(0,sqrt 2)` has `T' = (0,0),(1,0),(0,-sqrt 2)`:
`det T = sqrt 2`, `det T' = -sqrt 2`, so `eps = -1`, and the printed Lemma 6 (`Wk24L6Print.lemma6`, unchanged) gives `cot alpha'_k = - phi (cot alpha_k)`.
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.KMoment
open Erdos634.Laczkovich.L1990A (lcot)
open Erdos634.Draft.Wk24L6Print

namespace Erdos634.Draft.Wk26L6Neg

abbrev K : Type := QuadraticAlgebra ℚ 2 0

theorem no_sq_two : ∀ r : ℚ, r ^ 2 ≠ (2 : ℚ) + 0 * r := by
  intro r hr
  have h2 : (r : ℝ) ^ 2 = 2 := by
    have : r ^ 2 = 2 := by simpa using hr
    exact_mod_cast this
  have h3 : Real.sqrt 2 = |(r : ℝ)| := by
    rw [← h2, Real.sqrt_sq_eq_abs]
  exact irrational_sqrt_two ⟨|r|, by rw [h3]; push_cast; rfl⟩

instance : Fact (∀ r : ℚ, r ^ 2 ≠ (2 : ℚ) + 0 * r) := ⟨no_sq_two⟩

theorem root_pos : Real.sqrt 2 * Real.sqrt 2 = (2 : ℚ) • (1 : ℝ) + (0 : ℚ) • Real.sqrt 2 := by
  rw [Real.mul_self_sqrt (by norm_num)]; simp [Rat.smul_def]

theorem root_neg : (-Real.sqrt 2) * (-Real.sqrt 2) = (2 : ℚ) • (1 : ℝ) + (0 : ℚ) • (-Real.sqrt 2) := by
  rw [neg_mul_neg, Real.mul_self_sqrt (by norm_num)]; simp [Rat.smul_def]

noncomputable def i1 : K →+* ℝ := (QuadraticAlgebra.lift ⟨Real.sqrt 2, root_pos⟩ : K →ₐ[ℚ] ℝ).toRingHom
noncomputable def i2 : K →+* ℝ := (QuadraticAlgebra.lift ⟨-Real.sqrt 2, root_neg⟩ : K →ₐ[ℚ] ℝ).toRingHom

theorem i1_w : i1 (QuadraticAlgebra.omega) = Real.sqrt 2 := by
  simp [i1, QuadraticAlgebra.omega]

theorem i2_w : i2 (QuadraticAlgebra.omega) = -Real.sqrt 2 := by
  simp [i2, QuadraticAlgebra.omega]

theorem i1_C (q : ℚ) : i1 (QuadraticAlgebra.C q) = (q : ℝ) := by
  simp [i1, Rat.smul_def]

theorem i2_C (q : ℚ) : i2 (QuadraticAlgebra.C q) = (q : ℝ) := by
  simp [i2, Rat.smul_def]

/-- the field `Q(sqrt 2)` inside `R`. -/
noncomputable def F : Subfield ℝ := i1.fieldRange

theorem choose_spec' (x : F) : i1 (Classical.choose x.2) = x := Classical.choose_spec x.2

/-- the conjugation `Q(sqrt 2) -> R`, `a + b sqrt 2 |-> a - b sqrt 2`, as a ring hom on `F`. -/
noncomputable def phi : F →+* ℝ where
  toFun x := i2 (Classical.choose x.2)
  map_one' := by
    have : Classical.choose (1 : F).2 = 1 := i1.injective (by rw [choose_spec']; simp)
    rw [this, map_one]
  map_zero' := by
    have : Classical.choose (0 : F).2 = 0 := i1.injective (by rw [choose_spec']; simp)
    rw [this, map_zero]
  map_add' x y := by
    have : Classical.choose (x + y).2 = Classical.choose x.2 + Classical.choose y.2 :=
      i1.injective (by rw [choose_spec', map_add, choose_spec', choose_spec']; rfl)
    rw [this, map_add]
  map_mul' x y := by
    have : Classical.choose (x * y).2 = Classical.choose x.2 * Classical.choose y.2 :=
      i1.injective (by rw [choose_spec', map_mul, choose_spec', choose_spec']; rfl)
    rw [this, map_mul]

theorem phi_apply (k : K) (h : i1 k ∈ F) : phi ⟨i1 k, h⟩ = i2 k := by
  show i2 (Classical.choose (⟨i1 k, h⟩ : F).2) = i2 k
  have : Classical.choose (⟨i1 k, h⟩ : F).2 = k := i1.injective (choose_spec' ⟨i1 k, h⟩)
  rw [this]

theorem mem_F (k : K) : i1 k ∈ F := ⟨k, rfl⟩

theorem sqrt2_mem : Real.sqrt 2 ∈ F := by
  have := mem_F QuadraticAlgebra.omega; rwa [i1_w] at this

theorem phi_sqrt2 : phi ⟨Real.sqrt 2, sqrt2_mem⟩ = -Real.sqrt 2 := by
  have h := phi_apply QuadraticAlgebra.omega (mem_F _)
  have e : (⟨i1 QuadraticAlgebra.omega, mem_F _⟩ : F) = ⟨Real.sqrt 2, sqrt2_mem⟩ := by
    apply Subtype.ext; exact i1_w
  rw [e] at h; rw [h, i2_w]

theorem det_pos : Erdos634.CertCoord.det3 0 0 1 0 0 (Real.sqrt 2) ≠ 0 := by
  unfold Erdos634.CertCoord.det3
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  intro h; nlinarith

theorem det_neg : Erdos634.CertCoord.det3 0 0 1 0 0 (-Real.sqrt 2) ≠ 0 := by
  unfold Erdos634.CertCoord.det3
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  intro h; nlinarith

noncomputable def T : Tri := Erdos634.CertCoord.mkTri 0 0 1 0 0 (Real.sqrt 2) det_pos
noncomputable def T' : Tri := Erdos634.CertCoord.mkTri 0 0 1 0 0 (-Real.sqrt 2) det_neg

/-- the coordinates of `T` as elements of `F`. -/
noncomputable def cc : Fin 3 → Fin 2 → F := fun k v =>
  ⟨T.pts k v, by
    fin_cases k <;> fin_cases v <;>
      simp [T, Erdos634.CertCoord.mkTri_pts, Erdos634.CertCoord.mkPt_zero, Erdos634.CertCoord.mkPt_one] <;>
      first | exact F.zero_mem | exact F.one_mem | exact sqrt2_mem⟩

theorem hT : ∀ k v, T.pts k v = (cc k v : ℝ) := fun k v => rfl

theorem phi_zero_val (x : F) (h : (x : ℝ) = 0) : phi x = 0 := by
  have : x = 0 := Subtype.ext h
  rw [this, map_zero]

theorem phi_one_val (x : F) (h : (x : ℝ) = 1) : phi x = 1 := by
  have : x = 1 := Subtype.ext h
  rw [this, map_one]

theorem phi_sqrt_val (x : F) (h : (x : ℝ) = Real.sqrt 2) : phi x = -Real.sqrt 2 := by
  have : x = ⟨Real.sqrt 2, sqrt2_mem⟩ := Subtype.ext h
  rw [this, phi_sqrt2]

theorem hT' : ∀ k v, T'.pts k v = phi (cc k v) := by
  intro k v
  fin_cases k <;> fin_cases v <;>
  first
  | (refine (?_ : _ = (0 : ℝ)).trans (phi_zero_val _ ?_).symm
     · simp [T', Erdos634.CertCoord.mkTri_pts]
     · simp [cc, T, Erdos634.CertCoord.mkTri_pts])
  | (refine (?_ : _ = (1 : ℝ)).trans (phi_one_val _ ?_).symm
     · simp [T', Erdos634.CertCoord.mkTri_pts]
     · simp [cc, T, Erdos634.CertCoord.mkTri_pts])
  | (refine (?_ : _ = -Real.sqrt 2).trans (phi_sqrt_val _ ?_).symm
     · simp [T', Erdos634.CertCoord.mkTri_pts]
     · simp [cc, T, Erdos634.CertCoord.mkTri_pts])

theorem eps_neg : eps T T' = -1 := by
  unfold eps
  have h1 : T.det = Real.sqrt 2 := by
    show Erdos634.CertCoord.det3 0 0 1 0 0 (Real.sqrt 2) = _
    unfold Erdos634.CertCoord.det3; ring
  have h2 : T'.det = -Real.sqrt 2 := by
    show Erdos634.CertCoord.det3 0 0 1 0 0 (-Real.sqrt 2) = _
    unfold Erdos634.CertCoord.det3; ring
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [if_neg]
  rw [h1, h2]; nlinarith

/-- **eps = -1 witness of the printed Laczkovich Lemma 6.** -/
theorem lemma6_witness_neg : ∃ (F : Subfield ℝ) (φ : F →+* ℝ) (T T' : Tri) (c : Fin 3 → Fin 2 → F),
    (∀ k v, T.pts k v = (c k v : ℝ)) ∧ (∀ k v, T'.pts k v = φ (c k v)) ∧ eps T T' = -1 ∧
    ∀ k : Fin 3, ∃ e : F, (e : ℝ) = lcot (angleAt T k) ∧ lcot (angleAt T' k) = eps T T' * φ e :=
  ⟨F, phi, T, T', cc, hT, hT', eps_neg, fun k => lemma6 F phi T T' cc hT hT' k⟩

end Erdos634.Draft.Wk26L6Neg

#print axioms Erdos634.Draft.Wk26L6Neg.lemma6_witness_neg
