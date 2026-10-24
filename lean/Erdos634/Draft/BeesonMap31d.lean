import Mathlib
import Erdos634.Draft.BeesonMap30b
import Erdos634.Draft.BeesonMap31c

/-!
# Beeson map, batch 31d: Lemma 40 (trisector decomposition), the GLUING in general position

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (arXiv 2607.23453 v2, Lemma 40, Theorem 41), Beeson (1206.2229v4, Lemma 55), Zhang (gluing along a line), Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Helpers (this part): `hasSides_rot`, `hasSides_of_threeAlpha`, `exists_cut`, `indep_aux`, `trisector_dists` (the two distances `|AE| = M c`, `|AB| = K c` of the point `A = E + (c/(b+c)) (E - C)`).
-/

open scoped Classical
set_option linter.unusedVariables false

namespace Erdos634.BeesonMap31d

open Erdos634.Geometry Erdos634.Draft.FDBBaseBetaE1

theorem hasSides_rot {T : Erdos634.Geometry.Tri} {a b c : ℝ} (h : HasSides T a b c) : HasSides T b c a := by
  obtain ⟨τ, h1, h2, h3⟩ := h
  exact ⟨(finRotate 3).trans τ, h2, h3, h1⟩

theorem hasSides_of_threeAlpha {T : Erdos634.Geometry.Tri} {α β a b c : ℝ} (h : T.ThreeAlphaData α β a b c) : HasSides T a b c := by
  obtain ⟨σ, -, h0, -, h1, -, h2⟩ := h
  have p0 : ∀ σ : Equiv.Perm (Fin 3), (σ 1 = σ 0 + 1 ∧ σ 2 = σ 0 + 2) ∨ (σ 1 = σ 0 + 2 ∧ σ 2 = σ 0 + 1) := by decide
  have p1 : ∀ σ : Equiv.Perm (Fin 3), (σ 2 = σ 1 + 1 ∧ σ 0 = σ 1 + 2) ∨ (σ 2 = σ 1 + 2 ∧ σ 0 = σ 1 + 1) := by decide
  have p2 : ∀ σ : Equiv.Perm (Fin 3), (σ 0 = σ 2 + 1 ∧ σ 1 = σ 2 + 2) ∨ (σ 0 = σ 2 + 2 ∧ σ 1 = σ 2 + 1) := by decide
  refine ⟨σ, ?_, ?_, ?_⟩
  · rw [← h0]; unfold Tri.oppLen
    rcases p0 σ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    exact dist_comm _ _
  · rw [← h1]; unfold Tri.oppLen
    rcases p1 σ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    exact dist_comm _ _
  · rw [← h2]; unfold Tri.oppLen
    rcases p2 σ with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    exact dist_comm _ _

theorem exists_cut {A B E : Plane} (f₀ : Plane →ᵃ[ℝ] ℝ) (hf₀ : f₀.linear ≠ 0) (hB : f₀ B = 0) (hE : f₀ E = 0) :
    ∃ f : Plane →ᵃ[ℝ] ℝ, f.linear ≠ 0 ∧ f B = 0 ∧ f E = 0 ∧ 0 ≤ f A := by
  rcases le_total 0 (f₀ A) with h | h
  · exact ⟨f₀, hf₀, hB, hE, h⟩
  · refine ⟨-f₀, ?_, by simp [hB], by simp [hE], by simp; linarith⟩
    intro hcon
    apply hf₀
    have : -(-f₀.linear) = -(0 : Plane →ₗ[ℝ] ℝ) := by
      rw [← AffineMap.neg_linear]; rw [hcon]
    simpa using this

theorem indep_aux {E B C A : Plane} {u : ℝ} (hu : 0 < u) (hA : A = E + u • (E - C))
    (hEBC : AffineIndependent ℝ ![E, B, C]) :
    AffineIndependent ℝ ![A, B, C] ∧ AffineIndependent ℝ ![A, B, E] := by
  rw [affineIndependent_iff_not_collinear_set] at hEBC ⊢
  rw [affineIndependent_iff_not_collinear_set]
  have hEl : E = AffineMap.lineMap A C (u / (1 + u)) := by
    rw [hA]; ext i
    simp [AffineMap.lineMap_apply]
    field_simp
    ring
  have hCl : C = AffineMap.lineMap E A (-1 / u) := by
    rw [hA]; ext i
    simp [AffineMap.lineMap_apply]
    field_simp
    ring
  constructor
  · intro hcol
    apply hEBC
    have hmem : E ∈ affineSpan ℝ ({A, B, C} : Set Plane) := by
      rw [hEl]
      exact affineSpan_mono ℝ (by intro x hx; simp at hx ⊢; tauto) (AffineMap.lineMap_mem_affineSpan_pair _ _ _)
    have := (collinear_insert_iff_of_mem_affineSpan hmem).mpr hcol
    exact this.subset (by intro x hx; simp at hx ⊢; tauto)
  · intro hcol
    apply hEBC
    have hmem : C ∈ affineSpan ℝ ({A, B, E} : Set Plane) := by
      rw [hCl]
      exact affineSpan_mono ℝ (by intro x hx; simp at hx ⊢; tauto) (AffineMap.lineMap_mem_affineSpan_pair _ _ _)
    have := (collinear_insert_iff_of_mem_affineSpan hmem).mpr hcol
    exact this.subset (by intro x hx; simp at hx ⊢; tauto)


theorem trisector_dists {E B C : Plane} {b c K M : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hKb : K ^ 2 * b = c * (K ^ 2 - M ^ 2))
    (hBE : dist E B = K * b) (hCE : dist E C = M * (b + c)) (hBC : dist C B = K * c) (hK : 0 ≤ K) (hM : 0 ≤ M) :
    dist (E + (c / (b + c)) • (E - C)) B = K * c ∧ dist (E + (c / (b + c)) • (E - C)) E = M * c ∧
      dist (E + (c / (b + c)) • (E - C)) C = M * (b + 2 * c) := by
  have hbc : 0 < b + c := by linarith
  have hu : 0 < c / (b + c) := by positivity
  have hy : ‖E - C‖ = M * (b + c) := by rw [← dist_eq_norm]; exact hCE
  have hx : ‖E - B‖ = K * b := by rw [← dist_eq_norm]; exact hBE
  have hxy : ‖(E - B) - (E - C)‖ = K * c := by
    rw [sub_sub_sub_cancel_left, ← dist_eq_norm]; exact hBC
  refine ⟨?_, ?_, ?_⟩
  · have hin : inner ℝ (E - B) (E - C) = ((K * b) ^ 2 + (M * (b + c)) ^ 2 - (K * c) ^ 2) / 2 := by
      have := norm_sub_sq_real (E - B) (E - C)
      rw [hxy, hx, hy] at this
      linarith
    have hAB : E + (c / (b + c)) • (E - C) - B = (E - B) + (c / (b + c)) • (E - C) := by abel
    rw [dist_eq_norm, hAB]
    refine Erdos634.MarchKillsFan.dist_eq_of_sq_eq ?_ (norm_nonneg _) (by positivity)
    rw [norm_add_sq_real, inner_smul_right, norm_smul, hx, hy, Real.norm_eq_abs, abs_of_pos hu, hin]
    field_simp
    first
    | linear_combination (b + 2 * c) * hKb
    | linear_combination (-(b + 2 * c)) * hKb
    | linear_combination (b + 2 * c) * (b + c) * hKb
    | linear_combination (-(b + 2 * c)) * (b + c) * hKb
    | linear_combination (b + 2 * c) * (b + c) ^ 2 * hKb
    | linear_combination (-(b + 2 * c)) * (b + c) ^ 2 * hKb
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hy, Real.norm_eq_abs, abs_of_pos hu]
    field_simp
  · have : E + (c / (b + c)) • (E - C) - C = (1 + c / (b + c)) • (E - C) := by
      rw [add_smul, one_smul]; abel
    rw [dist_eq_norm, this, norm_smul, hy, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
    ring


/-- **Lemma 40 (trisector decomposition), gluing in general position.**  A real `CongruentDissection` of the triquadratic triangle `E B C` (`B = target 0`, `C = target 1`,
`E = target 2`; sides `|BC| = K c`, `|BE| = K b`, `|CE| = M (b + c)`, tile `(a, b, c)`, `K a = M c`, `K^2 b = c (K^2 - M^2)`) and the quadratic (ladder) tiling of the
similar triangle `A B E` (ratio `K`, `K * K` cells), glued along `B E`, give a `CongruentDissection (N + K K)` of the isosceles triangle `A B C`, sides `(K c, K c, M (b + 2 c))`. -/
theorem glue_trisector {N : ℕ} (D : CongruentDissection N) {a b c : ℝ} {K M : ℕ} (hK : 0 < K)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hMod : HasSides D.model a b c)
    (hKa : (K : ℝ) * a = M * c) (hKb : (K : ℝ) ^ 2 * b = c * ((K : ℝ) ^ 2 - (M : ℝ) ^ 2))
    (hBC : dist (D.target.pts 0) (D.target.pts 1) = K * c)
    (hBE : dist (D.target.pts 2) (D.target.pts 0) = K * b)
    (hCE : dist (D.target.pts 1) (D.target.pts 2) = M * (b + c)) :
    ∃ D' : CongruentDissection (N + K * K), D'.model = D.model ∧
      ∃ τ : Equiv.Perm (Fin 3), dist (D'.target.pts (τ 1)) (D'.target.pts (τ 2)) = K * c ∧
        dist (D'.target.pts (τ 2)) (D'.target.pts (τ 0)) = K * c ∧
        dist (D'.target.pts (τ 0)) (D'.target.pts (τ 1)) = M * (b + 2 * c) := by
  obtain ⟨B, hBd⟩ : ∃ B, B = D.target.pts 0 := ⟨_, rfl⟩
  obtain ⟨C, hCd⟩ : ∃ C, C = D.target.pts 1 := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E, E = D.target.pts 2 := ⟨_, rfl⟩
  rw [← hBd, ← hCd] at hBC
  rw [← hEd, ← hBd] at hBE
  rw [← hCd, ← hEd] at hCE
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hMr : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hbc : 0 < b + c := by linarith
  obtain ⟨u, hudef⟩ : ∃ u : ℝ, u = c / (b + c) := ⟨_, rfl⟩
  have hu : 0 < u := by rw [hudef]; positivity
  obtain ⟨A, hAdef⟩ : ∃ A : Plane, A = E + u • (E - C) := ⟨_, rfl⟩
  obtain ⟨dAB, dAE, dAC⟩ := trisector_dists (E := E) (B := B) (C := C) (K := (K : ℝ)) (M := (M : ℝ)) hb hc hKb
    hBE (by rw [dist_comm]; exact hCE) (by rw [dist_comm]; exact hBC) hKr.le hMr
  rw [← hudef, ← hAdef] at dAB dAE dAC
  -- independence
  have hEBC : AffineIndependent ℝ ![E, B, C] := by
    have h := D.target.indep
    rw [show D.target.pts = ![B, C, E] from by funext i; fin_cases i <;> simp [hBd, hCd, hEd],
      affineIndependent_iff_not_collinear_set] at h
    rw [affineIndependent_iff_not_collinear_set]
    have : ({E, B, C} : Set Plane) = {B, C, E} := by ext x; simp; tauto
    rw [this]; exact h
  obtain ⟨hABC, hABE⟩ := indep_aux hu hAdef hEBC
  -- the tile triangle (A, Y, Z), Y on AE, Z on AB
  have hAEB : AffineIndependent ℝ ![A, E, B] := by
    rw [affineIndependent_iff_not_collinear_set] at hABE ⊢
    have : ({A, E, B} : Set Plane) = {A, B, E} := by ext x; simp; tauto
    rw [this]; exact hABE
  have hKne : (1 / (K : ℝ)) ≠ 0 := by positivity
  have hXYZ : AffineIndependent ℝ ![A, A + (1 / (K : ℝ)) • (E - A), A + (1 / (K : ℝ)) • (B - A)] := by
    have := hAEB.map' (AffineMap.homothety A (1 / (K : ℝ))) (Erdos634.Subdivision.bigMap_injective (A := A) hKne)
    convert this using 1
    funext i
    fin_cases i <;> simp [AffineMap.homothety_apply, add_comm]
  obtain ⟨Y, hYd⟩ : ∃ Y : Plane, Y = A + (1 / (K : ℝ)) • (E - A) := ⟨_, rfl⟩
  obtain ⟨Z, hZd⟩ : ∃ Z : Plane, Z = A + (1 / (K : ℝ)) • (B - A) := ⟨_, rfl⟩
  rw [← hYd, ← hZd] at hXYZ
  have hKinv : (0 : ℝ) < 1 / (K : ℝ) := by positivity
  have dAY : dist A Y = a := by
    rw [hYd, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hKinv,
      ← dist_eq_norm, dist_comm, dAE]
    field_simp
    linarith
  have dAZ : dist A Z = c := by
    rw [hZd, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hKinv,
      ← dist_eq_norm, dist_comm, dAB]
    field_simp
  have dYZ : dist Y Z = b := by
    have : Y - Z = (1 / (K : ℝ)) • (E - B) := by
      rw [hYd, hZd, ← sub_eq_zero]
      simp only [smul_sub]
      abel
    rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_of_pos hKinv, ← dist_eq_norm]
    rw [hBE]
    field_simp
  let T' : Erdos634.Geometry.Tri := ⟨![A, Y, Z], hXYZ⟩
  have hcong : D.model.Congruent T' :=
    congruent_of_hasSides (hasSides_rot hMod) (by show dist Y Z = b; exact dYZ)
      (by show dist Z A = c; rw [dist_comm]; exact dAZ) (by show dist A Y = a; exact dAY)
  let C2 : CongruentDissection (K * K) :=
    { toDissection := Erdos634.Subdivision.ladderDissection A Y Z hXYZ K hK
      model := D.model
      tiles_congruent := fun n =>
        (Erdos634.Subdivision.ladderDissection_congruent A Y Z hXYZ K hK n).symm.trans hcong.symm }
  have p1 : (Erdos634.Subdivision.bigTri A Y Z hXYZ K hK).pts 1 = E := by
    show A + ((K : ℕ) : ℝ) • (Y - A) + ((0 : ℕ) : ℝ) • (Z - A) = E
    rw [hYd]
    ext i
    simp
    field_simp
    ring
  have p2 : (Erdos634.Subdivision.bigTri A Y Z hXYZ K hK).pts 2 = B := by
    show A + ((0 : ℕ) : ℝ) • (Y - A) + ((K : ℕ) : ℝ) • (Z - A) = B
    rw [hZd]
    ext i
    simp
    field_simp
    ring
  have h2 : C2.target.carrier = convexHull ℝ ({A, B, E} : Set Plane) := by
    show (Erdos634.Subdivision.bigTri A Y Z hXYZ K hK).carrier = _
    have e0 : (Erdos634.Subdivision.bigTri A Y Z hXYZ K hK).pts 0 = A := rfl
    rw [Erdos634.Draft.BeesonMap30b.carrier_eq3, e0, p1, p2]
    congr 1
    ext x; simp; tauto
  have h1 : D.target.carrier = convexHull ℝ ({E, B, C} : Set Plane) := by
    rw [Erdos634.Draft.BeesonMap30b.carrier_eq3, ← hBd, ← hCd, ← hEd]
    congr 1
    ext x; simp; tauto
  let T : Erdos634.Geometry.Tri := ⟨![A, B, C], hABC⟩
  have hT : T.carrier = convexHull ℝ ({A, B, C} : Set Plane) := by
    rw [Erdos634.Draft.BeesonMap30b.carrier_eq3]
    rfl
  have hBE' : B ≠ E := by
    intro h
    rw [h, dist_self] at hBE
    have := mul_pos hKr hb
    linarith
  have hf0 : (Erdos634.CertGeom.lineFun (B 0) (B 1) (E 0) (E 1)).linear ≠ 0 := by
    apply Erdos634.CertGeom.lineFun_linear_ne_zero
    by_contra hcon
    push_neg at hcon
    apply hBE'
    ext i
    fin_cases i
    · exact hcon.1
    · exact hcon.2
  have hfB : Erdos634.CertGeom.lineFun (B 0) (B 1) (E 0) (E 1) B = 0 := by
    simp [Erdos634.CertGeom.lineFun_apply]
  have hfE : Erdos634.CertGeom.lineFun (B 0) (B 1) (E 0) (E 1) E = 0 := by
    simp only [Erdos634.CertGeom.lineFun_apply]; ring
  obtain ⟨f, hf, hfB', hfE', hfA⟩ := exists_cut (A := A) _ hf0 hfB hfE
  have ht0 : 0 < u / (1 + u) := by positivity
  have ht1 : u / (1 + u) < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hEt : E = (1 - u / (1 + u)) • A + (u / (1 + u)) • C := by
    rw [hAdef]
    ext i
    simp
    field_simp
    ring
  obtain ⟨D', hDT, hDM⟩ := Erdos634.Draft.BeesonMap30a.glue_cevian D C2 rfl (A := A) (B := B) (C := C) (E := E)
    (t := u / (1 + u)) ht0 ht1 hEt T hT h1 h2 f hf hfB' hfE' hfA
  refine ⟨D', hDM, Equiv.swap 1 2, ?_, ?_, ?_⟩
  · rw [hDT]
    show dist C B = K * c
    rw [dist_comm]; exact hBC
  · rw [hDT]
    show dist B A = K * c
    rw [dist_comm]; exact dAB
  · rw [hDT]
    show dist A C = M * (b + 2 * c)
    exact dAC

end Erdos634.BeesonMap31d

#print axioms Erdos634.BeesonMap31d.glue_trisector
