import Erdos634.Draft.Wk56F
import Erdos634.CongruentArea
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Wk56G: area of a framed symmetric trapezoid, and the cover lemma for convex pieces (containment + disjoint interiors + area equality => union)

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) 411-425 (the trapezoids of Thm 2).  The cover lemma is the convex-piece version of
`Erdos634.ConvexCover.covers_of_volume` (which is for triangles).
* `volume_trapCoords`: `vol {0 ≤ y ≤ H, y c ≤ x ≤ B - y c} = H (B - H c)` for `c ≥ 0`, `H ≥ 0`, `B ≥ 2 H c`.
* `volume_frImg`: a framed set has the volume of the frame-coordinate set; `volume_frImg_trap`.
* `aedisjoint_convex`, `volume_iUnion_sum`, `cover_of_volume`.
-/

namespace Erdos634.Draft.Wk56

open Erdos634.Geometry Erdos634.Draft.Wk38 MeasureTheory
open scoped RealInnerProductSpace Pointwise ENNReal

theorem volume_trapCoords {c B H : ℝ} (hc : 0 ≤ c) (hH : 0 ≤ H) (hB : 0 ≤ B - 2 * H * c) :
    volume (trapCoords c B H) = ENNReal.ofReal (H * (B - H * c)) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm (trapCoords_closed c B H).measurableSet]
  have hslice : ∀ y : ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹' trapCoords c B H) =
      Set.indicator (Set.Icc 0 H) (fun y => ENNReal.ofReal (B - 2 * y * c)) y := by
    intro y
    by_cases h : y ∈ Set.Icc 0 H
    · have e : (fun x : ℝ => (x, y)) ⁻¹' trapCoords c B H = Set.Icc (y * c) (B - y * c) := by
        ext x
        simp only [trapCoords, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_Icc]
        exact ⟨fun hh => ⟨hh.2.2.1, hh.2.2.2⟩, fun hh => ⟨h.1, h.2, hh.1, hh.2⟩⟩
      rw [e, Real.volume_Icc, Set.indicator_of_mem h]
      congr 1; ring
    · have e : (fun x : ℝ => (x, y)) ⁻¹' trapCoords c B H = ∅ := by
        ext x
        simp only [trapCoords, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, _, _⟩
        exact h ⟨h1, h2⟩
      rw [e, Set.indicator_of_notMem h]
      simp
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Icc]
  have hcont : Continuous (fun y : ℝ => B - 2 * y * c) := by fun_prop
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc 0 H)] fun y : ℝ => B - 2 * y * c := by
    refine ae_restrict_of_forall_mem measurableSet_Icc ?_
    intro y hy
    simp only [Pi.zero_apply]
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hy.2)]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc) hnn]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hH]
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) H, HasDerivAt (fun y : ℝ => B * y - c * y ^ 2) (B - 2 * y * c) y := by
    intro y _
    have h1 := ((hasDerivAt_id y).const_mul B).sub (((hasDerivAt_pow 2 y).const_mul c))
    convert h1 using 1
    simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  ring

/-- the plane as `ℝ × ℝ`, measure-preservingly (as in `KMomentStd`) -/
noncomputable def E2' : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

theorem E2'_mp : MeasurePreserving E2' volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

theorem E2'_apply (x : Plane) : E2' x = (x 0, x 1) := rfl

theorem volume_frImg {O u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) {R : Set (ℝ × ℝ)}
    (hR : MeasurableSet R) : volume (frImg O u v R) = volume R := by
  have hon : Orthonormal ℝ ![u, v] := by
    rw [orthonormal_iff_ite]
    have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    have hvv : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact huv
    intro i j
    fin_cases i <;> fin_cases j
    · show ⟪u, u⟫ = if (0 : Fin 2) = 0 then 1 else 0
      rw [if_pos rfl]; exact huu
    · show ⟪u, v⟫ = if (0 : Fin 2) = 1 then 1 else 0
      rw [if_neg (by decide)]; exact huv
    · show ⟪v, u⟫ = if (1 : Fin 2) = 0 then 1 else 0
      rw [if_neg (by decide)]; exact hvu
    · show ⟪v, v⟫ = if (1 : Fin 2) = 1 then 1 else 0
      rw [if_pos rfl]; exact hvv
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range ![u, v]) := by
    intro w _
    rw [frame_complete hu hv huv w]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  let b : OrthonormalBasis (Fin 2) ℝ Plane := OrthonormalBasis.mk hon hsp
  have hb : ∀ x : Plane, b.repr.symm x = x 0 • u + x 1 • v := by
    intro x
    rw [← OrthonormalBasis.sum_repr_symm, Fin.sum_univ_two]
    simp [b]
  let f : Plane ≃ᵢ Plane := b.repr.symm.toIsometryEquiv.trans (IsometryEquiv.addLeft O)
  have hf : ∀ x : Plane, f x = O + x 0 • u + x 1 • v := by
    intro x
    show O + b.repr.symm x = _
    rw [hb, add_assoc]
  have himg : frImg O u v R = f '' (E2' ⁻¹' R) := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨E2'.symm q, ?_, ?_⟩
      · simpa using hq
      · rw [hf]; rfl
    · rintro ⟨x, hx, rfl⟩
      exact ⟨E2' x, hx, by rw [hf]; rfl⟩
  rw [himg, Erdos634.CongruentArea.volume_image_isometryEquiv f _ (E2'.measurable hR).nullMeasurableSet]
  exact E2'_mp.measure_preimage_equiv R

theorem volume_frImg_trap {O u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) {c B H : ℝ}
    (hc : 0 ≤ c) (hH : 0 ≤ H) (hB : 0 ≤ B - 2 * H * c) :
    volume (frImg O u v (trapCoords c B H)) = ENNReal.ofReal (H * (B - H * c)) := by
  rw [volume_frImg hu hv huv (trapCoords_closed c B H).measurableSet, volume_trapCoords hc hH hB]

theorem aedisjoint_convex {S T : Set Plane} (hS : Convex ℝ S) (hT : Convex ℝ T)
    (h : Disjoint (interior S) (interior T)) : AEDisjoint volume S T := by
  have hsub : S ∩ T ⊆ frontier S ∪ frontier T := by
    rintro x ⟨hx₁, hx₂⟩
    by_cases h1 : x ∈ interior S
    · by_cases h2 : x ∈ interior T
      · exact absurd h2 (Set.disjoint_left.mp h h1)
      · exact Or.inr ⟨subset_closure hx₂, h2⟩
    · exact Or.inl ⟨subset_closure hx₁, h1⟩
  exact measure_mono_null hsub (measure_union_null (Convex.addHaar_frontier volume hS) (Convex.addHaar_frontier volume hT))

theorem volume_iUnion_sum {ι : Type*} [Fintype ι] {P : ι → Set Plane} (hPc : ∀ i, Convex ℝ (P i))
    (hPcl : ∀ i, IsClosed (P i)) (hdisj : ∀ i j, i ≠ j → Disjoint (interior (P i)) (interior (P j))) :
    volume (⋃ i, P i) = ∑ i, volume (P i) := by
  rw [measure_iUnion₀ (fun i j hij => aedisjoint_convex (hPc i) (hPc j) (hdisj i j hij))
    (fun i => (hPcl i).measurableSet.nullMeasurableSet), tsum_fintype]

theorem cover_of_volume {ι : Type*} [Fintype ι] {R : Set Plane} (hRc : Convex ℝ R) (hRcl : IsClosed R)
    (hRi : (interior R).Nonempty) (hRfin : volume R ≠ ⊤) {P : ι → Set Plane} (hPc : ∀ i, Convex ℝ (P i))
    (hPcl : ∀ i, IsClosed (P i)) (hsub : ∀ i, P i ⊆ R)
    (hdisj : ∀ i j, i ≠ j → Disjoint (interior (P i)) (interior (P j)))
    (hvol : ∑ i, volume (P i) = volume R) : ⋃ i, P i = R := by
  set U : Set Plane := ⋃ i, P i with hUdef
  have hUsub : U ⊆ R := Set.iUnion_subset hsub
  have hUvol : volume U = volume R := by rw [hUdef, volume_iUnion_sum hPc hPcl hdisj, hvol]
  have hUclosed : IsClosed U := isClosed_iUnion_of_finite hPcl
  refine Set.Subset.antisymm hUsub ?_
  by_contra hcon
  obtain ⟨x, hxT, hxU⟩ : ∃ x, x ∈ R ∧ x ∉ U := by
    by_contra hall
    push_neg at hall
    exact hcon fun x hx => hall x hx
  have hVopen : IsOpen (Uᶜ) := hUclosed.isOpen_compl
  have hxcl : x ∈ closure (interior R) := by
    have := hRc.closure_interior_eq_closure_of_nonempty_interior hRi
    rw [this, hRcl.closure_eq]
    exact hxT
  obtain ⟨y, hyV, hyI⟩ : ∃ y, y ∈ Uᶜ ∧ y ∈ interior R := mem_closure_iff.mp hxcl (Uᶜ) hVopen hxU
  set W : Set Plane := Uᶜ ∩ interior R with hWdef
  have hWopen : IsOpen W := hVopen.inter isOpen_interior
  have hWne : W.Nonempty := ⟨y, hyV, hyI⟩
  have hWpos : 0 < volume W := hWopen.measure_pos volume hWne
  have hWsub : W ⊆ R := fun z hz => interior_subset hz.2
  have hWdisj : Disjoint U W := Set.disjoint_right.mpr fun z hz => hz.1
  have hsum : volume U + volume W ≤ volume R := by
    have hunion : volume (U ∪ W) = volume U + volume W :=
      measure_union₀ hWopen.measurableSet.nullMeasurableSet hWdisj.aedisjoint
    rw [← hunion]
    exact measure_mono (Set.union_subset hUsub hWsub)
  rw [hUvol] at hsum
  have : volume R + 0 < volume R + volume W := ENNReal.add_lt_add_left hRfin hWpos
  simp only [add_zero] at this
  exact absurd hsum (not_le.mpr this)

end Erdos634.Draft.Wk56
