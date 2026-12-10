import Mathlib
import Erdos634.Draft.Wk69A
import Erdos634.Draft.Wk69C
import Erdos634.Draft.Wk68K3
import Erdos634.Draft.LaczFormal9z6
import Erdos634.Draft.LaczFormalL26Util

/-!
# Wk69D: from a rational trapezoid decomposition to a tiling with a given shape (item 15c, atom R10.3)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 335-337: "each trapezoid ... is dissected into congruent triangles similar to the triangle (Lemma 2.2 (iii)), and the
tilings are glued by Lemma 2.1"; Discrete Math. 140 (1995) Lemmas 2.1, 2.2), Beeson, Beeson-Zhang.

`trapDecR_spec_mem`: let `P : ConvPoly M`, `delta` with `0 < delta < pi`, `u0 > 0` and `TrapDecR u0 (pi - delta) delta P.carrier k` (the output of `Wk68.cond3_trapDecR`).  Let `R` be a rational triangle with
`vang R.Delta 1 = delta`.  Then the shape of `R.Delta` (its three angles) lies in `Spec P`: `P` is tiled by congruent copies of a triangle similar to `R.Delta`.
Chain: scale each piece to absolute rational units (`isRatTrap_scale_down`, Wk69A); Lemma 2.2 (iii) on each (`ratTrap_ratSimDiss`, Wk69C); union (`ratSimDiss_iUnion`, closed pieces with interior-disjoint images);
Lemma 2.1 (`RatSimDiss.toCongruent`); scale back by the homothety `u0` (`scaleCongruentRegionDissection`), the angles of the model are unchanged (`angleAt_model_scaled`).
-/

namespace Erdos634.Draft.Wk69

open scoped Classical
open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk68 Erdos634.LaczL22 Erdos634.LaczL35 Erdos634.LaczL26 Erdos634.RegionDissection
  Erdos634.Draft.LaczFormal.Thm21 Erdos634.Laczkovich9z6 Erdos634.TilePlacement
open scoped RealInnerProductSpace

theorem cornerAngle_scale_map (f : Plane → Plane) (s : ℝ) (hs : 0 < s) (hf : ∀ x y, dist (f x) (f y) = s * dist x y)
    (a b c : Plane) (hab : a ≠ b) (hcb : c ≠ b) : cornerAngle (f a) (f b) (f c) = cornerAngle a b c := by
  have h1 : dist a b ≠ 0 := dist_ne_zero.mpr hab
  have h2 : dist c b ≠ 0 := dist_ne_zero.mpr hcb
  have c1 := Erdos634.AngleThreshold.cos_of_sides (f a) (f b) (f c) (by rw [hf]; exact mul_ne_zero hs.ne' h1)
    (by rw [hf]; exact mul_ne_zero hs.ne' h2)
  have c2 := Erdos634.AngleThreshold.cos_of_sides a b c h1 h2
  have hcos : Real.cos (cornerAngle (f a) (f b) (f c)) = Real.cos (cornerAngle a b c) := by
    rw [c1, c2, hf, hf, hf]
    field_simp
  exact Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩ hcos

/-- scaling a model by `s` and then by the homothety of ratio `u0` does not change its angles -/
theorem angleAt_model_scaled (Δ : Tri) (s u0 : ℝ) (hs : 0 < s) (hu0 : 0 < u0) (j : Fin 3) :
    angleAt (Erdos634.DissectionMap.mapTri (Erdos634.Realizable.homothetyEquiv 0 u0 hu0.ne') (Erdos634.Realizable.scaleTri s hs.ne' Δ)) j = angleAt Δ j := by
  have hne : ∀ x y : Fin 3, x ≠ y → Δ.pts x ≠ Δ.pts y := fun x y hxy he => hxy (Δ.indep.injective he)
  have h1 : ∀ j : Fin 3, j + 1 ≠ j := by decide
  have h2 : ∀ j : Fin 3, j + 2 ≠ j := by decide
  unfold angleAt
  exact cornerAngle_scale_map (fun p => Erdos634.Realizable.homothetyEquiv 0 u0 hu0.ne' (AffineMap.homothety (Δ.pts 0) s p)) (u0 * s)
    (mul_pos hu0 hs) (by
      intro x y
      rw [Erdos634.Realizable.homothetyEquiv_dist, Erdos634.Realizable.dist_homothety, abs_of_pos hu0, abs_of_pos hs]; ring)
    (Δ.pts (j + 1)) (Δ.pts j) (Δ.pts (j + 2)) (hne _ _ (h1 j)) (hne _ _ (h2 j).symm.symm)

theorem ratSimDiss_isClosed {Δ : Tri} {S : Set Plane} (h : RatSimDiss Δ S) : IsClosed S := by
  obtain ⟨ι, fι, t, hc, -, -⟩ := h
  rw [← hc]
  exact isClosed_iUnion_of_finite fun i => (Erdos634.Geometry.Tri.isCompact (t i)).isClosed

theorem disjoint_interior_of_image (e : Plane ≃ᵃ[ℝ] Plane) {A B : Set Plane}
    (h : Disjoint (interior (e '' A)) (interior (e '' B))) : Disjoint (interior A) (interior B) := by
  have hcont : Continuous e := AffineEquiv.continuous_of_finiteDimensional e
  have hcont' : Continuous e.symm := AffineEquiv.continuous_of_finiteDimensional e.symm
  let eh : Plane ≃ₜ Plane := ⟨e.toEquiv, hcont, hcont'⟩
  have himg : ∀ S : Set Plane, interior (e '' S) = e '' interior S := fun S => (eh.image_interior S).symm
  rw [himg, himg] at h
  exact (Set.disjoint_image_iff e.injective).mp h

theorem smul_image_eq (u0 : ℝ) (hu0 : 0 < u0) (S : Set Plane) :
    (fun z : Plane => u0 • z) '' S = Erdos634.Realizable.homothetyEquiv 0 u0 hu0.ne' '' S := by
  ext z
  simp only [Set.mem_image, Erdos634.Realizable.homothetyEquiv_apply, AffineMap.homothety_apply]
  simp

/-- the three angles of a triangle, in the order used by `Laczkovich9z6.shape` -/
noncomputable def shapeOf (T : Tri) : Multiset ℝ := angleAt T 2 ::ₘ angleAt T 0 ::ₘ {angleAt T 1}

/-- **R10.3.**  A rational trapezoid decomposition of `P` and a rational triangle `R` with the angle `delta` at vertex 1 give the shape of `R` in `Spec P`. -/
theorem trapDecR_spec_mem {M : ℕ} [NeZero M] (P : ConvPoly M) (R : RTri) {δ : ℝ} (hδ : vang R.Δ 1 = δ) (h0 : 0 < δ) (h1 : δ < Real.pi)
    {u0 : ℝ} (hu0 : 0 < u0) {k : ℕ} (hdec : TrapDecR u0 (Real.pi - δ) δ P.carrier k) : shapeOf R.Δ ∈ Spec P := by
  obtain ⟨F, -, hrat, hU, hdisj⟩ := hdec
  have hsc : ∀ T : F, ∃ T1, IsRatTrap 1 (Real.pi - δ) δ T1 ∧ (T : Set Plane) = (fun z : Plane => u0 • z) '' T1 :=
    fun T => isRatTrap_scale_down hu0 (hrat T T.2)
  choose S1 hS1rat hS1eq using hsc
  have hdiss : ∀ i : F, RatSimDiss R.Δ (S1 i) := fun i => ratTrap_ratSimDiss R hδ h0 h1 (hS1rat i)
  set e : Plane ≃ᵃ[ℝ] Plane := Erdos634.Realizable.homothetyEquiv 0 u0 hu0.ne' with he
  have hT : ∀ i : F, (i : Set Plane) = e '' S1 i := fun i => by rw [hS1eq i, he, smul_image_eq u0 hu0]
  have hdj : Pairwise fun i j : F => Disjoint (interior (S1 i)) (interior (S1 j)) := by
    intro i j hij
    apply disjoint_interior_of_image e
    rw [← hT i, ← hT j]
    exact hdisj i i.2 j j.2 (fun h => hij (Subtype.ext h))
  have hunion : RatSimDiss R.Δ (⋃ i : F, S1 i) :=
    ratSimDiss_iUnion S1 hdiss (fun i => ratSimDiss_isClosed (hdiss i)) hdj
  obtain ⟨q, hq, N, C, hreg, hmod⟩ := RatSimDiss.toCongruent R.rational hunion
  have hqpos : (0 : ℝ) < 1 / (q : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hq)
  let C' := scaleCongruentRegionDissection 0 u0 hu0.ne' C
  have hreg' : C'.region = P.carrier := by
    show e '' C.region = P.carrier
    have hUF : (⋃ i : F, ((i : Set Plane))) = ⋃₀ (F : Set (Set Plane)) := by
      ext z
      simp
    rw [hreg, Set.image_iUnion]
    have h3 : ∀ i : F, e '' S1 i = (i : Set Plane) := fun i => (hT i).symm
    simp only [h3]
    rw [hUF, hU]
  refine ⟨N, ⟨C', P, hreg'⟩, rfl, ?_⟩
  show shapeOf R.Δ = shape C'
  have hang : ∀ j : Fin 3, angleAt C'.model j = angleAt R.Δ j := by
    intro j
    show angleAt (Erdos634.DissectionMap.mapTri (Erdos634.Realizable.homothetyEquiv 0 u0 hu0.ne') C.model) j = _
    rw [hmod]
    exact angleAt_model_scaled R.Δ _ u0 hqpos hu0 j
  unfold shape shapeOf
  rw [hang 0, hang 1, hang 2]

/-- the shape of a triangle is the multiset of its three angles -/
theorem shapeOf_card (T : Tri) : Multiset.card (shapeOf T) = 3 := by
  simp [shapeOf]

#print axioms Erdos634.Draft.Wk69.trapDecR_spec_mem

end Erdos634.Draft.Wk69
