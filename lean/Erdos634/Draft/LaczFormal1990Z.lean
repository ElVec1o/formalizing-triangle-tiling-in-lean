import Mathlib
import Erdos634.Draft.LaczFormal1990V
import Erdos634.Draft.LaczFormal1990X
import Erdos634.Draft.LaczFormal1990Y

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.9 (B4), part Z: normalisation of a general rectangle, and the final theorems

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.9), Beeson-Zhang.
`simE` (the similarity `z -> v + c A z`), `mapTriA`, `mapRA`, `simC` (a congruent region dissection mapped by a similarity;
the model is relabelled so that its angles at vertices `0,1,2` are unchanged: `simC_angle`), `sim_pgram` (a rectangle
`pgramSet O u w`, `u perp w`, is carried to `Rect 1 h'`), `normalize_rect`, and the final theorems
`lem39_no_rectangle_1/2/3`: no `CongruentRegionDissection` of a rectangle `pgramSet O u w` has model angles
`(pi/8, pi/4, 5pi/8)`, resp. `(pi/4, pi/3, 5pi/12)`, resp. `(pi/12, pi/4, 2pi/3)` at the vertices `0, 1, 2`.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.TilePlacement Erdos634.RegionDissection Erdos634.Laczkovich.L1990S
  Erdos634.Laczkovich.L1990V Erdos634.Laczkovich.L1990N Erdos634.Draft.LaczFormal.Thm21 Erdos634.Laczkovich.L1990X
  Erdos634.Laczkovich.L1990Y

namespace Erdos634.Laczkovich.L1990Z

/-- the linear map `z ↦ (⟨z,u⟩, ε cross(u,z)) / ‖u‖`. -/
noncomputable def PhiMap (u : Plane) (ε : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun z := mkPt ((u 0 * z 0 + u 1 * z 1) / ‖u‖) (ε * (u 0 * z 1 - u 1 * z 0) / ‖u‖)
  map_add' x y := by
    ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one] <;> ring
  map_smul' c x := by
    ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one] <;> ring

theorem norm_sq_plane' (z : Plane) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]

theorem PhiMap_norm (u : Plane) (hu : u ≠ 0) (ε : ℝ) (hε : ε ^ 2 = 1) (z : Plane) :
    ‖PhiMap u ε z‖ = ‖z‖ := by
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h1 : ‖PhiMap u ε z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [norm_sq_plane', norm_sq_plane']
    simp only [PhiMap, LinearMap.coe_mk, AddHom.coe_mk, mkPt_zero, mkPt_one]
    have hu2 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := norm_sq_plane' u
    field_simp
    rw [hu2]
    have : (ε * (u 0 * z 1 - u 1 * z 0)) ^ 2 = (u 0 * z 1 - u 1 * z 0) ^ 2 := by
      rw [mul_pow, hε, one_mul]
    nlinarith [this]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1


noncomputable def PhiIso (u : Plane) (hu : u ≠ 0) (ε : ℝ) (hε : ε ^ 2 = 1) : Plane ≃ₗᵢ[ℝ] Plane :=
  (({ toLinearMap := PhiMap u ε, norm_map' := PhiMap_norm u hu ε hε } : Plane →ₗᵢ[ℝ] Plane).toLinearIsometryEquiv rfl)

theorem PhiIso_apply (u : Plane) (hu : u ≠ 0) (ε : ℝ) (hε : ε ^ 2 = 1) (z : Plane) :
    PhiIso u hu ε hε z = mkPt ((u 0 * z 0 + u 1 * z 1) / ‖u‖) (ε * (u 0 * z 1 - u 1 * z 0) / ‖u‖) := rfl

/-- the similarity `z ↦ v + c • Φ z`, as an affine equivalence. -/
noncomputable def simE (A : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (hc : c ≠ 0) (v : Plane) : Plane ≃ᵃ[ℝ] Plane :=
  (A.toLinearEquiv.trans (LinearEquiv.smulOfNeZero ℝ Plane c hc)).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ Plane v)

theorem simE_apply (A : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (hc : c ≠ 0) (v z : Plane) :
    simE A c hc v z = v + c • A z := by
  simp [simE, add_comm]

theorem simE_dist (A : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (hc : 0 < c) (v x y : Plane) :
    dist (simE A c hc.ne' v x) (simE A c hc.ne' v y) = c * dist x y := by
  rw [simE_apply, simE_apply, dist_eq_norm, dist_eq_norm]
  have : v + c • A x - (v + c • A y) = c • A (x - y) := by
    rw [map_sub, smul_sub]; abel
  rw [this, norm_smul, A.norm_map, Real.norm_eq_abs, abs_of_pos hc]

theorem simE_angle (A : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (hc : 0 < c) (v p q r : Plane) :
    EuclideanGeometry.angle (V := Plane) (simE A c hc.ne' v p) (simE A c hc.ne' v q) (simE A c hc.ne' v r) =
      EuclideanGeometry.angle (V := Plane) p q r := by
  unfold EuclideanGeometry.angle
  simp only [vsub_eq_sub, simE_apply]
  have e1 : v + c • A p - (v + c • A q) = c • A (p - q) := by rw [map_sub, smul_sub]; abel
  have e2 : v + c • A r - (v + c • A q) = c • A (r - q) := by rw [map_sub, smul_sub]; abel
  rw [e1, e2, InnerProductGeometry.angle_smul_smul hc.ne']
  exact A.toLinearIsometry.angle_map _ _


/-! ## Mapping tiles by an affine equivalence -/

noncomputable def mapTriA (e : Plane ≃ᵃ[ℝ] Plane) (T : Tri) : Tri where
  pts k := e (T.pts k)
  indep := T.indep.map' e.toAffineMap e.injective

@[simp] theorem mapTriA_pts (e : Plane ≃ᵃ[ℝ] Plane) (T : Tri) (k : Fin 3) : (mapTriA e T).pts k = e (T.pts k) := rfl

theorem mapTriA_carrier (e : Plane ≃ᵃ[ℝ] Plane) (T : Tri) : (mapTriA e T).carrier = e '' T.carrier := by
  unfold Tri.carrier
  have h := AffineMap.image_convexHull (e.toAffineMap) (Set.range T.pts)
  simp only [AffineEquiv.coe_toAffineMap] at h
  rw [h, ← Set.range_comp]
  rfl

theorem mapTriA_interior (e : Plane ≃ᵃ[ℝ] Plane) (T : Tri) :
    interior (mapTriA e T).carrier = e '' interior T.carrier := by
  rw [mapTriA_carrier]
  exact (e.toHomeomorphOfFiniteDimensional.image_interior T.carrier).symm


noncomputable def mapRA {N : ℕ} (e : Plane ≃ᵃ[ℝ] Plane) (R : RegionDissection N) : RegionDissection N where
  region := e '' R.region
  tile i := mapTriA e (R.tile i)
  covers := by
    rw [← R.covers, Set.image_iUnion]
    exact Set.iUnion_congr (fun i => mapTriA_carrier e _)
  interiors_disjoint := by
    intro i j hij
    simp only [mapTriA_interior]
    exact (Set.disjoint_image_iff e.injective).mpr (R.interiors_disjoint hij)

theorem angleAt_relabel (T : Tri) (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    angleAt (T.relabel σ) k = angleAt T (σ k) := by
  rcases perm_shift σ k with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · unfold angleAt cornerAngle
    simp only [Tri.relabel_pts, Function.comp, e1, e2]
  · unfold angleAt cornerAngle
    simp only [Tri.relabel_pts, Function.comp, e1, e2]
    exact EuclideanGeometry.angle_comm (V := Plane) _ _ _

theorem angleAt_mapTriA (A : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (hc : 0 < c) (v : Plane) (T : Tri) (l : Fin 3) :
    angleAt (mapTriA (simE A c hc.ne' v) T) l = angleAt T l := by
  unfold angleAt cornerAngle
  exact simE_angle A c hc v _ _ _

noncomputable def simC {N : ℕ} (C : CongruentRegionDissection N) (hN : 0 < N) (A : Plane ≃ₗᵢ[ℝ] Plane)
    (c : ℝ) (hc : 0 < c) (v : Plane) : CongruentRegionDissection N where
  toRegionDissection := mapRA (simE A c hc.ne' v) C.toRegionDissection
  model := (mapTriA (simE A c hc.ne' v) (C.tile ⟨0, hN⟩)).relabel (tauOf C ⟨0, hN⟩).symm
  tiles_congruent := by
    intro i
    refine Erdos634.SssCongruent.congruent_of_dist_perm (tauOf C i) (fun a b => ?_)
    show dist (simE A c hc.ne' v ((C.tile i).pts a)) (simE A c hc.ne' v ((C.tile i).pts b)) =
      dist (simE A c hc.ne' v ((C.tile ⟨0, hN⟩).pts ((tauOf C ⟨0, hN⟩).symm (tauOf C i a))))
        (simE A c hc.ne' v ((C.tile ⟨0, hN⟩).pts ((tauOf C ⟨0, hN⟩).symm (tauOf C i b))))
    rw [simE_dist A c hc, simE_dist A c hc, tauOf_dist C i a b, tauOf_dist C ⟨0, hN⟩]
    simp

theorem simC_region {N : ℕ} (C : CongruentRegionDissection N) (hN : 0 < N) (A : Plane ≃ₗᵢ[ℝ] Plane)
    (c : ℝ) (hc : 0 < c) (v : Plane) :
    (simC C hN A c hc v).region = simE A c hc.ne' v '' C.region := rfl

theorem simC_angle {N : ℕ} (C : CongruentRegionDissection N) (hN : 0 < N) (A : Plane ≃ₗᵢ[ℝ] Plane)
    (c : ℝ) (hc : 0 < c) (v : Plane) (k : Fin 3) :
    angleAt (simC C hN A c hc v).model k = angleAt C.model k := by
  show angleAt ((mapTriA (simE A c hc.ne' v) (C.tile ⟨0, hN⟩)).relabel (tauOf C ⟨0, hN⟩).symm) k = _
  rw [angleAt_relabel, angleAt_mapTriA A c hc v, (tauOf_spec C ⟨0, hN⟩ _).1]
  simp


theorem Rect_eq_pgram (W H : ℝ) (hW : 0 < W) (hH : 0 < H) :
    Rect W H = pgramSet 0 (mkPt W 0) (mkPt 0 H) := by
  ext z
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    refine ⟨z 0 / W, ⟨by positivity, by rw [div_le_one hW]; exact h1⟩, z 1 / H,
      ⟨by positivity, by rw [div_le_one hH]; exact h3⟩, ?_⟩
    ext l; fin_cases l <;> simp <;> field_simp
  · rintro ⟨s, ⟨hs0, hs1⟩, t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨by simp; positivity, by simp; nlinarith, by simp; positivity, by simp; nlinarith⟩

theorem sim_pgram (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0) (hperp : u 0 * w 0 + u 1 * w 1 = 0) :
    ∃ (A : Plane ≃ₗᵢ[ℝ] Plane) (c : ℝ) (hc : 0 < c) (v : Plane) (h' : ℝ), 0 < h' ∧
      simE A c hc.ne' v '' pgramSet O u w = Rect 1 h' := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hn2 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := norm_sq_plane' u
  have hw2 : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := norm_sq_plane' w
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hcr : cross2 u w ≠ 0 := by
    intro h
    have : (u 0 ^ 2 + u 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) = (u 0 * w 0 + u 1 * w 1) ^ 2 + (u 0 * w 1 - u 1 * w 0) ^ 2 := by ring
    rw [hperp] at this
    simp only [cross2] at h
    rw [h] at this
    have h1 : 0 < (u 0 ^ 2 + u 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by
      rw [← hn2, ← hw2]; positivity
    nlinarith
  set ε : ℝ := if 0 < cross2 u w then 1 else -1 with hε
  have hε2 : ε ^ 2 = 1 := by rw [hε]; split_ifs <;> norm_num
  have hεc : ε * cross2 u w = |cross2 u w| := by
    rw [hε]; split_ifs with h
    · rw [one_mul, abs_of_pos h]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp h) hcr), neg_one_mul]
  set A := PhiIso u hu ε hε2 with hA
  set c : ℝ := 1 / ‖u‖ with hc
  have hcpos : 0 < c := by positivity
  set v : Plane := -(c • A O) with hv
  have hh' : 0 < |cross2 u w| / ‖u‖ ^ 2 := by positivity
  refine ⟨A, c, hcpos, v, |cross2 u w| / ‖u‖ ^ 2, hh', ?_⟩
  have hAu : A u = mkPt ‖u‖ 0 := by
    rw [hA, PhiIso_apply]
    congr 1
    · field_simp; nlinarith [hn2]
    · have h0 : u 0 * u 1 - u 1 * u 0 = 0 := by ring
      simp [h0]
  have hAw : A w = mkPt 0 (ε * cross2 u w / ‖u‖) := by
    rw [hA, PhiIso_apply]
    simp only [cross2, hperp, zero_div]
  have hcAu : c • A u = mkPt 1 0 := by
    rw [hAu, smul_mkPt, hc]; congr 1
    · field_simp
    · simp
  have hcAw : c • A w = mkPt 0 (|cross2 u w| / ‖u‖ ^ 2) := by
    rw [hAw, smul_mkPt, hc, ← hεc]; congr 1
    · simp
    · field_simp
  rw [Rect_eq_pgram 1 _ one_pos hh']
  ext z
  constructor
  · rintro ⟨x, ⟨s, hs, t, ht, rfl⟩, rfl⟩
    refine ⟨s, hs, t, ht, ?_⟩
    rw [simE_apply, hv]
    have : c • A (O + s • u + t • w) = c • A O + s • (c • A u) + t • (c • A w) := by
      simp only [map_add, map_smul, smul_add]
      rw [smul_comm c s, smul_comm c t]
    rw [this, hcAu, hcAw]
    abel
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨O + s • u + t • w, ⟨s, hs, t, ht, rfl⟩, ?_⟩
    rw [simE_apply, hv]
    have : c • A (O + s • u + t • w) = c • A O + s • (c • A u) + t • (c • A w) := by
      simp only [map_add, map_smul, smul_add]
      rw [smul_comm c s, smul_comm c t]
    rw [this, hcAu, hcAw]
    abel


theorem pgram_pos {N : ℕ} (C : CongruentRegionDissection N) (O u w : Plane)
    (hreg : C.region = pgramSet O u w) : 0 < N := by
  have hO : O ∈ C.region := by
    rw [hreg]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  rw [← C.covers] at hO
  obtain ⟨i, _⟩ := Set.mem_iUnion.mp hO
  exact Fin.pos i

/-- the normalisation: a congruent dissection of a rectangle `pgramSet O u w` (`u ⟂ w`, both nonzero) becomes one of
`Rect 1 h'` with the same model angles. -/
theorem normalize_rect {N : ℕ} (C : CongruentRegionDissection N) (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0)
    (hperp : u 0 * w 0 + u 1 * w 1 = 0) (hreg : C.region = pgramSet O u w) :
    ∃ (C' : CongruentRegionDissection N) (h' : ℝ), 0 < h' ∧ C'.region = Rect 1 h' ∧
      ∀ k, angleAt C'.model k = angleAt C.model k := by
  have hN := pgram_pos C O u w hreg
  obtain ⟨A, c, hc, v, h', hh', himg⟩ := sim_pgram O u w hu hw hperp
  exact ⟨simC C hN A c hc v, h', hh', by rw [simC_region, hreg, himg], simC_angle C hN A c hc v⟩

/-- **Lemma 3.9 (DCG48), first triple, for an arbitrary rectangle.** -/
theorem lem39_no_rectangle_1 {N : ℕ} (C : CongruentRegionDissection N) (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0)
    (hperp : u 0 * w 0 + u 1 * w 1 = 0) (hreg : C.region = pgramSet O u w)
    (h0 : angleAt C.model 0 = Real.pi / 8) (h1 : angleAt C.model 1 = Real.pi / 4)
    (h2 : angleAt C.model 2 = 5 * Real.pi / 8) : False := by
  obtain ⟨C', h', hh', hreg', hang⟩ := normalize_rect C O u w hu hw hperp hreg
  exact lem39_no_rectangle_triple1 C' hh' hreg' (by rw [hang]; exact h0) (by rw [hang]; exact h1)
    (by rw [hang]; exact h2)

/-- **Lemma 3.9 (DCG48), second triple, for an arbitrary rectangle.** -/
theorem lem39_no_rectangle_2 {N : ℕ} (C : CongruentRegionDissection N) (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0)
    (hperp : u 0 * w 0 + u 1 * w 1 = 0) (hreg : C.region = pgramSet O u w)
    (h0 : angleAt C.model 0 = Real.pi / 4) (h1 : angleAt C.model 1 = Real.pi / 3)
    (h2 : angleAt C.model 2 = 5 * Real.pi / 12) : False := by
  obtain ⟨C', h', hh', hreg', hang⟩ := normalize_rect C O u w hu hw hperp hreg
  exact lem39_no_rectangle_triple2 C' hh' hreg' (by rw [hang]; exact h0) (by rw [hang]; exact h1)
    (by rw [hang]; exact h2)

/-- **Lemma 3.9 (DCG48), third triple, for an arbitrary rectangle.** -/
theorem lem39_no_rectangle_3 {N : ℕ} (C : CongruentRegionDissection N) (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0)
    (hperp : u 0 * w 0 + u 1 * w 1 = 0) (hreg : C.region = pgramSet O u w)
    (h0 : angleAt C.model 0 = Real.pi / 12) (h1 : angleAt C.model 1 = Real.pi / 4)
    (h2 : angleAt C.model 2 = 2 * Real.pi / 3) : False := by
  obtain ⟨C', h', hh', hreg', hang⟩ := normalize_rect C O u w hu hw hperp hreg
  exact lem39_no_rectangle_triple3 C' hh' hreg' (by rw [hang]; exact h0) (by rw [hang]; exact h1)
    (by rw [hang]; exact h2)

end Erdos634.Laczkovich.L1990Z

#print axioms Erdos634.Laczkovich.L1990Z.lem39_no_rectangle_1
#print axioms Erdos634.Laczkovich.L1990Z.lem39_no_rectangle_2
#print axioms Erdos634.Laczkovich.L1990Z.lem39_no_rectangle_3
