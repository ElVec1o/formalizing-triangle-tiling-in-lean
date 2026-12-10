import Mathlib
import Erdos634.Draft.LaczFormal23WitB2
import Erdos634.Draft.LaczFormalTransport
import Erdos634.Draft.LaczFormal1990Z
import Erdos634.Draft.Wk22Abundant
import Erdos634.Draft.LaczWrapDMIntro
import Erdos634.Draft.Wk22CSix

/-!
# Wk74B: the isosceles right triangle is neither abundant nor simple (Laczkovich, 2026-11-28)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: M. Laczkovich (Discrete Math. 140 (1995) 79-94, Introduction; the construction is Combinatorica 10 (1990) 281-306, section 5,
Figs. 11 and 12).

Printed (DM 140, Introduction): "The isosceles right triangle is neither abundant nor simple (see Theorem 5.3 of this paper and Section 5
of [2])."  Section 5 of [2] shows that the isosceles right triangle `Delta_0` is tiled by triangles similar to the
`(pi/8, pi/4, 5 pi/8)` triangle `Delta_1`.  DM 140 gives no figure; Figs. 11 and 12 of [2] give no coordinates either.  The coordinates
(in `Q(sqrt 2)`) were reconstructed on 2026-10-24 from the figure labels (work item `internal notes`) and the
square of Fig. 12 (74 triangles) is the kernel-checked dissection `L23WitB`.  `Delta_0` (legs `1 + 3 sqrt 2`) is exactly its first
37 tiles.  This leaf proves that, with the vertices-inside, pairwise-disjointness and exact-area checks, so nothing is taken from the
drawing itself.  The reconstruction is a construction of ours following the printed figure: only the exact checks are relied on.
* `tri0RD` : the region dissection of the triangle `(0,0), (L,0), (0,L)` into 37 triangles similar to `Delta_1`.
* `delta1_mem_sSet` : for EVERY isosceles right triangle `T`, `{pi/8, pi/4, 5 pi/8}` is in `sSet T`.
* `rightIso_not_simple` : `s(T)` is finite and `1 < s(T)`.
* `rightIso_neither` : not abundant and not simple.
Controls: `tile37_outside` (the 38th tile of the square is NOT in the triangle), `first36_do_not_cover` (36 tiles do not cover);
witness `isRightIso_tri0`.
-/

open scoped Classical
open EuclideanGeometry MeasureTheory
open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom Erdos634.RegionDissection
open Erdos634.Laczkovich.L23WitBCore Erdos634.Laczkovich.L23WitBCore.Q2
open Erdos634.Laczkovich.L23WitB
open Erdos634.Draft.LaczFormal.T51i14 (sSet sT)
open Erdos634.Draft.LaczFormal.RG (SimRD)
open Erdos634.Laczkovich9 (shape shape_perm cSet)

namespace Erdos634.Draft.Wk74

/-- the first 37 tiles of the 74-tile square of `L23WitB` (the half `x + y <= L`). -/
def D37 (i : Fin 37) : Erdos634.Laczkovich.L23WitBCore.Tile := D (Fin.castLE (by norm_num) i)

noncomputable def tl37 (i : Fin 37) : Tri := tl (Fin.castLE (by norm_num) i)

/-- kernel check: all vertices of the 37 tiles satisfy `x + y <= L`. -/
theorem allHyp : ∀ i : Fin 37, ∀ k : Fin 3, le0 ((D37 i).vx k + (D37 i).vy k - Lq) = true := by decide +kernel

/-- kernel check: the 37 absolute determinants add up to `L^2` (twice the area of the triangle). -/
theorem area37 : sumAbs D37 = Lq * Lq := by decide +kernel

theorem detT0 : det3 0 0 (toR Lq) 0 0 (toR Lq) ≠ 0 := by
  have h := hLpos
  have e : det3 0 0 (toR Lq) 0 0 (toR Lq) = toR Lq * toR Lq := by unfold det3; ring
  rw [e]; exact (mul_pos h h).ne'

/-- the isosceles right triangle `Delta_0` with legs `L = 1 + 3 sqrt 2`, right angle at vertex 0. -/
noncomputable def T0 : Tri := mkTri 0 0 (toR Lq) 0 0 (toR Lq) detT0

theorem T0_p0 : T0.pts 0 = mkPt 0 0 := rfl
theorem T0_p1 : T0.pts 1 = mkPt (toR Lq) 0 := rfl
theorem T0_p2 : T0.pts 2 = mkPt 0 (toR Lq) := rfl

theorem mem_T0 (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ toR Lq) : mkPt x y ∈ T0.carrier := by
  have hL := hLpos
  have hw : ∀ k ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ (![1 - (x + y) / toR Lq, x / toR Lq, y / toR Lq] : Fin 3 → ℝ) k := by
    intro k _
    fin_cases k
    · show 0 ≤ 1 - (x + y) / toR Lq
      have : (x + y) / toR Lq ≤ 1 := by rw [div_le_one hL]; exact h
      linarith
    · show 0 ≤ x / toR Lq
      exact div_nonneg hx hL.le
    · show 0 ≤ y / toR Lq
      exact div_nonneg hy hL.le
  have hs : ∑ k, (![1 - (x + y) / toR Lq, x / toR Lq, y / toR Lq] : Fin 3 → ℝ) k = 1 := by
    simp [Fin.sum_univ_three]; ring
  have hm := (convex_convexHull ℝ (Set.range T0.pts)).sum_mem hw hs
    (z := T0.pts) (fun k _ => subset_convexHull ℝ _ (Set.mem_range_self k))
  have e : ∑ k, (![1 - (x + y) / toR Lq, x / toR Lq, y / toR Lq] : Fin 3 → ℝ) k • T0.pts k = mkPt x y := by
    rw [Fin.sum_univ_three]
    ext c
    fin_cases c <;> simp [T0_p0, T0_p1, T0_p2, mkPt_zero, mkPt_one] <;> field_simp
  rw [e] at hm
  exact hm

theorem tl37_sub (i : Fin 37) : (tl37 i).carrier ⊆ T0.carrier := by
  refine convexHull_min ?_ (by unfold Tri.carrier; exact convex_convexHull ℝ _)
  rintro p ⟨k, rfl⟩
  have hp : (tl37 i).pts k = mkPt (toR ((D37 i).vx k)) (toR ((D37 i).vy k)) := tl_pts _ k
  rw [hp]
  have hok : (D37 i).ok Lq := allOk _
  obtain ⟨a0, -, a2, -⟩ := hok.2.2.1 k
  have b0 := le0_sound a0
  have b2 := le0_sound a2
  have b := le0_sound (allHyp i k)
  simp only [toR_neg, toR_sub, toR_add] at b0 b2 b
  exact mem_T0 _ _ (by linarith) (by linarith) (by linarith)

theorem tl37_disj : Pairwise fun i j => Disjoint (interior (tl37 i).carrier) (interior (tl37 j).carrier) := by
  intro i j hij
  exact hdisjTl (fun h => hij (Fin.castLE_injective _ h))

theorem det_tl (j : Fin 74) : Erdos634.AreaDet.detTri (tl j) =
    det3 (toR (D j).x0) (toR (D j).y0) (toR (D j).x1) (toR (D j).y1) (toR (D j).x2) (toR (D j).y2) := by
  unfold tl
  exact Erdos634.CertCoord.detTri_mkTri _ _ _ _ _ _ _

theorem det_sum37 : ∑ i, |Erdos634.AreaDet.detTri (tl37 i)| = toR Lq * toR Lq := by
  have h1 : ∀ i, Erdos634.AreaDet.detTri (tl37 i) =
      det3 (toR (D37 i).x0) (toR (D37 i).y0) (toR (D37 i).x1) (toR (D37 i).y1) (toR (D37 i).x2) (toR (D37 i).y2) :=
    fun i => det_tl _
  simp only [h1]
  rw [sum_abs_sound D37 Lq (fun i => allOk _), area37, toR_mul]

theorem detT0_abs : |Erdos634.AreaDet.detTri T0| = toR Lq * toR Lq := by
  have hL := hLpos
  unfold T0
  rw [Erdos634.CertCoord.detTri_mkTri]
  have e : det3 0 0 (toR Lq) 0 0 (toR Lq) = toR Lq * toR Lq := by unfold det3; ring
  rw [e, abs_of_pos (mul_pos hL hL)]

theorem vol37 : ∑ i, volume (tl37 i).carrier = volume T0.carrier := by
  simp only [Erdos634.AreaDet.volume_eq_det_mul]
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _), det_sum37, detT0_abs]

theorem cover37 : (⋃ i, (tl37 i).carrier) = T0.carrier :=
  covers_of_volume_tri T0 tl37 tl37_sub tl37_disj vol37

noncomputable def tri0RD : RegionDissection 37 where
  region := T0.carrier
  tile := tl37
  covers := cover37
  interiors_disjoint := tl37_disj

/-- the tile model: tile 0 of the square. -/
noncomputable def model1 : Tri := tl37 0

theorem tri0_similar (i : Fin 37) : ∃ σ : Equiv.Perm (Fin 3), ∀ v, model1.angleAt (σ v) = (tl37 i).angleAt v := by
  refine ⟨(permOf (D (Fin.castLE (by norm_num) i)).c).trans (permOf (D (Fin.castLE (by norm_num) (0 : Fin 37))).c).symm,
    fun v => ?_⟩
  unfold model1 tl37
  rw [tl_angle, tl_angle]
  simp

/-- `Delta_1` has angles `pi/8, pi/4, 5 pi/8`. -/
theorem shape_model1 : shape model1 = ({Real.pi / 8, Real.pi / 4, 5 * Real.pi / 8} : Multiset ℝ) := by
  have e : ∀ k, model1.angleAt ((permOf (D (Fin.castLE (by norm_num) (0 : Fin 37))).c).symm k) = M k := by
    intro k
    unfold model1 tl37
    rw [tl_angle]
    simp
  rw [shape_perm model1 (permOf (D (Fin.castLE (by norm_num) (0 : Fin 37))).c).symm, e, e, e]
  rfl

/-! ### the angles of `Delta_0` -/

theorem T0_opp : T0.oppLen 0 = toR Lq * Real.sqrt 2 ∧ T0.oppLen 1 = toR Lq ∧ T0.oppLen 2 = toR Lq := by
  have hL := hLpos
  have r2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have key : ∀ (p q : Plane) (d : ℝ), 0 ≤ d → dist p q ^ 2 = d ^ 2 → dist p q = d :=
    fun p q d hd h => (sq_eq_sq₀ dist_nonneg hd).mp h
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (toR Lq) 0) (mkPt 0 (toR Lq)) = _
    refine key _ _ _ (by positivity) ?_
    rw [dist_sq_mkPt, mul_pow, r2]; ring
  · show dist (mkPt 0 (toR Lq)) (mkPt 0 0) = _
    refine key _ _ _ hL.le ?_
    rw [dist_sq_mkPt]; ring
  · show dist (mkPt 0 0) (mkPt (toR Lq) 0) = _
    refine key _ _ _ hL.le ?_
    rw [dist_sq_mkPt]; ring

theorem T0_angles : T0.angleAt 0 = Real.pi / 2 ∧ T0.angleAt 1 = Real.pi / 4 ∧ T0.angleAt 2 = Real.pi / 4 := by
  have hL := hLpos
  have hpi := Real.pi_pos
  have r2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have rp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨o0, o1, o2⟩ := T0_opp
  obtain ⟨c0, c1, c2⟩ := Erdos634.Laczkovich.L23WitA.cos_ang T0 _ _ _ (by positivity) hL hL o0 o1 o2
  have q : ((toR Lq) ^ 2 + (toR Lq * Real.sqrt 2) ^ 2 - (toR Lq) ^ 2) / (2 * toR Lq * (toR Lq * Real.sqrt 2))
      = Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    ring
  refine ⟨?_, ?_, ?_⟩
  · refine Erdos634.Laczkovich.L23WitA.angleAt_of_cos' T0 0 _ (by linarith) (by linarith) ?_
    rw [c0, Real.cos_pi_div_two, mul_pow, r2, div_eq_zero_iff]
    left; ring
  · refine Erdos634.Laczkovich.L23WitA.angleAt_of_cos' T0 1 _ (by linarith) (by linarith) ?_
    rw [c1, Real.cos_pi_div_four]
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (0 : ℝ) * r2
  · refine Erdos634.Laczkovich.L23WitA.angleAt_of_cos' T0 2 _ (by linarith) (by linarith) ?_
    rw [c2, Real.cos_pi_div_four]
    have e : (toR Lq * Real.sqrt 2) ^ 2 + toR Lq ^ 2 - toR Lq ^ 2 = (toR Lq * Real.sqrt 2) ^ 2 := by ring
    rw [e, div_eq_div_iff (by positivity) (by norm_num)]
    ring

/-! ### transport to every isosceles right triangle -/

theorem angle_of_dist_scaled (r : ℝ) (hr : 0 < r) (a b c a' b' c' : Plane) (h1 : dist a' b' = r * dist a b)
    (h2 : dist c' b' = r * dist c b) (h3 : dist a' c' = r * dist a c) : ∠ a' b' c' = ∠ a b c := by
  have inn : ∀ x y z : Plane, inner ℝ (x - y) (z - y) = (dist x y * dist x y + dist z y * dist z y - dist x z * dist x z) / 2 := by
    intro x y z
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
      show (x - y) - (z - y) = x - z by abel, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
  unfold EuclideanGeometry.angle InnerProductGeometry.angle
  congr 1
  simp only [vsub_eq_sub]
  rw [inn, inn, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, h1, h2, h3]
  have hr0 : r ≠ 0 := hr.ne'
  have e1 : (r * dist a b * (r * dist a b) + r * dist c b * (r * dist c b) - r * dist a c * (r * dist a c)) / 2
      = r ^ 2 * ((dist a b * dist a b + dist c b * dist c b - dist a c * dist a c) / 2) := by ring
  have e2 : r * dist a b * (r * dist c b) = r ^ 2 * (dist a b * dist c b) := by ring
  rw [e1, e2, mul_div_mul_left _ _ (pow_ne_zero 2 hr0)]

/-- an isosceles right triangle: a right angle at some vertex and `pi/4` at the two others. -/
def IsRightIso (T : Tri) : Prop :=
  ∃ k : Fin 3, T.angleAt k = Real.pi / 2 ∧ T.angleAt (k + 1) = Real.pi / 4 ∧ T.angleAt (k + 2) = Real.pi / 4

theorem isRightIso_T0 : IsRightIso T0 := by
  refine ⟨0, T0_angles.1, ?_, ?_⟩
  · simpa using T0_angles.2.1
  · simpa using T0_angles.2.2

/-- the dissection of `Delta_0` carried to every isosceles right triangle. -/
theorem exists_simRD_right0 (T : Tri) (h0 : T.angleAt 0 = Real.pi / 2) (h2 : T.angleAt 2 = Real.pi / 4) :
    ∃ D : SimRD 37, D.region = T.carrier ∧ D.model = model1 := by
  have a1 : ∠ (T0.pts 1) (T0.pts 0) (T0.pts 2) = ∠ (T.pts 1) (T.pts 0) (T.pts 2) := by
    have u : T0.angleAt 0 = T.angleAt 0 := by rw [T0_angles.1, h0]
    exact u
  have a2 : ∠ (T0.pts 0) (T0.pts 2) (T0.pts 1) = ∠ (T.pts 0) (T.pts 2) (T.pts 1) := by
    have u : T0.angleAt 2 = T.angleAt 2 := by rw [T0_angles.2.2, h2]
    exact u
  obtain ⟨r, hr, hdist⟩ := Erdos634.LaczTransport.sim_of_angles T0 T 1 0 2 (by decide) (by decide) (by decide) a1 a2
  set hom := Erdos634.Realizable.homothetyEquiv (T0.pts 0) r hr.ne' with hhom
  have hU : (Erdos634.DissectionMap.mapTri hom T0).Congruent T := by
    refine Erdos634.SssCongruent.congruent_of_dist (fun i j => ?_)
    show dist (hom (T0.pts i)) (hom (T0.pts j)) = _
    rw [hhom, Erdos634.Realizable.homothetyEquiv_dist, abs_of_pos hr, hdist]
  obtain ⟨f, σ, hf⟩ := hU
  let g : Plane ≃ᵃⁱ[ℝ] Plane := f.toRealAffineIsometryEquiv
  let e : Plane ≃ᵃ[ℝ] Plane := hom.trans g.toAffineEquiv
  have he : ∀ x y : Plane, dist (e x) (e y) = r * dist x y := by
    intro x y
    show dist (g (hom x)) (g (hom y)) = _
    rw [g.dist_map, hhom, Erdos634.Realizable.homothetyEquiv_dist, abs_of_pos hr]
  have hang : ∀ (U : Tri) (v : Fin 3), (Erdos634.Laczkovich.L1990Z.mapTriA e U).angleAt v = U.angleAt v := by
    intro U v
    exact angle_of_dist_scaled r hr _ _ _ _ _ _ (he _ _) (he _ _) (he _ _)
  have hcar : (Erdos634.Laczkovich.L1990Z.mapTriA e T0).carrier = T.carrier := by
    have hpts : ∀ k, (Erdos634.Laczkovich.L1990Z.mapTriA e T0).pts k = T.pts (σ k) := fun k => hf k
    unfold Tri.carrier
    rw [show (Erdos634.Laczkovich.L1990Z.mapTriA e T0).pts = T.pts ∘ σ from funext hpts,
      Function.Surjective.range_comp σ.surjective]
  let R := Erdos634.Laczkovich.L1990Z.mapRA e tri0RD
  refine ⟨{ toRegionDissection := R, model := model1, angles_match := ?_ }, ?_, rfl⟩
  · intro i
    obtain ⟨τ, hτ⟩ := tri0_similar i
    refine ⟨τ, fun v => ?_⟩
    show model1.angleAt (τ v) = (Erdos634.Laczkovich.L1990Z.mapTriA e (tl37 i)).angleAt v
    rw [hang, hτ]
  · show e '' T0.carrier = T.carrier
    rw [← Erdos634.Laczkovich.L1990Z.mapTriA_carrier]
    exact hcar

theorem relabel_shape (T : Tri) (σ : Equiv.Perm (Fin 3)) (k : Fin 3) : (T.relabel σ).angleAt k = T.angleAt (σ k) :=
  Erdos634.Laczkovich.L1990Z.angleAt_relabel T σ k

/-- **`Delta_1 = (pi/8, pi/4, 5 pi/8)` is in `sSet T` for every isosceles right triangle `T`.** -/
theorem delta1_mem_sSet (T : Tri) (h : IsRightIso T) :
    ({Real.pi / 8, Real.pi / 4, 5 * Real.pi / 8} : Multiset ℝ) ∈ sSet T := by
  obtain ⟨k, h0, -, h2⟩ := h
  set σ : Equiv.Perm (Fin 3) := Equiv.addRight k with hσ
  have s0 : σ 0 = k := by simp [hσ]
  have s2 : σ 2 = k + 2 := by simp [hσ, add_comm]
  have b0 : (T.relabel σ).angleAt 0 = Real.pi / 2 := by rw [relabel_shape, s0]; exact h0
  have b2 : (T.relabel σ).angleAt 2 = Real.pi / 4 := by rw [relabel_shape, s2]; exact h2
  obtain ⟨D, hD, hm⟩ := exists_simRD_right0 (T.relabel σ) b0 b2
  refine ⟨37, D, ?_, ?_⟩
  · rw [hD, Erdos634.Laczkovich9.relabel_carrier]
  · rw [hm, shape_model1]

theorem rightIso_shape (T : Tri) (h : IsRightIso T) :
    shape T = ({Real.pi / 2, Real.pi / 4, Real.pi / 4} : Multiset ℝ) := by
  obtain ⟨k, h0, h1, h2⟩ := h
  set σ : Equiv.Perm (Fin 3) := Equiv.addRight k with hσ
  have s0 : σ 0 = k := by simp [hσ]
  have s1 : σ 1 = k + 1 := by simp [hσ, add_comm]
  have s2 : σ 2 = k + 2 := by simp [hσ, add_comm]
  rw [shape_perm T σ, s0, s1, s2, h0, h1, h2]

theorem delta1_ne_rightIso (T : Tri) (h : IsRightIso T) :
    ({Real.pi / 8, Real.pi / 4, 5 * Real.pi / 8} : Multiset ℝ) ≠ shape T := by
  intro e
  have hpi := Real.pi_pos
  have hm : Real.pi / 8 ∈ shape T := by rw [← e]; simp
  rw [rightIso_shape T h] at hm
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
  rcases hm with h1 | h1 | h1 <;> linarith

theorem rightIso_not_equilateral (T : Tri) (h : IsRightIso T) : ∃ k, T.angleAt k ≠ Real.pi / 3 := by
  obtain ⟨k, h0, -, -⟩ := h
  refine ⟨k, ?_⟩
  rw [h0]
  intro e
  have := Real.pi_pos
  linarith

theorem self_mem_sSet' (T : Tri) : shape T ∈ sSet T :=
  Erdos634.Draft.Wk22CSix.cSet_subset_sSet T (Erdos634.Laczkovich9.self_mem_cSet T)

/-- **The isosceles right triangle is not simple:** `s(T)` is finite and `s(T) > 1` (so `s(T) != 1`). -/
theorem rightIso_not_simple (T : Tri) (h : IsRightIso T) : (sSet T).Finite ∧ 1 < sT T := by
  obtain ⟨hf, -⟩ := Erdos634.Draft.LaczWrapDMIntro.sT_le_six T (rightIso_not_equilateral T h)
  refine ⟨hf, ?_⟩
  exact (Set.one_lt_ncard hf).mpr ⟨_, delta1_mem_sSet T h, _, self_mem_sSet' T, delta1_ne_rightIso T h⟩

/-- an isosceles right triangle is not abundant (`c(T) = 1`; Theorem 5.3). -/
theorem rightIso_not_abundant (T : Tri) (h : IsRightIso T) : ¬ Erdos634.Draft.Wk22Abundant.Abundant T := by
  obtain ⟨k, h0, h1, h2⟩ := h
  have hpi := Real.pi_pos
  have f1 : ∀ x : Fin 3, x + 1 + 2 = x := by decide
  have f2 : ∀ x : Fin 3, x + 2 + 1 = x := by decide
  have f3 : ∀ x : Fin 3, x + 1 + 1 = x + 2 := by decide
  have f4 : ∀ x : Fin 3, x + 2 + 2 = x + 1 := by decide
  have hk1 : k + 1 + 2 = k := f1 k
  have hk2 : k + 2 + 1 = k := f2 k
  -- apex at the right-angle vertex `k`
  have hiso : dist (T.pts k) (T.pts (k + 1)) = dist (T.pts k) (T.pts (k + 2)) := by
    have a1 : ∠ (T.pts (k + 1 + 1)) (T.pts (k + 1)) (T.pts k) = Real.pi / 4 := by
      have u : T.angleAt (k + 1) = ∠ (T.pts (k + 1 + 1)) (T.pts (k + 1)) (T.pts (k + 1 + 2)) := rfl
      rw [hk1] at u
      rw [← u]; exact h1
    have a2 : ∠ (T.pts k) (T.pts (k + 2)) (T.pts (k + 2 + 2)) = Real.pi / 4 := by
      have u : T.angleAt (k + 2) = ∠ (T.pts (k + 2 + 1)) (T.pts (k + 2)) (T.pts (k + 2 + 2)) := rfl
      rw [hk2] at u
      rw [← u]; exact h2
    rw [f3 k] at a1
    rw [f4 k] at a2
    apply EuclideanGeometry.dist_eq_of_angle_eq_angle_of_angle_ne_pi
    · rw [EuclideanGeometry.angle_comm, a1]
      exact a2.symm
    · have u : T.angleAt k = ∠ (T.pts (k + 1)) (T.pts k) (T.pts (k + 2)) := rfl
      first
        | (rw [← u, h0]; intro e; linarith)
        | (rw [EuclideanGeometry.angle_comm, ← u, h0]; intro e; linarith)
  intro hab
  exact (Erdos634.Draft.Wk22Abundant.isosceles_abundant_iff_any T k hiso).mp hab h1

/-- **DM 140, Introduction: "The isosceles right triangle is neither abundant nor simple."** -/
theorem rightIso_neither (T : Tri) (h : IsRightIso T) :
    ¬ Erdos634.Draft.Wk22Abundant.Abundant T ∧ (sSet T).Finite ∧ sT T ≠ 1 := by
  obtain ⟨hf, h1⟩ := rightIso_not_simple T h
  exact ⟨rightIso_not_abundant T h, hf, by omega⟩

/-! ### witness and negative controls -/

theorem rightIso_witness : ∃ T : Tri, IsRightIso T ∧ ¬ Erdos634.Draft.Wk22Abundant.Abundant T ∧ 1 < sT T :=
  ⟨T0, isRightIso_T0, rightIso_not_abundant T0 isRightIso_T0, (rightIso_not_simple T0 isRightIso_T0).2⟩

/-- control: the next tile of the square (index 37) has a vertex with `x + y > L`, i.e. the inside check is not vacuous. -/
theorem tile37_outside : ¬ ∀ k : Fin 3, le0 ((D 37).vx k + (D 37).vy k - Lq) = true := by decide +kernel

/-- control: 36 of the 37 tiles have area sum different from `L^2`. -/
theorem area36_ne : sumAbs (fun i : Fin 36 => D37 i.castSucc) ≠ Lq * Lq := by decide +kernel

end Erdos634.Draft.Wk74

#print axioms Erdos634.Draft.Wk74.allHyp
#print axioms Erdos634.Draft.Wk74.cover37
#print axioms Erdos634.Draft.Wk74.shape_model1
#print axioms Erdos634.Draft.Wk74.exists_simRD_right0
#print axioms Erdos634.Draft.Wk74.delta1_mem_sSet
#print axioms Erdos634.Draft.Wk74.rightIso_not_simple
#print axioms Erdos634.Draft.Wk74.rightIso_neither
#print axioms Erdos634.Draft.Wk74.rightIso_witness
#print axioms Erdos634.Draft.Wk74.tile37_outside
#print axioms Erdos634.Draft.Wk74.area36_ne
