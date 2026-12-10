import Mathlib
import Erdos634.Draft.Wk42A
import Erdos634.Draft.LaczWrap3Rem23Set
import Erdos634.Draft.LaczWrap2ExtPts
import Erdos634.Draft.LaczComb2VB

/-!
# Wk42B: similarities and the polygon `ConvPoly.carrier` = convex hull of its vertices (2026-11-26)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 20 (i), p. 294, "we may assume that `P` has two rational vertices"; Theorem 2), Beeson-Zhang (corpus machinery reused:
`LaczWrap3Rem23Set.sim_affine`, `LaczWrap2ExtPts.extremePoints_carrier`).

Two leaf facts the printed proof of Theorem 20 (i) uses silently:
1. (similarity normalisation) a similarity `f` of the plane (`IsSim r f`, reflections allowed) preserves every corner angle: `cornerAngle_isSim`, hence the tiles of the transported
   dissection `mapRegionDissection E D` have the same angles: `angleAt_mapTri_sim`.
2. (polygon = hull) the corpus's `ConvPoly.carrier` (half-plane form) equals `convexHull (range v)` (`carrier_eq_hull`), which is the form Theorem 2 (`laczkovich1990_thm2_verbatim`) uses.
   Proof: Krein-Milman for the compact convex carrier, whose extreme points are the vertices (`extremePoints_carrier`); compactness = closed + bounded, boundedness from
   `sum_k slack_k = const > 0` (telescoping) and two independent slacks.
Witnesses: `isSim_simE` (the rotation-homothety `simE` is a similarity: hypothesis of 1 instantiated), `carrier_eq_hull_witness` (triangle (0,0),(1,0),(0,1)).
Negative control: `shear_not_isSim` (the shear `(x, y) -> (x + y, y)` is affine, not a similarity: it is excluded by `IsSim`, and it does change a corner angle, so the hypothesis is not idle).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Thm21
open Erdos634.Laczkovich9z3 (IsSim dist_plane)
open Erdos634.Draft.LaczWrap3Rem23Set (sim_affine sim_extreme sim_inj)
open Erdos634.Draft.LaczWrap2ExtPts

namespace Erdos634.Draft.Wk42B

/-! ### 1. similarities preserve angles -/

theorem cornerAngle_isSim {r : ℝ} {f : Plane → Plane} (hf : IsSim r f) (x y z : Plane) :
    cornerAngle (f x) (f y) (f z) = cornerAngle x y z := by
  obtain ⟨G, hG⟩ := sim_affine hf
  unfold cornerAngle EuclideanGeometry.angle
  have h : ∀ a b : Plane, f a -ᵥ f b = r • (G a -ᵥ G b) := by
    intro a b; rw [hG a, hG b]; simp [vsub_eq_sub, smul_sub]
  rw [h x y, h z y, InnerProductGeometry.angle_smul_smul hf.1.ne']
  have := G.angle_map x y z
  unfold EuclideanGeometry.angle at this
  exact this

theorem angleAt_mapTri_sim {r : ℝ} (E : Plane ≃ᵃ[ℝ] Plane) (hE : IsSim r E) (T : Tri) (k : Fin 3) :
    (Erdos634.DissectionMap.mapTri E T).angleAt k = T.angleAt k := by
  show cornerAngle (E (T.pts (k + 1))) (E (T.pts k)) (E (T.pts (k + 2))) = cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2))
  exact cornerAngle_isSim hE _ _ _

/-- a similarity maps vertices of a polygon to extreme points of the image set -/
theorem sim_extreme_image {r : ℝ} {f : Plane → Plane} (hf : IsSim r f) {M : ℕ} [NeZero M] (P : ConvPoly M) (i : Fin M) :
    f (P.v i) ∈ (f '' P.carrier).extremePoints ℝ :=
  sim_extreme hf rfl (vertex_extreme P P.three_le i)

/-- Witness: the rotation-homothety `simE` is a similarity. -/
theorem isSim_simE (p : Plane) (a b : ℝ) (hab : a ^ 2 + b ^ 2 ≠ 0) :
    IsSim (Real.sqrt (a ^ 2 + b ^ 2)) (Erdos634.Laczkovich.LaczComb2V.simE p a b hab) := by
  have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hab)
  refine ⟨Real.sqrt_pos.mpr hpos, fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Erdos634.Laczkovich.LaczComb2V.simE_sub, Erdos634.Laczkovich.LaczComb2V.simLin_norm]

/-- the shear `(x, y) -> (x + y, y)` -/
noncomputable def shear (x : Plane) : Plane := mkPt (x 0 + x 1) (x 1)

/-- Negative control: the shear is not a similarity (distances `(0,0)-(1,0)` and `(0,0)-(0,1)` are equal before, `1` and `sqrt 2` after). -/
theorem shear_not_isSim (r : ℝ) : ¬ IsSim r shear := by
  rintro ⟨hr, h⟩
  have h1 := h (mkPt 0 0) (mkPt 1 0)
  have h2 := h (mkPt 0 0) (mkPt 0 1)
  rw [dist_plane, dist_plane] at h1 h2
  simp [shear, mkPt_zero, mkPt_one] at h1 h2
  have e1 : r = 1 := by
    have := h1
    norm_num at this
    linarith
  have e2 : Real.sqrt 2 = r := by
    have := h2
    norm_num at this
    linarith
  rw [e1] at e2
  have : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-! ### 2. the polygon is the hull of its vertices -/

section poly
variable {M : ℕ} [NeZero M] (P : ConvPoly M)

theorem carrier_convex : Convex ℝ P.carrier := by
  intro x hx y hy a b ha hb hab k
  have h1 := hx k
  have h2 := hy k
  have e : cross2 (P.v (k + 1) - P.v k) (a • x + b • y - P.v k)
      = a * cross2 (P.v (k + 1) - P.v k) (x - P.v k) + b * cross2 (P.v (k + 1) - P.v k) (y - P.v k) := by
    simp only [cross2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-(-(P.v (k + 1) 0 - P.v k 0) * P.v k 1 + (P.v (k + 1) 1 - P.v k 1) * P.v k 0)) * hab
  rw [e]
  have := mul_nonneg ha h1
  have := mul_nonneg hb h2
  linarith

theorem fk_cont (k : Fin M) : Continuous (fk P k) := by
  unfold fk cross2
  have c0 : Continuous fun x : Plane => x 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have c1 : Continuous fun x : Plane => x 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
  simp only [PiLp.sub_apply]
  fun_prop

theorem carrier_closed : IsClosed P.carrier := by
  have : P.carrier = ⋂ k : Fin M, {x | 0 ≤ fk P k x} := by
    ext x; simp [mem_carrier]
  rw [this]
  exact isClosed_iInter fun k => isClosed_le continuous_const (fk_cont P k)

theorem sum_ee_coord (c : Fin 2) : ∑ k : Fin M, (ee P k) c = 0 := by
  have : ∀ k, (ee P k) c = P.v (k + 1) c - P.v k c := fun k => by simp [ee]
  simp_rw [this]
  rw [Finset.sum_sub_distrib]
  have h : ∑ k : Fin M, P.v (k + 1) c = ∑ k : Fin M, P.v k c :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun k => rfl)
  rw [h, sub_self]

/-- the sum of the slacks does not depend on the point -/
theorem sum_fk_eq (z : Plane) :
    ∑ k : Fin M, fk P k z = - ∑ k : Fin M, ((ee P k) 0 * P.v k 1 - (ee P k) 1 * P.v k 0) := by
  have h : ∀ k, fk P k z = ((ee P k) 0 * z 1 - (ee P k) 1 * z 0) - ((ee P k) 0 * P.v k 1 - (ee P k) 1 * P.v k 0) := by
    intro k; simp only [fk, cross2, PiLp.sub_apply]; ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    sum_ee_coord P 0, sum_ee_coord P 1]
  ring

/-- the common value of the slack sum is positive -/
theorem sum_fk_pos : 0 < ∑ k : Fin M, fk P k (P.v 0) := by
  have h2 := two_ne_zero3 P.three_le
  have h1 := one_ne_zero3 P.three_le
  have hpos : 0 < fk P 1 (P.v 0) := fk_pos P 1 0 (Ne.symm h1) (Ne.symm h2)
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ fk P k (P.v 0) := fun k _ => fk_vertex_nonneg P k 0
  calc 0 < fk P 1 (P.v 0) := hpos
    _ ≤ ∑ k : Fin M, fk P k (P.v 0) := Finset.single_le_sum hnn (Finset.mem_univ _)

theorem bnd_aux (a b c s t A K y : ℝ) (hc : 0 < c) (hA : 0 < A) (hs0 : 0 ≤ s) (hs : s ≤ A) (ht0 : 0 ≤ t)
    (ht : t ≤ A) (hK : |a| + |b| ≤ K) (hy : c * y = b * s - a * t) : |y| ≤ K * A / c := by
  rw [le_div_iff₀ hc]
  have h1 : |b * s - a * t| ≤ |b| * s + |a| * t :=
    (abs_sub _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hs0, abs_of_nonneg ht0])
  have h2 : |y| * c = |c * y| := by rw [abs_mul, abs_of_pos hc]; ring
  rw [← hy] at h1
  nlinarith [abs_nonneg a, abs_nonneg b, mul_le_mul_of_nonneg_left hs (abs_nonneg b),
    mul_le_mul_of_nonneg_left ht (abs_nonneg a)]

set_option maxHeartbeats 1600000 in
theorem carrier_bounded : Bornology.IsBounded P.carrier := by
  have h1 := one_ne_zero3 P.three_le
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ∑ k : Fin M, fk P k (P.v 0) := ⟨_, rfl⟩
  have hApos : 0 < A := by rw [hA]; exact sum_fk_pos P
  have hee0 : ee P 0 = P.v 1 - P.v 0 := by unfold ee; rw [zero_add]
  have hc0 : 0 < cross2 (ee P 0) (ee P 1) := by simpa using c_pos P P.three_le 0
  obtain ⟨a, ha⟩ : ∃ a : Plane, a = ee P 0 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Plane, b = ee P 1 := ⟨_, rfl⟩
  have ha0 : a 0 = P.v 1 0 - P.v 0 0 := by rw [ha, hee0]; rfl
  have ha1 : a 1 = P.v 1 1 - P.v 0 1 := by rw [ha, hee0]; rfl
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = a 0 * b 1 - a 1 * b 0 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef, ha, hb]; exact hc0
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |a 0| + |a 1| + |b 0| + |b 1| := ⟨_, rfl⟩
  have hK0 : 0 ≤ |a 0| := abs_nonneg _
  have hK1 : 0 ≤ |a 1| := abs_nonneg _
  have hK2 : 0 ≤ |b 0| := abs_nonneg _
  have hK3 : 0 ≤ |b 1| := abs_nonneg _
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = K * A / c := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by
    rw [hB]
    have : 0 ≤ K := by rw [hK]; linarith
    positivity
  rw [Metric.isBounded_iff_subset_closedBall (P.v 1)]
  refine ⟨2 * B, fun x hx => ?_⟩
  have hnn : ∀ k ∈ Finset.univ, 0 ≤ fk P k x := fun k _ => hx k
  have hsum : ∑ k : Fin M, fk P k x = A := by rw [hA, sum_fk_eq P x, sum_fk_eq P (P.v 0)]
  have hs : fk P 0 x ≤ A := hsum ▸ Finset.single_le_sum hnn (Finset.mem_univ 0)
  have ht : fk P 1 x ≤ A := hsum ▸ Finset.single_le_sum hnn (Finset.mem_univ 1)
  have hs0 : 0 ≤ fk P 0 x := hx 0
  have ht0 : 0 ≤ fk P 1 x := hx 1
  obtain ⟨y, hy⟩ : ∃ y : Plane, y = x - P.v 1 := ⟨_, rfl⟩
  have hy0' : y 0 = x 0 - P.v 1 0 := by rw [hy]; rfl
  have hy1' : y 1 = x 1 - P.v 1 1 := by rw [hy]; rfl
  have hsy : fk P 0 x = a 0 * y 1 - a 1 * y 0 := by
    have h0 : fk P 0 x = (ee P 0) 0 * (x 1 - P.v 0 1) - (ee P 0) 1 * (x 0 - P.v 0 0) := by
      simp only [fk, cross2, PiLp.sub_apply]
    rw [h0, ← ha, hy0', hy1']
    linear_combination (-(a 0)) * ha1 + (a 1) * ha0
  have hty : fk P 1 x = b 0 * y 1 - b 1 * y 0 := by
    have h0 : fk P 1 x = (ee P 1) 0 * (x 1 - P.v 1 1) - (ee P 1) 1 * (x 0 - P.v 1 0) := by
      simp only [fk, cross2, PiLp.sub_apply]
    rw [h0, ← hb, hy0', hy1']
  have e0 : c * y 0 = b 0 * fk P 0 x - a 0 * fk P 1 x := by
    rw [hsy, hty, hcdef]; ring
  have e1 : c * y 1 = b 1 * fk P 0 x - a 1 * fk P 1 x := by
    rw [hsy, hty, hcdef]; ring
  have bo0 := bnd_aux (a 0) (b 0) c _ _ A K (y 0) hc hApos hs0 hs ht0 ht (by rw [hK]; linarith) e0
  have bo1 := bnd_aux (a 1) (b 1) c _ _ A K (y 1) hc hApos hs0 hs ht0 ht (by rw [hK]; linarith) e1
  rw [← hB] at bo0 bo1
  rw [Metric.mem_closedBall, dist_eq_norm, ← hy]
  have hn := Erdos634.Draft.LaczWrap3Rem23Set.norm_sq_plane y
  have hy0 : y 0 ^ 2 ≤ B ^ 2 := by
    have := abs_le.mp bo0
    exact sq_le_sq' this.1 this.2
  have hy1 : y 1 ^ 2 ≤ B ^ 2 := by
    have := abs_le.mp bo1
    exact sq_le_sq' this.1 this.2
  by_contra hcon
  push_neg at hcon
  have h2 := mul_self_lt_mul_self (by positivity : 0 ≤ 2 * B) hcon
  have h3 : ‖y‖ ^ 2 = ‖y‖ * ‖y‖ := sq _
  have h4 : 0 ≤ B ^ 2 := sq_nonneg B
  linarith

theorem carrier_compact : IsCompact P.carrier :=
  Metric.isCompact_of_isClosed_isBounded (carrier_closed P) (carrier_bounded P)

/-- **A `ConvPoly`'s half-plane carrier is the convex hull of its vertices.** -/
theorem carrier_eq_hull : P.carrier = convexHull ℝ (Set.range P.v) := by
  have hKM := closure_convexHull_extremePoints (carrier_compact P) (carrier_convex P)
  rw [extremePoints_carrier P] at hKM
  have hcl : IsClosed (convexHull ℝ (Set.range P.v)) :=
    ((Set.finite_range _).isCompact_convexHull ℝ).isClosed
  rw [hcl.closure_eq] at hKM
  exact hKM.symm

end poly

/-- Witness for `carrier_eq_hull`: the triangle (0,0), (1,0), (0,1). -/
theorem carrier_eq_hull_witness : P0.carrier = convexHull ℝ (Set.range P0.v) := carrier_eq_hull P0

/-- the image of the carrier under a similarity is the hull of the image vertices -/
theorem image_carrier_hull {M : ℕ} [NeZero M] (P : ConvPoly M) (E : Plane ≃ᵃ[ℝ] Plane) :
    E '' P.carrier = convexHull ℝ (Set.range (fun i => E (P.v i))) := by
  rw [carrier_eq_hull P]
  have := AffineMap.image_convexHull (E.toAffineMap) (Set.range P.v)
  simp only [AffineEquiv.coe_toAffineMap] at this
  rw [this, ← Set.range_comp]
  rfl

#print axioms Erdos634.Draft.Wk42B.cornerAngle_isSim
#print axioms Erdos634.Draft.Wk42B.angleAt_mapTri_sim
#print axioms Erdos634.Draft.Wk42B.sim_extreme_image
#print axioms Erdos634.Draft.Wk42B.isSim_simE
#print axioms Erdos634.Draft.Wk42B.shear_not_isSim
#print axioms Erdos634.Draft.Wk42B.carrier_eq_hull
#print axioms Erdos634.Draft.Wk42B.carrier_eq_hull_witness
#print axioms Erdos634.Draft.Wk42B.image_carrier_hull

end Erdos634.Draft.Wk42B
