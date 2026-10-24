import Erdos634.Draft.LaczFormalThm21Def
import Erdos634.CertCoord

/-!
# Similarity of convex polygons; a polygon is determined up to similarity by its side ratios and its angles

NOTE, UNAUDITED.  Credit: Laczkovich (Discrete Comput. Geom. 48 (2012), proof of Thm 2.2 uses "the polygon is determined by sides and angles"), Beeson, Beeson-Zhang.
Formalization debt, not /goal progress.

`SimSet A B`: `B` is the image of `A` under a distance-scaling map of ratio `r > 0` (a similarity of the plane).
`rebuild`: two strictly convex polygons (`ConvPoly M`, same vertex count `M`, counterclockwise) with the same side ratios `side_i / side_0`
and the same interior angles are similar, by an orientation-preserving similarity mapping vertex `i` to vertex `i`.
Proof: along the edges, the next edge vector is determined by the previous one, the inner product (= the angle), the left-turn sign (cross product > 0)
and the length (`step_alg`).
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Thm21 Erdos634.CertCoord

namespace Erdos634.Laczkovich9z3

/-- the planar map `x ↦ (c x₀ - s x₁ + t₀, s x₀ + c x₁ + t₁)` (orientation preserving, ratio `√(c²+s²)`). -/
noncomputable def simMap (c s t0 t1 : ℝ) (x : Plane) : Plane := mkPt (c * x 0 - s * x 1 + t0) (s * x 0 + c * x 1 + t1)

@[simp] theorem simMap_0 (c s t0 t1 : ℝ) (x : Plane) : simMap c s t0 t1 x 0 = c * x 0 - s * x 1 + t0 := by simp [simMap]
@[simp] theorem simMap_1 (c s t0 t1 : ℝ) (x : Plane) : simMap c s t0 t1 x 1 = s * x 0 + c * x 1 + t1 := by simp [simMap]

/-- `f` scales all distances by `r > 0` (a similarity of the plane). -/
def IsSim (r : ℝ) (f : Plane → Plane) : Prop := 0 < r ∧ ∀ x y, dist (f x) (f y) = r * dist x y

/-- `B` is the image of `A` under a similarity of the plane. -/
def SimSet (A B : Set Plane) : Prop := ∃ r f, IsSim r f ∧ f '' A = B

theorem dist_plane (x y : Plane) : dist x y = Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem simMap_isSim {c s : ℝ} (h : 0 < c ^ 2 + s ^ 2) (t0 t1 : ℝ) : IsSim (Real.sqrt (c ^ 2 + s ^ 2)) (simMap c s t0 t1) := by
  refine ⟨Real.sqrt_pos.mpr h, fun x y => ?_⟩
  rw [dist_plane, dist_plane, ← Real.sqrt_mul h.le]
  congr 1
  simp only [simMap_0, simMap_1]; ring

theorem cross_simMap (c s t0 t1 : ℝ) (u v x w : Plane) :
    cross2 (simMap c s t0 t1 u - simMap c s t0 t1 v) (simMap c s t0 t1 x - simMap c s t0 t1 w) =
      (c ^ 2 + s ^ 2) * cross2 (u - v) (x - w) := by
  simp only [cross2, PiLp.sub_apply, simMap_0, simMap_1]; ring

theorem simMap_surj {c s : ℝ} (h : 0 < c ^ 2 + s ^ 2) (t0 t1 : ℝ) : Function.Surjective (simMap c s t0 t1) := by
  intro y
  refine ⟨mkPt ((c * (y 0 - t0) + s * (y 1 - t1)) / (c ^ 2 + s ^ 2)) ((-s * (y 0 - t0) + c * (y 1 - t1)) / (c ^ 2 + s ^ 2)), ?_⟩
  have hne : c ^ 2 + s ^ 2 ≠ 0 := h.ne'
  ext j; fin_cases j
  · simp [simMap, mkPt]; field_simp; ring
  · simp [simMap, mkPt]; field_simp; ring

theorem sim_carrier {M : ℕ} [NeZero M] (P Q : ConvPoly M) {c s t0 t1 : ℝ} (h : 0 < c ^ 2 + s ^ 2)
    (hv : ∀ j, simMap c s t0 t1 (P.v j) = Q.v j) (x : Plane) : simMap c s t0 t1 x ∈ Q.carrier ↔ x ∈ P.carrier := by
  unfold ConvPoly.carrier
  simp only [Set.mem_setOf_eq]
  refine forall_congr' (fun i => ?_)
  rw [← hv (i + 1), ← hv i, cross_simMap]
  exact mul_nonneg_iff_of_pos_left h

theorem sim_image {M : ℕ} [NeZero M] (P Q : ConvPoly M) {c s t0 t1 : ℝ} (h : 0 < c ^ 2 + s ^ 2)
    (hv : ∀ j, simMap c s t0 t1 (P.v j) = Q.v j) : (simMap c s t0 t1) '' P.carrier = Q.carrier := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact (sim_carrier P Q h hv x).mpr hx
  · intro hy
    obtain ⟨x, rfl⟩ := simMap_surj h t0 t1 y
    exact ⟨x, (sim_carrier P Q h hv x).mp hy, rfl⟩

/-! ### the 2D step lemma -/

theorem sq_pos_of_cross {a0 a1 b0 b1 : ℝ} (h : 0 < a0 * b1 - a1 * b0) : 0 < a0 ^ 2 + a1 ^ 2 := by
  by_contra hle
  have h0 : a0 ^ 2 = 0 := by linarith [sq_nonneg a0, sq_nonneg a1, not_lt.mp hle]
  have h1 : a1 ^ 2 = 0 := by linarith [sq_nonneg a0, sq_nonneg a1, not_lt.mp hle]
  have h0' : a0 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h0
  have h1' : a1 = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h1
  rw [h0', h1'] at h; simp at h

theorem sq_add_eq_zero' {x y : ℝ} (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have h0 : x ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
  have h1 : y ^ 2 = 0 := by linarith [sq_nonneg x, sq_nonneg y]
  exact ⟨pow_eq_zero_iff (two_ne_zero) |>.mp h0, pow_eq_zero_iff (two_ne_zero) |>.mp h1⟩

theorem step_alg {a0 a1 b0 b1 a0' a1' b0' b1' c s : ℝ}
    (hDpos : 0 < c ^ 2 + s ^ 2)
    (hA0 : c * a0 - s * a1 = a0') (hA1 : s * a0 + c * a1 = a1')
    (hn : b0' ^ 2 + b1' ^ 2 = (c ^ 2 + s ^ 2) * (b0 ^ 2 + b1 ^ 2))
    (hin : a0' * b0' + a1' * b1' = (c ^ 2 + s ^ 2) * (a0 * b0 + a1 * b1))
    (hcr : 0 < a0 * b1 - a1 * b0) (hcr' : 0 < a0' * b1' - a1' * b0') :
    c * b0 - s * b1 = b0' ∧ s * b0 + c * b1 = b1' := by
  have hna : a0' ^ 2 + a1' ^ 2 = (c ^ 2 + s ^ 2) * (a0 ^ 2 + a1 ^ 2) := by
    rw [← hA0, ← hA1]; ring
  have hcrL : a0' * (s * b0 + c * b1) - a1' * (c * b0 - s * b1) = (c ^ 2 + s ^ 2) * (a0 * b1 - a1 * b0) := by
    rw [← hA0, ← hA1]; ring
  have hinL : a0' * (c * b0 - s * b1) + a1' * (s * b0 + c * b1) = (c ^ 2 + s ^ 2) * (a0 * b0 + a1 * b1) := by
    rw [← hA0, ← hA1]; ring
  have lag : (a0' * b1' - a1' * b0') ^ 2 = (a0' ^ 2 + a1' ^ 2) * (b0' ^ 2 + b1' ^ 2) - (a0' * b0' + a1' * b1') ^ 2 := by ring
  have lag2 : (a0 * b1 - a1 * b0) ^ 2 = (a0 ^ 2 + a1 ^ 2) * (b0 ^ 2 + b1 ^ 2) - (a0 * b0 + a1 * b1) ^ 2 := by ring
  have hcr2 : (a0' * b1' - a1' * b0') ^ 2 = ((c ^ 2 + s ^ 2) * (a0 * b1 - a1 * b0)) ^ 2 := by
    rw [lag, hna, hn, hin]; ring
  have hp : 0 < (c ^ 2 + s ^ 2) * (a0 * b1 - a1 * b0) := mul_pos hDpos hcr
  have hcrEq : a0' * b1' - a1' * b0' = (c ^ 2 + s ^ 2) * (a0 * b1 - a1 * b0) := by
    have : (a0' * b1' - a1' * b0' - (c ^ 2 + s ^ 2) * (a0 * b1 - a1 * b0)) *
        (a0' * b1' - a1' * b0' + (c ^ 2 + s ^ 2) * (a0 * b1 - a1 * b0)) = 0 := by linear_combination hcr2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hdin : a0' * (b0' - (c * b0 - s * b1)) + a1' * (b1' - (s * b0 + c * b1)) = 0 := by linarith
  have hdcr : a0' * (b1' - (s * b0 + c * b1)) - a1' * (b0' - (c * b0 - s * b1)) = 0 := by linarith
  have hnorm : (a0' ^ 2 + a1' ^ 2) * ((b0' - (c * b0 - s * b1)) ^ 2 + (b1' - (s * b0 + c * b1)) ^ 2) = 0 := by
    have e : (a0' ^ 2 + a1' ^ 2) * ((b0' - (c * b0 - s * b1)) ^ 2 + (b1' - (s * b0 + c * b1)) ^ 2) =
        (a0' * (b0' - (c * b0 - s * b1)) + a1' * (b1' - (s * b0 + c * b1))) ^ 2 +
        (a0' * (b1' - (s * b0 + c * b1)) - a1' * (b0' - (c * b0 - s * b1))) ^ 2 := by ring
    rw [e, hdin, hdcr]; ring
  have hApos : 0 < a0 ^ 2 + a1 ^ 2 := sq_pos_of_cross hcr
  have hA'pos : 0 < a0' ^ 2 + a1' ^ 2 := by rw [hna]; exact mul_pos hDpos hApos
  have hd : (b0' - (c * b0 - s * b1)) ^ 2 + (b1' - (s * b0 + c * b1)) ^ 2 = 0 := by
    rcases mul_eq_zero.mp hnorm with h | h
    · exact absurd h hA'pos.ne'
    · exact h
  obtain ⟨hd0, hd1⟩ := sq_add_eq_zero' hd
  exact ⟨by linarith, by linarith⟩

/-! ### polygon facts -/

section poly
variable {M : ℕ} [NeZero M]

/-- coordinates of the edge vector `v_{i+1} - v_i`. -/
def E0 (P : ConvPoly M) (i : Fin M) : ℝ := P.v (i + 1) 0 - P.v i 0
def E1 (P : ConvPoly M) (i : Fin M) : ℝ := P.v (i + 1) 1 - P.v i 1

theorem fin3 (h3 : 3 ≤ M) (i : Fin M) : i + 1 + 1 ≠ i ∧ i + 1 + 1 ≠ i + 1 := by
  have h1v : ((1 : Fin M) : ℕ) = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  constructor
  · intro h
    have h' := congrArg Fin.val h
    rw [Fin.val_add, Fin.val_add, h1v] at h'
    have hi := i.isLt
    rcases Nat.lt_or_ge (i.val + 1) M with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt] at h'
      rcases Nat.lt_or_ge (i.val + 1 + 1) M with hlt2 | hge2
      · rw [Nat.mod_eq_of_lt hlt2] at h'; omega
      · have e : i.val + 1 + 1 = M := by omega
        rw [e, Nat.mod_self] at h'; omega
    · have e : i.val + 1 = M := by omega
      rw [e, Nat.mod_self] at h'
      rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < M)] at h'; omega
  · intro h
    have h' := add_left_cancel (a := i + 1) (b := (1 : Fin M)) (c := 0) (by rw [add_zero]; exact h)
    have := congrArg Fin.val h'
    rw [h1v] at this
    simp at this

theorem cross_pos (P : ConvPoly M) (i : Fin M) : 0 < E0 P i * E1 P (i + 1) - E1 P i * E0 P (i + 1) := by
  obtain ⟨h1, h2⟩ := fin3 P.three_le i
  have h := P.left i (i + 1 + 1) h1 h2
  simp only [cross2, PiLp.sub_apply] at h
  unfold E0 E1
  calc (0 : ℝ) < _ := h
    _ = _ := by ring

theorem side_sq (P : ConvPoly M) (i : Fin M) : P.side i ^ 2 = E0 P i ^ 2 + E1 P i ^ 2 := by
  unfold ConvPoly.side
  rw [dist_plane, Real.sq_sqrt (by positivity)]
  unfold E0 E1; ring

theorem side_pos (P : ConvPoly M) (i : Fin M) : 0 < P.side i := by
  have hnn : 0 ≤ P.side i := dist_nonneg
  rcases hnn.lt_or_eq with h | h
  · exact h
  · exfalso
    have hs := side_sq P i
    rw [← h] at hs
    have h0 : E0 P i = 0 := by nlinarith [sq_nonneg (E0 P i), sq_nonneg (E1 P i)]
    have h1 : E1 P i = 0 := by nlinarith [sq_nonneg (E0 P i), sq_nonneg (E1 P i)]
    have := cross_pos P i
    rw [h0, h1] at this; simp at this

theorem cos_corner (P : ConvPoly M) (i : Fin M) :
    Real.cos (P.angle (i + 1)) * (P.side i * P.side (i + 1)) = -(E0 P i * E0 P (i + 1) + E1 P i * E1 P (i + 1)) := by
  have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (P.v i -ᵥ P.v (i + 1)) (P.v (i + 1 + 1) -ᵥ P.v (i + 1))
  have n1 : ‖P.v i -ᵥ P.v (i + 1)‖ = P.side i := by
    rw [vsub_eq_sub, ← dist_eq_norm]; rfl
  have n2 : ‖P.v (i + 1 + 1) -ᵥ P.v (i + 1)‖ = P.side (i + 1) := by
    rw [vsub_eq_sub, ← dist_eq_norm, dist_comm]; rfl
  rw [n1, n2] at h
  have ha : P.angle (i + 1) = InnerProductGeometry.angle (P.v i -ᵥ P.v (i + 1)) (P.v (i + 1 + 1) -ᵥ P.v (i + 1)) := by
    unfold ConvPoly.angle cornerAngle EuclideanGeometry.angle
    rw [add_sub_cancel_right]
  rw [ha, h, inner_plane]
  simp only [vsub_eq_sub, PiLp.sub_apply]
  unfold E0 E1; ring

theorem fin_succ_eq (h3 : 3 ≤ M) (k : ℕ) (h : k + 1 < M) : (⟨k + 1, h⟩ : Fin M) = ⟨k, by omega⟩ + 1 := by
  apply Fin.ext
  have h1v : ((1 : Fin M) : ℕ) = 1 := by
    rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  rw [Fin.val_add, h1v]
  simp only
  rw [Nat.mod_eq_of_lt h]

theorem fin_ind (h3 : 3 ≤ M) (p : Fin M → Prop) (h0 : p 0) (hs : ∀ j, p j → p (j + 1)) : ∀ j, p j := by
  have key : ∀ k, ∀ h : k < M, p ⟨k, h⟩ := by
    intro k
    induction k with
    | zero => intro h; exact h0
    | succ k ih =>
      intro h
      rw [fin_succ_eq h3 k h]
      exact hs _ (ih (by omega))
  intro j; exact key j.val j.isLt

/-- one step along the boundary. -/
theorem step_geom (P Q : ConvPoly M) (hang : ∀ i, P.angle i = Q.angle i) {c s : ℝ} (ρ : ℝ)
    (hQ : ∀ k, Q.side k = P.side k * ρ) (hρ : ρ ^ 2 = c ^ 2 + s ^ 2) (hDpos : 0 < c ^ 2 + s ^ 2) (j : Fin M)
    (h0 : c * E0 P j - s * E1 P j = E0 Q j) (h1 : s * E0 P j + c * E1 P j = E1 Q j) :
    c * E0 P (j + 1) - s * E1 P (j + 1) = E0 Q (j + 1) ∧ s * E0 P (j + 1) + c * E1 P (j + 1) = E1 Q (j + 1) := by
  refine step_alg (a0 := E0 P j) (a1 := E1 P j) (b0 := E0 P (j + 1)) (b1 := E1 P (j + 1)) hDpos h0 h1 ?_ ?_
    (cross_pos P j) (cross_pos Q j)
  · have a := side_sq Q (j + 1)
    have b := side_sq P (j + 1)
    rw [← a, hQ, mul_pow, hρ, b]; ring
  · have e1 := cos_corner P j
    have e2 := cos_corner Q j
    rw [← hang] at e2
    rw [hQ, hQ] at e2
    have : (E0 Q j * E0 Q (j + 1) + E1 Q j * E1 Q (j + 1)) = ρ ^ 2 * (E0 P j * E0 P (j + 1) + E1 P j * E1 P (j + 1)) := by
      linear_combination e2 - ρ ^ 2 * e1
    rw [this, hρ]

end poly

section rebuild
variable {M : ℕ} [NeZero M]

/-- **A strictly convex polygon is determined up to similarity by its side ratios and its angles.** -/
theorem rebuild (P Q : ConvPoly M) (hrat : ∀ i, P.side i * Q.side 0 = Q.side i * P.side 0)
    (hang : ∀ i, P.angle i = Q.angle i) : SimSet P.carrier Q.carrier := by
  have h3 := P.three_le
  have hP0 : 0 < P.side 0 := side_pos P 0
  have hQ0 : 0 < Q.side 0 := side_pos Q 0
  have hAeq : E0 P 0 ^ 2 + E1 P 0 ^ 2 = P.side 0 ^ 2 := (side_sq P 0).symm
  have hApos : 0 < E0 P 0 ^ 2 + E1 P 0 ^ 2 := by rw [hAeq]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (E0 Q 0 * E0 P 0 + E1 Q 0 * E1 P 0) / (E0 P 0 ^ 2 + E1 P 0 ^ 2) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (E1 Q 0 * E0 P 0 - E0 Q 0 * E1 P 0) / (E0 P 0 ^ 2 + E1 P 0 ^ 2) := ⟨_, rfl⟩
  have hne : E0 P 0 ^ 2 + E1 P 0 ^ 2 ≠ 0 := hApos.ne'
  have hA0 : c * E0 P 0 - s * E1 P 0 = E0 Q 0 := by rw [hc, hs]; field_simp; ring
  have hA1 : s * E0 P 0 + c * E1 P 0 = E1 Q 0 := by rw [hc, hs]; field_simp; ring
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = Q.side 0 / P.side 0 := ⟨_, rfl⟩
  have hQ : ∀ k, Q.side k = P.side k * ρ := by
    intro k; rw [hρdef]; have := hrat k; field_simp; linarith
  have hρ : ρ ^ 2 = c ^ 2 + s ^ 2 := by
    have e : c ^ 2 + s ^ 2 = (E0 Q 0 ^ 2 + E1 Q 0 ^ 2) / (E0 P 0 ^ 2 + E1 P 0 ^ 2) := by
      rw [hc, hs]; field_simp; ring
    rw [e, ← side_sq Q 0, hAeq, hρdef, div_pow]
  have hρpos : 0 < ρ := by rw [hρdef]; positivity
  have hDpos : 0 < c ^ 2 + s ^ 2 := by rw [← hρ]; positivity
  have hE : ∀ j : Fin M, c * E0 P j - s * E1 P j = E0 Q j ∧ s * E0 P j + c * E1 P j = E1 Q j := by
    refine fin_ind h3 (fun j => c * E0 P j - s * E1 P j = E0 Q j ∧ s * E0 P j + c * E1 P j = E1 Q j) ⟨hA0, hA1⟩ ?_
    intro j hj
    exact step_geom P Q hang ρ hQ hρ hDpos j hj.1 hj.2
  have hv : ∀ j, simMap c s (Q.v 0 0 - (c * P.v 0 0 - s * P.v 0 1)) (Q.v 0 1 - (s * P.v 0 0 + c * P.v 0 1)) (P.v j) = Q.v j := by
    refine fin_ind h3 _ ?_ ?_
    · ext k; fin_cases k
      · simp [simMap_0]
      · simp [simMap_1]
    · intro j hj
      have h0 := congrArg (fun x : Plane => x 0) hj
      have h1 := congrArg (fun x : Plane => x 1) hj
      simp only [simMap_0, simMap_1] at h0 h1
      have e := hE j
      unfold E0 E1 at e
      have c0 : simMap c s (Q.v 0 0 - (c * P.v 0 0 - s * P.v 0 1)) (Q.v 0 1 - (s * P.v 0 0 + c * P.v 0 1)) (P.v (j + 1)) 0 = Q.v (j + 1) 0 := by
        rw [simMap_0]; linarith [e.1, h0]
      have c1 : simMap c s (Q.v 0 0 - (c * P.v 0 0 - s * P.v 0 1)) (Q.v 0 1 - (s * P.v 0 0 + c * P.v 0 1)) (P.v (j + 1)) 1 = Q.v (j + 1) 1 := by
        rw [simMap_1]; linarith [e.2, h1]
      ext k; fin_cases k
      · exact c0
      · exact c1
  exact ⟨_, _, simMap_isSim hDpos _ _, sim_image P Q hDpos hv⟩

end rebuild

end Erdos634.Laczkovich9z3

#print axioms Erdos634.Laczkovich9z3.rebuild
