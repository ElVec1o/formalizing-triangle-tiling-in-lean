import Mathlib
import Erdos634.CertCoord
import Erdos634.Draft.L1990Thm1G

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 2 (verbatim) -- part VA: exposed points and boundary connectivity

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 2), Beeson-Zhang.
Formalization debt, not progress on the /goal outcomes.

For a finite set `P` of the plane, `Expo P` is the set of points of `P` maximising some nonzero linear functional
`dp d`.  Boundary connectivity (the cyclic order of the vertices of a convex polygon, needed for the ordinate chain of
Theorem 2) is proved through the connectedness of the unit circle:  if `Expo P` is split into two nonempty parts
`W`, `U`, then some direction `d` has a maximiser in `W` and a maximiser in `U` (`conn`), i.e. a supporting line
through a point of each part.  Also: an extreme point of `convexHull P` is exposed (`expo_of_extreme`), and a
supporting line gives a frontier segment (`seg_frontier`).
-/

namespace Erdos634.Laczkovich.LaczComb2V

open Erdos634.Geometry Erdos634.CertCoord

/-- The linear functional `x |-> d . x`. -/
def dp (d x : Plane) : ℝ := d 0 * x 0 + d 1 * x 1

/-- `u` is a maximiser of `dp d` over `P`. -/
def IsMaxAt (P : Set Plane) (d u : Plane) : Prop := u ∈ P ∧ ∀ x ∈ P, dp d x ≤ dp d u

/-- Exposed points: maximisers of some nonzero functional. -/
def Expo (P : Set Plane) : Set Plane := {u | ∃ d : Plane, d ≠ 0 ∧ IsMaxAt P d u}

theorem expo_subset (P : Set Plane) : Expo P ⊆ P := by
  rintro u ⟨d, _, hu, _⟩
  exact hu

theorem dp_smul (c : ℝ) (d x : Plane) : dp (c • d) x = c * dp d x := by
  simp only [dp, PiLp.smul_apply, smul_eq_mul]; ring

theorem dp_comb (d s t : Plane) (a b : ℝ) : dp d (a • s + b • t) = a * dp d s + b * dp d t := by
  simp only [dp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem dp_mkPt (a b : ℝ) (x : Plane) : dp (mkPt a b) x = a * x 0 + b * x 1 := by
  simp [dp]

theorem continuous_dp_left (x : Plane) : Continuous fun d : Plane => dp d x := by
  unfold dp; fun_prop

theorem exists_unit_max {P : Set Plane} {u : Plane} (hu : u ∈ Expo P) :
    ∃ d : Plane, ‖d‖ = 1 ∧ IsMaxAt P d u := by
  obtain ⟨d, hd, huP, hmax⟩ := hu
  refine ⟨(‖d‖⁻¹) • d, norm_smul_inv_norm hd, huP, fun x hx => ?_⟩
  rw [dp_smul, dp_smul]
  have : 0 < ‖d‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hd)
  exact mul_le_mul_of_nonneg_left (hmax x hx) this.le

theorem isClosed_A (P V : Set Plane) (hV : V.Finite) :
    IsClosed {d : Plane | ∃ s ∈ V, ∀ x ∈ P, dp d x ≤ dp d s} := by
  have h1 : {d : Plane | ∃ s ∈ V, ∀ x ∈ P, dp d x ≤ dp d s} =
      ⋃ s ∈ V, {d : Plane | ∀ x ∈ P, dp d x ≤ dp d s} := by
    ext d; simp
  rw [h1]
  refine hV.isClosed_biUnion (fun s _ => ?_)
  have h2 : {d : Plane | ∀ x ∈ P, dp d x ≤ dp d s} = ⋂ x ∈ P, {d : Plane | dp d x ≤ dp d s} := by
    ext d; simp
  rw [h2]
  exact isClosed_biInter (fun x _ => isClosed_le (continuous_dp_left x) (continuous_dp_left s))

theorem rank_plane : 1 < Module.rank ℝ Plane := by
  rw [← Module.finrank_eq_rank]
  simp

/-- **Boundary connectivity.**  If the exposed points of a finite set `P` are split into two nonempty parts `W` and
`Expo P \ W`, then some nonzero direction `d` has a maximiser in each part. -/
theorem conn (P : Set Plane) (hP : P.Finite) (W : Set Plane) (hW : W ⊆ Expo P)
    (hW0 : W.Nonempty) (hU0 : (Expo P \ W).Nonempty) :
    ∃ d : Plane, d ≠ 0 ∧ ∃ s ∈ W, ∃ t ∈ Expo P \ W, IsMaxAt P d s ∧ IsMaxAt P d t := by
  have hEP : Expo P ⊆ P := expo_subset P
  have hWf : W.Finite := hP.subset (hW.trans hEP)
  have hUf : (Expo P \ W).Finite := (hP.subset hEP).diff
  have hPne : P.Nonempty := by
    obtain ⟨s, hs⟩ := hW0
    exact ⟨s, hEP (hW hs)⟩
  have hconn : IsPreconnected (Metric.sphere (0 : Plane) 1) :=
    (isConnected_sphere rank_plane 0 zero_le_one).isPreconnected
  rw [isPreconnected_closed_iff] at hconn
  have hcov : Metric.sphere (0 : Plane) 1 ⊆
      {d : Plane | ∃ s ∈ W, ∀ x ∈ P, dp d x ≤ dp d s} ∪
      {d : Plane | ∃ s ∈ Expo P \ W, ∀ x ∈ P, dp d x ≤ dp d s} := by
    intro d hd
    have hd1 : ‖d‖ = 1 := mem_sphere_zero_iff_norm.mp hd
    have hd0 : d ≠ 0 := by
      intro h; rw [h, norm_zero] at hd1; exact zero_ne_one hd1
    obtain ⟨u, huP, hu⟩ := Set.exists_max_image P (fun x => dp d x) hP hPne
    have huE : u ∈ Expo P := ⟨d, hd0, huP, hu⟩
    by_cases huW : u ∈ W
    · exact Or.inl ⟨u, huW, hu⟩
    · exact Or.inr ⟨u, ⟨huE, huW⟩, hu⟩
  obtain ⟨s0, hs0⟩ := hW0
  obtain ⟨t0, ht0⟩ := hU0
  obtain ⟨d1, hd1n, hd1m⟩ := exists_unit_max (hW hs0)
  obtain ⟨d2, hd2n, hd2m⟩ := exists_unit_max ht0.1
  obtain ⟨d, hdS, hdW, hdU⟩ := hconn _ _ (isClosed_A P W hWf) (isClosed_A P _ hUf) hcov
    ⟨d1, mem_sphere_zero_iff_norm.mpr hd1n, s0, hs0, hd1m.2⟩
    ⟨d2, mem_sphere_zero_iff_norm.mpr hd2n, t0, ht0, hd2m.2⟩
  have hd1' : ‖d‖ = 1 := mem_sphere_zero_iff_norm.mp hdS
  have hd0 : d ≠ 0 := by
    intro h; rw [h, norm_zero] at hd1'; exact zero_ne_one hd1'
  obtain ⟨s, hsW, hs⟩ := hdW
  obtain ⟨t, htU, ht⟩ := hdU
  exact ⟨d, hd0, s, hsW, t, htU, ⟨hEP (hW hsW), hs⟩, ⟨hEP htU.1, ht⟩⟩

theorem exists_vec (f : Plane →L[ℝ] ℝ) :
    ∃ d : Plane, ∀ x : Plane, f x = dp d x := by
  refine ⟨mkPt (f (EuclideanSpace.single 0 1)) (f (EuclideanSpace.single 1 1)), fun x => ?_⟩
  have hx : x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_smul, dp_mkPt]
  simp only [smul_eq_mul]; ring

/-- An extreme point of the hull of a finite set `P` (with another point in `P`) is exposed. -/
theorem expo_of_extreme (P : Set Plane) (hP : P.Finite) (p : Plane)
    (hp : p ∈ (convexHull ℝ P).extremePoints ℝ) (hne : ∃ x ∈ P, x ≠ p) : p ∈ Expo P := by
  have hpP : p ∈ P := extremePoints_convexHull_subset hp
  have hdiff := (convex_convexHull ℝ P).mem_extremePoints_iff_convex_diff.mp hp
  have hsub : convexHull ℝ (P \ {p}) ⊆ convexHull ℝ P \ {p} := by
    apply convexHull_min _ hdiff.2
    intro x hx
    exact ⟨subset_convexHull ℝ P hx.1, hx.2⟩
  have hpC : p ∉ convexHull ℝ (P \ {p}) := fun h => (hsub h).2 rfl
  obtain ⟨f, u, hf, hfp⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((hP.diff).isClosed_convexHull ℝ) hpC
  obtain ⟨d, hd⟩ := exists_vec f
  obtain ⟨x0, hx0P, hx0p⟩ := hne
  have hx0C : x0 ∈ convexHull ℝ (P \ {p}) := subset_convexHull ℝ _ ⟨hx0P, hx0p⟩
  have hlt : f x0 < f p := lt_trans (hf x0 hx0C) hfp
  refine ⟨d, ?_, hpP, fun x hx => ?_⟩
  · intro h0
    have : f x0 = f p := by rw [hd, hd]; simp [h0, dp]
    linarith
  · rw [← hd, ← hd]
    by_cases hxp : x = p
    · rw [hxp]
    · have := hf x (subset_convexHull ℝ _ ⟨hx, hxp⟩)
      linarith

theorem rot90_ne_zero {d : Plane} (hd : d ≠ 0) : Erdos634.Laczkovich.L1990T1E.rot90 d ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp at h0 h1
  exact hd (by ext i; fin_cases i <;> simp [h0, h1])

/-- **A supporting line through two points gives a frontier segment.** -/
theorem seg_frontier (S : Set Plane) (hS : IsClosed S) (hc : Convex ℝ S) (d : Plane) (hd : d ≠ 0)
    (s t : Plane) (hs : s ∈ S) (ht : t ∈ S) (hmax : ∀ x ∈ S, dp d x ≤ dp d s) (hst : dp d t = dp d s) :
    segment ℝ s t ⊆ frontier S := by
  intro z hz
  have hzS : z ∈ S := hc.segment_subset hs ht hz
  refine ⟨subset_closure hzS, ?_⟩
  have hw := rot90_ne_zero hd
  have hcr : ∀ x : Plane, cross (Erdos634.Laczkovich.L1990T1E.rot90 d) (x - s) = dp d s - dp d x := by
    intro x
    simp only [cross, PiLp.sub_apply, Erdos634.Laczkovich.L1990T1E.rot90_zero,
      Erdos634.Laczkovich.L1990T1E.rot90_one, dp]
    ring
  refine Erdos634.Laczkovich.L1990T1E.not_mem_interior_of_cross S _ s hw
    (fun x hx => by rw [hcr]; linarith [hmax x hx]) z ?_
  rw [hcr]
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  rw [dp_comb]
  have : a * dp d s + b * dp d t = dp d s := by rw [hst, ← add_mul, hab, one_mul]
  linarith

end Erdos634.Laczkovich.LaczComb2V

#print axioms Erdos634.Laczkovich.LaczComb2V.conn
#print axioms Erdos634.Laczkovich.LaczComb2V.expo_of_extreme
#print axioms Erdos634.Laczkovich.LaczComb2V.seg_frontier
