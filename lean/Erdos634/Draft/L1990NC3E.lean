import Mathlib
import Erdos634.Draft.L1990NC3D
import Erdos634.Draft.LaczFormalDCG19Ear50

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- non-convex part NC3-E: the frontier of a polygon region

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; Combinatorica 10 (1990), Thm 1), Beeson-Zhang.

`frontier_loopRegion_sub_edge`: frontier of `loopRegion P` lies in the edge set (winding number is locally constant off the edges).
`openEdge_not_interior`: a point of an open edge lying on no other edge is not interior to `loopRegion P`
(`wind_jump` and the dichotomy `windP in {0, sigma}` put a winding-zero point on one side).
-/

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4E
open Erdos634.Draft.LaczFormal.WN (windP edgeSetP wind edgeSet sidePt)
local notation "tC" => Erdos634.Draft.LaczFormal.WN.toC
open Filter Topology

namespace Erdos634.Laczkovich.L1990NC3

theorem frontier_loopRegion_sub_edge {n : ℕ} [NeZero n] (P : SimpleLoop n) : frontier (loopRegion P) ⊆ edgeSetP P.v := by
  intro z hz
  by_contra hzE
  have hcl : z ∈ closure {y | y ∉ edgeSetP P.v ∧ windP P.v y ≠ 0} := by
    have := hz.1
    unfold loopRegion at this
    rwa [closure_closure] at this
  have hw := wind_ne_of_closure P.v z hzE hcl
  obtain ⟨ε, hε, hlc⟩ := windP_locConst P.v z hzE
  apply hz.2
  refine mem_interior.mpr ⟨Metric.ball z ε, fun y hy => ?_, Metric.isOpen_ball, Metric.mem_ball_self hε⟩
  obtain ⟨h1, h2⟩ := hlc y (Metric.mem_ball.mp hy)
  exact subset_closure ⟨h1, by rw [h2]; exact hw⟩

theorem not_mem_loopRegion_of_wind_zero {n : ℕ} [NeZero n] (P : SimpleLoop n) {y : Plane} (hy : y ∉ edgeSetP P.v)
    (h0 : windP P.v y = 0) : y ∉ loopRegion P :=
  fun h => wind_ne_of_closure P.v y hy h h0

theorem sidePt_dist (a b : ℂ) (s τ : ℝ) : dist (sidePt a b s τ) (sidePt a b s 0) = |τ| * ‖b - a‖ := by
  rw [dist_eq_norm]
  have : sidePt a b s τ - sidePt a b s 0 = (τ : ℂ) * Complex.I * (b - a) := by
    unfold sidePt; first | (simp; done) | (simp; ring)
  rw [this, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem sidePt_zero (a b : ℂ) (s : ℝ) : sidePt a b s 0 = a + (s : ℂ) * (b - a) := by
  unfold sidePt; simp

theorem openEdge_not_interior {n : ℕ} [NeZero n] (hn : 3 ≤ n) (P : SimpleLoop n) (hinj : Function.Injective P.v)
    (i : Fin n) {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (hother : ∀ j, j ≠ i → P.v i + s • (P.v (i + 1) - P.v i) ∉ segment ℝ (P.v j) (P.v (j + 1))) :
    P.v i + s • (P.v (i + 1) - P.v i) ∉ interior (loopRegion P) := by
  intro hx
  obtain ⟨σ, hσ, hd⟩ := Erdos634.Draft.LaczFormal.WN.simple_wind_dichotomy_plane (simplePolyP_of_loop P) hinj hn
  set p : Fin n → ℂ := fun j => tC (P.v j) with hp
  set x : Plane := P.v i + s • (P.v (i + 1) - P.v i) with hxdef
  have hne : P.v (i + 1) ≠ P.v i := fun h => Erdos634.Draft.LaczFormal.WN.fin_add_one_ne (by omega) i (hinj h)
  have hd0 : p (i + 1) - p i ≠ 0 := by
    intro h
    apply hne
    apply (tC).injective
    have : tC (P.v (i + 1)) = tC (P.v i) := sub_eq_zero.mp h
    exact this
  have hsx : sidePt (p i) (p (i + 1)) s 0 = tC x := by
    rw [sidePt_zero]
    simp [hxdef, hp, Complex.real_smul]
  have hother' : ∀ j, j ≠ i → sidePt (p i) (p (i + 1)) s 0 ∉ segment ℝ (p j) (p (j + 1)) := by
    intro j hj hmem
    rw [hsx] at hmem
    exact hother j hj ((Erdos634.Draft.LaczFormal.WN.mem_segment_toC _ _ _).mpr hmem)
  have hjump := Erdos634.Draft.LaczFormal.WN.wind_jump p i hd0 hs hs1 hother'
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hdpos : 0 < ‖p (i + 1) - p i‖ := norm_pos_iff.mpr hd0
  obtain ⟨t, ⟨hE1, hE2, hE3⟩, ⟨ht0, ht1⟩⟩ := (hjump.and (Ioo_mem_nhdsGT (show (0 : ℝ) < ε / ‖p (i + 1) - p i‖ by positivity))).exists
  have hdistL : ∀ τ : ℝ, |τ| = t → dist ((tC).symm (sidePt (p i) (p (i + 1)) s τ)) x < ε := by
    intro τ hτ
    have h1 : dist ((tC).symm (sidePt (p i) (p (i + 1)) s τ)) x = dist (sidePt (p i) (p (i + 1)) s τ) (tC x) := by
      rw [← LinearIsometryEquiv.dist_map tC]; simp
    rw [h1, ← hsx, sidePt_dist, hτ]
    calc t * ‖p (i + 1) - p i‖ < ε / ‖p (i + 1) - p i‖ * ‖p (i + 1) - p i‖ := mul_lt_mul_of_pos_right ht1 hdpos
      _ = ε := div_mul_cancel₀ _ hdpos.ne'
  have hYR : (tC).symm (sidePt (p i) (p (i + 1)) s t) ∉ edgeSetP P.v := by
    rw [Erdos634.Draft.LaczFormal.WN.mem_edgeSetP_iff, LinearIsometryEquiv.apply_symm_apply]; exact hE1
  have hYL : (tC).symm (sidePt (p i) (p (i + 1)) s (-t)) ∉ edgeSetP P.v := by
    rw [Erdos634.Draft.LaczFormal.WN.mem_edgeSetP_iff, LinearIsometryEquiv.apply_symm_apply]; exact hE2
  have wR : windP P.v ((tC).symm (sidePt (p i) (p (i + 1)) s t)) = wind p (sidePt (p i) (p (i + 1)) s t) := by
    unfold windP; rw [LinearIsometryEquiv.apply_symm_apply]
  have wL : windP P.v ((tC).symm (sidePt (p i) (p (i + 1)) s (-t))) = wind p (sidePt (p i) (p (i + 1)) s (-t)) := by
    unfold windP; rw [LinearIsometryEquiv.apply_symm_apply]
  have key : windP P.v ((tC).symm (sidePt (p i) (p (i + 1)) s (-t))) = 0 ∨
      windP P.v ((tC).symm (sidePt (p i) (p (i + 1)) s t)) = 0 := by
    rcases hd _ hYL with h | h
    · exact Or.inl h
    rcases hd _ hYR with h' | h'
    · exact Or.inr h'
    exfalso
    rw [wR] at h'; rw [wL] at h
    linarith
  rcases key with h | h
  · exact not_mem_loopRegion_of_wind_zero P hYL h (hball (Metric.mem_ball.mpr (hdistL (-t) (by rw [abs_neg, abs_of_pos ht0]))))
  · exact not_mem_loopRegion_of_wind_zero P hYR h (hball (Metric.mem_ball.mpr (hdistL t (abs_of_pos ht0))))

end Erdos634.Laczkovich.L1990NC3
