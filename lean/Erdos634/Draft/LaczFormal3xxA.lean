import Mathlib
import Erdos634.Draft.LaczFormal1990Z3
import Erdos634.Draft.LaczFormal2B6L
import Erdos634.Draft.LaczFormal2B7G
import Erdos634.Draft.LaczFormal23V
import Erdos634.TriLawSin

/-!
# DCG 48 (2012), Theorem 3.6 and Corollary 3.7 (the "only if" directions), as printed

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Theorem 3.6, Corollary 3.7, Lemmas 3.8, 3.9; Combinatorica 10 (1990), Theorem 23),
Beeson-Zhang.

Printed (p.340-341): "Theorem 3.6.  If the congruent copies of a triangle T tile a rectangle, then T is a right triangle, and the ratio of the sides of the
rectangle is a rational multiple of the ratio of the perpendicular sides of T.  Therefore a rectangle A can be tiled with congruent triangles of angles
alpha, beta, gamma iff a permutation of (alpha, beta, gamma) satisfies: gamma = pi/2 and sin alpha / sin beta is a rational multiple of the ratio of the
sides of A."  "Corollary 3.7.  The square can be tiled with congruent triangles of angles alpha, beta, gamma iff a permutation satisfies: gamma = pi/2 and
sin alpha / sin beta is rational."

Formal statement (`thm36_only_if`): a `CongruentRegionDissection` (any `N`, tiles congruent to the model by isometries incl. reflections, any vertex order)
of a rectangle `pgramSet O u w` has a model vertex `j` with angle `pi/2`, and for the other two vertices `i, k` the ratio `sin(angle i)/sin(angle k)` is a
rational multiple of `|w|/|u|` or of `|u|/|w|` (`LegRat`; "the ratio of the sides of A" is unordered, and swapping `i,k` inverts the ratio).
`cor37_only_if`: the same for a square (`|u| = |w|`), where the conclusion is `sin(angle i)/sin(angle k) ∈ Q`.

Differences from the print (all deliberate): (1) "the ratio of the perpendicular sides of T" = `sideOpp i / sideOpp k` = `sin α_i / sin α_k` (law of sines,
`TriLawSin`); the print states the iff in sines, we state the rational multiple in sines; (2) the rectangle is an arbitrary `pgramSet O u w` with `u ⊥ w`;
(3) the CONVERSE ("if") direction of the iff is NOT formalized here (it needs an `m x n` grid of tiles as a `CongruentRegionDissection`; only the base instances
`witness_*` below exist); (4) the last sentence of Cor 3.7 ("commensurable perpendicular sides") is the same statement with `sideOpp` (`cor37_only_if_legs`).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.TilePlacement Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.Laczkovich.L2B7A

namespace Erdos634.Laczkovich.L3xxA

/-- law of sines, any two vertices. -/
theorem law_gen (T : Tri) (i k : Fin 3) :
    Real.sin (angleAt T k) * sideOpp T i = Real.sin (angleAt T i) * sideOpp T k := by
  have h0 : Real.sin (angleAt T 1) * sideOpp T 0 = Real.sin (angleAt T 0) * sideOpp T 1 :=
    Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 0
  have h1 : Real.sin (angleAt T 2) * sideOpp T 1 = Real.sin (angleAt T 1) * sideOpp T 2 :=
    Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 1
  have h2 : Real.sin (angleAt T 0) * sideOpp T 2 = Real.sin (angleAt T 2) * sideOpp T 0 :=
    Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 2
  fin_cases i <;> fin_cases k <;> simp <;> linarith

/-- at a right angle `j`, the sine of the other angles is positive and the ratio of sines is the ratio of opposite sides. -/
theorem sin_ratio_eq (T : Tri) (i k j : Fin 3) (hj : angleAt T j = Real.pi / 2) (hij : i ≠ j) (hkj : k ≠ j) :
    Real.sin (angleAt T i) / Real.sin (angleAt T k) = sideOpp T i / sideOpp T k := by
  have pi' : ∀ m, m ≠ j → 0 < Real.sin (angleAt T m) := by
    intro m hm
    have h := law_gen T m j
    rw [hj, Real.sin_pi_div_two, one_mul] at h
    have hp := sideOpp_pos' T m
    have hq := sideOpp_pos' T j
    by_contra hneg
    have : Real.sin (angleAt T m) * sideOpp T j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) hq.le
    linarith
  have hi := pi' i hij
  have hk := pi' k hkj
  have hsi := sideOpp_pos' T i
  have hsk := sideOpp_pos' T k
  have h := law_gen T i k
  rw [div_eq_div_iff hk.ne' hsk.ne']
  linarith

/-- **DCG48 Theorem 3.6, "only if" part, as printed.** -/
theorem thm36_only_if {N : ℕ} (C : CongruentRegionDissection N) (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0)
    (hperp : u 0 * w 0 + u 1 * w 1 = 0) (hreg : C.region = pgramSet O u w) :
    ∃ j : Fin 3, angleAt C.model j = Real.pi / 2 ∧
      ∀ i k : Fin 3, i ≠ j → k ≠ j → i ≠ k →
        LegRat (Real.sin (angleAt C.model i) / Real.sin (angleAt C.model k)) (‖w‖ / ‖u‖) := by
  have hright : ∃ j, angleAt C.model j = Real.pi / 2 := by
    rcases Erdos634.Laczkovich.L23V.thm23_congruent C O u w hu hw hperp hreg with h | ⟨σ, hσ⟩
    · exact h
    · exfalso
      unfold Erdos634.Laczkovich.L23V.T4pi at hσ
      rcases hσ with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
      · exact Erdos634.Laczkovich.L1990Z3.lem39_no_rectangle C O u w hu hw hperp hreg σ (Or.inr (Or.inr ⟨a, b, c⟩))
      · exact Erdos634.Laczkovich.L1990Z3.lem39_no_rectangle C O u w hu hw hperp hreg σ (Or.inl ⟨a, b, c⟩)
      · exact Erdos634.Laczkovich.L2B6L.no_rect_pi6_pi6_2pi3_pgram C O u w hu hw hperp hreg σ ⟨a, b, c⟩
      · exact Erdos634.Laczkovich.L1990Z3.lem39_no_rectangle C O u w hu hw hperp hreg σ (Or.inr (Or.inl ⟨a, b, c⟩))
  obtain ⟨j, hj⟩ := hright
  refine ⟨j, hj, fun i k hij hkj hik => ?_⟩
  have := Erdos634.Laczkovich.L2B7F.lemma38 C O u w hu hw hperp hreg i k j hik hij hkj hj
  rwa [sin_ratio_eq C.model i k j hj hij hkj]

/-- **DCG48 Corollary 3.7, "only if" part, as printed** (square: `|u| = |w|`). -/
theorem cor37_only_if {N : ℕ} (C : CongruentRegionDissection N) (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0)
    (hperp : u 0 * w 0 + u 1 * w 1 = 0) (hsq : ‖u‖ = ‖w‖) (hreg : C.region = pgramSet O u w) :
    ∃ j : Fin 3, angleAt C.model j = Real.pi / 2 ∧
      ∀ i k : Fin 3, i ≠ j → k ≠ j → i ≠ k →
        ∃ q : ℚ, Real.sin (angleAt C.model i) / Real.sin (angleAt C.model k) = q := by
  obtain ⟨j, hj, h⟩ := thm36_only_if C O u w hu hw hperp hreg
  refine ⟨j, hj, fun i k hij hkj hik => ?_⟩
  have hn : ‖w‖ / ‖u‖ = 1 := by rw [hsq]; exact div_self (norm_ne_zero_iff.mpr hw)
  obtain ⟨q, hq | hq⟩ := h i k hij hkj hik <;> rw [hn] at hq <;> [exact ⟨q, by simpa using hq⟩; exact ⟨q, by simpa using hq⟩]

/-- **Cor 3.7, last sentence:** the perpendicular sides are commensurable. -/
theorem cor37_only_if_legs {N : ℕ} (C : CongruentRegionDissection N) (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0)
    (hperp : u 0 * w 0 + u 1 * w 1 = 0) (hsq : ‖u‖ = ‖w‖) (hreg : C.region = pgramSet O u w) :
    ∃ j : Fin 3, angleAt C.model j = Real.pi / 2 ∧
      ∀ i k : Fin 3, i ≠ j → k ≠ j → i ≠ k → ∃ q : ℚ, sideOpp C.model i / sideOpp C.model k = q := by
  obtain ⟨j, hj, h⟩ := cor37_only_if C O u w hu hw hperp hsq hreg
  exact ⟨j, hj, fun i k hij hkj hik => by
    obtain ⟨q, hq⟩ := h i k hij hkj hik
    exact ⟨q, by rw [← sin_ratio_eq C.model i k j hj hij hkj]; exact hq⟩⟩

/-! ### Witnesses (non-vacuity): hypotheses satisfiable, conclusion realised -/

/-- unit square, two right isosceles triangles: all hypotheses of `thm36_only_if`/`cor37_only_if` (incl. `|u|=|w|`) hold. -/
theorem witness_square_hyps :
    ∃ (C : CongruentRegionDissection 2) (O u w : Plane), u ≠ 0 ∧ w ≠ 0 ∧ u 0 * w 0 + u 1 * w 1 = 0 ∧ ‖u‖ = ‖w‖ ∧
      C.region = pgramSet O u w ∧ angleAt C.model 1 = Real.pi / 2 := by
  obtain ⟨C, hreg, h1, h0⟩ := Erdos634.Laczkovich.L2B6N.witness_square
  have hu : mkPt 1 0 ≠ 0 := by
    intro h
    have := congrArg (fun x : Plane => x 0) h
    simp at this
  have hw : mkPt 0 1 ≠ 0 := by
    intro h
    have := congrArg (fun x : Plane => x 1) h
    simp at this
  have hperp : (mkPt 1 0) 0 * (mkPt 0 1) 0 + (mkPt 1 0) 1 * (mkPt 0 1) 1 = 0 := by simp
  have hn : ‖mkPt 1 0‖ = ‖mkPt 0 1‖ := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, mkPt]
  exact ⟨C, 0, _, _, hu, hw, hperp, hn,
    by rw [hreg, Erdos634.Laczkovich.L1990Z.Rect_eq_pgram 1 1 one_pos one_pos], h1⟩

/-- the conclusion of `cor37_only_if` is realised on that witness (so the theorem is not applied to an empty class). -/
theorem witness_cor37 :
    ∃ (C : CongruentRegionDissection 2), ∃ j : Fin 3, angleAt C.model j = Real.pi / 2 ∧
      ∀ i k : Fin 3, i ≠ j → k ≠ j → i ≠ k →
        ∃ q : ℚ, Real.sin (angleAt C.model i) / Real.sin (angleAt C.model k) = q := by
  obtain ⟨C, O, u, w, hu, hw, hperp, hn, hr, _⟩ := witness_square_hyps
  exact ⟨C, cor37_only_if C O u w hu hw hperp hn hr⟩

/-- 30-60-90 witness for Theorem 3.6 (non-square rectangle `1 x sqrt 3`): hypotheses hold and the conclusion is realised. -/
theorem witness_thm36 :
    ∃ (C : CongruentRegionDissection 2) (O u w : Plane), u ≠ 0 ∧ w ≠ 0 ∧ u 0 * w 0 + u 1 * w 1 = 0 ∧
      C.region = pgramSet O u w ∧ angleAt C.model 0 = Real.pi / 3 ∧
      ∃ j : Fin 3, angleAt C.model j = Real.pi / 2 ∧
        ∀ i k : Fin 3, i ≠ j → k ≠ j → i ≠ k →
          LegRat (Real.sin (angleAt C.model i) / Real.sin (angleAt C.model k)) (‖w‖ / ‖u‖) := by
  obtain ⟨C, O, u, w, hu, hw, hperp, hr, h1, h0, _⟩ := Erdos634.Laczkovich.L2B7G.lemma38_witness
  exact ⟨C, O, u, w, hu, hw, hperp, hr, h0, thm36_only_if C O u w hu hw hperp hr⟩

end Erdos634.Laczkovich.L3xxA

#print axioms Erdos634.Laczkovich.L3xxA.thm36_only_if
#print axioms Erdos634.Laczkovich.L3xxA.cor37_only_if
#print axioms Erdos634.Laczkovich.L3xxA.cor37_only_if_legs
#print axioms Erdos634.Laczkovich.L3xxA.witness_square_hyps
#print axioms Erdos634.Laczkovich.L3xxA.witness_cor37
#print axioms Erdos634.Laczkovich.L3xxA.witness_thm36
