import Mathlib
import Erdos634.Draft.L1990LocA

/-!
# Laczkovich, Combinatorica 10 (1990), Lemma 3 for non-convex P -- leaf LocD: one window of the section length is concave

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3), Beeson-Zhang.

Step 5 of `internal working notes`.
`window_concave`: let `Z` be compact with `Z ∩ ball (x1, y0) ε` convex, and `D + η < ε`.  If for every `|h| < D` the vertical section of `Z` at `x1 + h`
meets `(y0 - η, y0 + η)`, then the section-length function of the box piece `Zw = Z ∩ [x1-D, x1+D] × [y0-η, y0+η]` is concave on `(x1 - D, x1 + D)`,
and it equals the length of the section of `Z` inside the open window.
-/

namespace Erdos634.Laczkovich.L1990Loc

open MeasureTheory Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990F3 Erdos634.Laczkovich.L1990F4a
open Erdos634.Laczkovich.L1990F4b

/-- the closed box piece of `Z`. -/
def boxPiece (Z : Set Plane) (x1 y0 D η : ℝ) : Set Plane := Z ∩ {q | |q 0 - x1| ≤ D ∧ |q 1 - y0| ≤ η}

theorem convex_box (x1 y0 D η : ℝ) : Convex ℝ {q : Plane | |q 0 - x1| ≤ D ∧ |q 1 - y0| ≤ η} := by
  intro a ha b hb s t hs ht hst
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  have ht' : t = 1 - s := by linarith
  subst ht'
  rw [abs_le] at ha1 ha2 hb1 hb2
  refine ⟨?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> rw [abs_le] <;> constructor <;>
    nlinarith [mul_nonneg hs ht, mul_nonneg hs (sub_nonneg.2 ha1.1), mul_nonneg hs (sub_nonneg.2 ha1.2),
      mul_nonneg ht (sub_nonneg.2 hb1.1), mul_nonneg ht (sub_nonneg.2 hb1.2),
      mul_nonneg hs (sub_nonneg.2 ha2.1), mul_nonneg hs (sub_nonneg.2 ha2.2),
      mul_nonneg ht (sub_nonneg.2 hb2.1), mul_nonneg ht (sub_nonneg.2 hb2.2)]

theorem isClosed_box (x1 y0 D η : ℝ) : IsClosed {q : Plane | |q 0 - x1| ≤ D ∧ |q 1 - y0| ≤ η} := by
  show IsClosed ({q : Plane | |q 0 - x1| ≤ D} ∩ {q : Plane | |q 1 - y0| ≤ η})
  exact IsClosed.inter (isClosed_le (by fun_prop) continuous_const) (isClosed_le (by fun_prop) continuous_const)

theorem box_subset_ball {x1 y0 D η ε : ℝ} (h : D + η < ε) {q : Plane} (hq : |q 0 - x1| ≤ D ∧ |q 1 - y0| ≤ η) :
    q ∈ Metric.ball (mkPt x1 y0) ε := by
  rw [Metric.mem_ball]
  have := dist_mkPt_le (q 0) (q 1) x1 y0
  rw [mkPt_apply_eq q] at this
  linarith [hq.1, hq.2]

theorem window_concave {Z : Set Plane} (hZ : IsCompact Z) {x1 y0 ε η D : ℝ} (hconv : Convex ℝ (Z ∩ Metric.ball (mkPt x1 y0) ε))
    (hsmall : D + η < ε)
    (hne : ∀ h : ℝ, |h| < D → ∃ y, |y - y0| < η ∧ mkPt (x1 + h) y ∈ Z) :
    ConcaveOnIoo (Lsec (boxPiece Z x1 y0 D η)) (x1 - D) (x1 + D) ∧
    ∀ h : ℝ, |h| < D → Lsec (boxPiece Z x1 y0 D η) (x1 + h) = (volume (secSet Z (x1 + h) ∩ Set.Ioo (y0 - η) (y0 + η))).toReal := by
  have hcomp : IsCompact (boxPiece Z x1 y0 D η) := hZ.inter_right (isClosed_box x1 y0 D η)
  have hcv : Convex ℝ (boxPiece Z x1 y0 D η) := by
    have e : boxPiece Z x1 y0 D η = (Z ∩ Metric.ball (mkPt x1 y0) ε) ∩ {q | |q 0 - x1| ≤ D ∧ |q 1 - y0| ≤ η} := by
      ext q
      constructor
      · rintro ⟨hqZ, hqb⟩; exact ⟨⟨hqZ, box_subset_ball hsmall hqb⟩, hqb⟩
      · rintro ⟨⟨hqZ, _⟩, hqb⟩; exact ⟨hqZ, hqb⟩
    rw [e]; exact hconv.inter (convex_box x1 y0 D η)
  have hsec : ∀ h : ℝ, |h| ≤ D → secSet (boxPiece Z x1 y0 D η) (x1 + h) = secSet Z (x1 + h) ∩ Set.Icc (y0 - η) (y0 + η) := by
    intro h hh
    ext y
    simp only [secSet, boxPiece, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_Icc, mkPt_zero, mkPt_one]
    rw [show x1 + h - x1 = h by ring, abs_le, abs_le (a := y - y0)]
    constructor
    · rintro ⟨hz, _, hy⟩; exact ⟨hz, by linarith [hy.1], by linarith [hy.2]⟩
    · rintro ⟨hz, h1, h2⟩; exact ⟨hz, abs_le.1 hh, by constructor <;> linarith⟩
  have hnon : ∀ u : ℝ, x1 - D < u → u < x1 + D → (secSet (boxPiece Z x1 y0 D η) u).Nonempty := by
    intro u h1 h2
    obtain ⟨y, hy, hz⟩ := hne (u - x1) (abs_lt.2 ⟨by linarith, by linarith⟩)
    refine ⟨y, ?_⟩
    have hu : x1 + (u - x1) = u := by ring
    rw [hu] at hz
    refine ⟨hz, ?_, ?_⟩ <;> simp only [Set.mem_setOf_eq, mkPt_zero, mkPt_one]
    · exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact (abs_lt.1 hy |> fun h => abs_le.2 ⟨h.1.le, h.2.le⟩)
  refine ⟨?_, ?_⟩
  · intro u w p q h1 h2 h3 h4 hp hq hpq
    exact lsec_concave _ hcomp hcv (hnon u h1 h2) (hnon w h3 h4) hp hq hpq
  · intro h hh
    unfold Lsec
    rw [hsec h hh.le]
    congr 1
    exact (measure_congr (Filter.EventuallyEq.inter (Filter.EventuallyEq.refl _ _) Ioo_ae_eq_Icc)).symm

end Erdos634.Laczkovich.L1990Loc

#print axioms Erdos634.Laczkovich.L1990Loc.window_concave
