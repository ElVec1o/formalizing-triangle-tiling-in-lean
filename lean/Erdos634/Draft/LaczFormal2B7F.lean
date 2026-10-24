import Mathlib
import Erdos634.Draft.LaczFormal2B7E

/-!
# DCG 48 (2012), Lemma 3.8, part F: the lemma for a perpendicular parallelogram `pgramSet O u w` (any orientation)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.8), Beeson-Zhang.
`pgPoly O u w hc`: the parallelogram `O, O+u, O+u+w, O+w` as a `ConvPoly 4` (needs `cross2 u w > 0`), with carrier `pgramSet O u w`.
`lemma38`: **Laczkovich, DCG 48 (2012), Lemma 3.8.**  If a rectangle `pgramSet O u w` (`u ⊥ w`, nonzero) is dissected into congruent copies of a right
triangle (model angle `π/2` at vertex `j`, `i, k` the other two vertices), then the ratio `sideOpp i / sideOpp k` of the perpendicular sides is a
rational multiple of the ratio `|w|/|u|` of the sides of the rectangle, or of its inverse (`LegRat`; the printed phrase "the ratio of the sides of A"
is unordered).  Reflections allowed; the triangle may be isosceles.
-/

open scoped Classical BigOperators
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
  Erdos634.Draft.LaczFormal.RG Erdos634.Laczkovich.L2B7A

namespace Erdos634.Laczkovich.L2B7F

theorem LegRat.swap {r ρ : ℝ} (h : LegRat r ρ) : LegRat r ρ⁻¹ := by
  obtain ⟨q, h | h⟩ := h
  · exact ⟨q, Or.inr (by rw [inv_inv]; exact h)⟩
  · exact ⟨q, Or.inl h⟩

/-- the parallelogram `O, O+u, O+u+w, O+w` (counterclockwise when `cross2 u w > 0`) as a convex polygon -/
noncomputable def pgPoly (O u w : Plane) (hc : 0 < cross2 u w) : ConvPoly 4 where
  v := ![O, O + u, O + u + w, O + w]
  three_le := by norm_num
  left := by
    intro i j hji hji1
    unfold cross2 at hc ⊢
    fin_cases i <;> fin_cases j <;> simp at hji hji1 ⊢ <;> nlinarith [hc]

theorem pgPoly_hpg (O u w : Plane) (hc : 0 < cross2 u w) :
    (pgPoly O u w hc).v 0 + (pgPoly O u w hc).v 2 = (pgPoly O u w hc).v 1 + (pgPoly O u w hc).v 3 := by
  show O + (O + u + w) = (O + u) + (O + w)
  abel

theorem pgPoly_carrier (O u w : Plane) (hc : 0 < cross2 u w) : (pgPoly O u w hc).carrier = pgramSet O u w := by
  rw [poly4_carrier _ (pgPoly_hpg O u w hc)]
  show pgramSet O (O + u - O) (O + w - O) = _
  rw [add_sub_cancel_left, add_sub_cancel_left]

theorem pgPoly_angle0 (O u w : Plane) (hc : 0 < cross2 u w) (hperp : u 0 * w 0 + u 1 * w 1 = 0) :
    (pgPoly O u w hc).angle 0 = Real.pi / 2 := by
  have hA : (pgPoly O u w hc).angle 0 = InnerProductGeometry.angle (O + u - O) (O + w - O) := by
    rw [InnerProductGeometry.angle_comm]; rfl
  rw [hA, add_sub_cancel_left, add_sub_cancel_left]
  exact l2b7_ang_of_inner u w hperp

theorem pgramSet_swap (O u w : Plane) : pgramSet O u w = pgramSet O w u := by
  ext x
  constructor
  · rintro ⟨s, hs, t, ht, hx⟩
    exact ⟨t, ht, s, hs, by rw [hx]; abel⟩
  · rintro ⟨s, hs, t, ht, hx⟩
    exact ⟨t, ht, s, hs, by rw [hx]; abel⟩

theorem cross_ne (u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0) (hperp : u 0 * w 0 + u 1 * w 1 = 0) : cross2 u w ≠ 0 := by
  intro h
  have hn2 : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := norm_sq_plane u
  have hw2 : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := norm_sq_plane w
  have h1 : 0 < (u 0 ^ 2 + u 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) := by
    rw [← hn2, ← hw2]
    have := norm_pos_iff.mpr hu
    have := norm_pos_iff.mpr hw
    positivity
  have e : (u 0 ^ 2 + u 1 ^ 2) * (w 0 ^ 2 + w 1 ^ 2) = (u 0 * w 0 + u 1 * w 1) ^ 2 + (u 0 * w 1 - u 1 * w 0) ^ 2 := by ring
  rw [hperp] at e
  simp only [cross2] at h
  rw [h] at e
  nlinarith

theorem lemma38_pos {N : ℕ} (C : CongruentRegionDissection N) (O u w : Plane) (hc : 0 < cross2 u w)
    (hperp : u 0 * w 0 + u 1 * w 1 = 0) (hreg : C.region = pgramSet O u w) (i k j : Fin 3) (hik : i ≠ k) (hij : i ≠ j)
    (hkj : k ≠ j) (hj : angleAt C.model j = Real.pi / 2) :
    LegRat (sideOpp C.model i / sideOpp C.model k) (‖w‖ / ‖u‖) := by
  let T : PolyTiling N 4 := ⟨C, pgPoly O u w hc, by rw [pgPoly_carrier]; exact hreg⟩
  have h := Erdos634.Laczkovich.L2B7E.lem38_poly T (pgPoly_hpg O u w hc) (pgPoly_angle0 O u w hc hperp) i k j hik hij hkj hj
  have e3 : (pgPoly O u w hc).side 3 = ‖w‖ := by
    show dist (O + w) O = _
    rw [dist_eq_norm]; simp
  have e0 : (pgPoly O u w hc).side 0 = ‖u‖ := by
    show dist O (O + u) = _
    rw [dist_comm, dist_eq_norm]; simp
  rw [e3, e0] at h
  exact h

/-- **Laczkovich, DCG 48 (2012), Lemma 3.8.** -/
theorem lemma38 {N : ℕ} (C : CongruentRegionDissection N) (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0)
    (hperp : u 0 * w 0 + u 1 * w 1 = 0) (hreg : C.region = pgramSet O u w) (i k j : Fin 3) (hik : i ≠ k) (hij : i ≠ j)
    (hkj : k ≠ j) (hj : angleAt C.model j = Real.pi / 2) :
    LegRat (sideOpp C.model i / sideOpp C.model k) (‖w‖ / ‖u‖) := by
  have hcne := cross_ne u w hu hw hperp
  rcases lt_or_gt_of_ne hcne with hneg | hpos
  · have hc : 0 < cross2 w u := by rw [cross2_anti]; linarith
    have := lemma38_pos C O w u hc (by linear_combination hperp) (by rw [hreg]; exact pgramSet_swap O u w) i k j hik hij hkj hj
    have h2 := LegRat.swap this
    rwa [inv_div] at h2
  · exact lemma38_pos C O u w hpos hperp hreg i k j hik hij hkj hj

end Erdos634.Laczkovich.L2B7F
