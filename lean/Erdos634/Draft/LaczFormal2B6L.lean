import Mathlib
import Erdos634.Draft.LaczFormal2B6K

/-!
# DCG 48 (2012), Theorem 3.6 / Lemma 3.8: isosceles right case and `(pi/6,pi/6,2pi/3)` for arbitrary rectangles

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Theorem 3.6, Lemma 3.8; Combinatorica 10 (1990), Thm 2), Beeson-Zhang.
`lem38_isosceles_pgram`: a congruent dissection of `pgramSet O u w` by an isosceles right triangle (right angle at `sigma 1`, angle `pi/4`
at `sigma 0`) has `|w|/|u|` rational.  `no_rect_pi6_pi6_2pi3_pgram`: no congruent dissection of a rectangle has model angles
`(pi/6, pi/6, 2pi/3)` in any order.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.TilePlacement Erdos634.RegionDissection
  Erdos634.Laczkovich.L1990Z Erdos634.Laczkovich.L1990Z3 Erdos634.Laczkovich.L2B6K Erdos634.Draft.LaczFormal.Thm21

namespace Erdos634.Laczkovich.L2B6L

theorem lem38_isosceles_pgram {N : ℕ} (C : CongruentRegionDissection N) (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0)
    (hperp : u 0 * w 0 + u 1 * w 1 = 0) (hreg : C.region = pgramSet O u w) (σ : Equiv.Perm (Fin 3))
    (h1 : angleAt C.model (σ 1) = Real.pi / 2) (h0 : angleAt C.model (σ 0) = Real.pi / 4) :
    ∃ q : ℚ, ‖w‖ / ‖u‖ = q := by
  have r : ∀ k, angleAt (relabelC C σ).model k = angleAt C.model (σ k) :=
    fun k => Erdos634.Laczkovich.L1990Z3.angleAt_relabel _ _ _
  have hreg' : (relabelC C σ).region = pgramSet O u w := hreg
  obtain ⟨C', hC', hang⟩ := normalize_h (relabelC C σ) O u w hu hw hperp hreg'
  have hpos := ratio_pos u w hu hw
  have a1 : angleAt C'.model 1 = Real.pi / 2 := by rw [hang, r]; exact h1
  have a0 : angleAt C'.model 0 = Real.pi / 4 := by rw [hang, r]; exact h0
  obtain ⟨q, hq⟩ := Erdos634.Laczkovich.L2B6J.isosceles_rect C' (by norm_num) hpos hC' a0 a1 1 (by simp)
  exact ⟨q, hq⟩

theorem no_rect_pi6_pi6_2pi3_pgram {N : ℕ} (C : CongruentRegionDissection N) (O u w : Plane) (hu : u ≠ 0)
    (hw : w ≠ 0) (hperp : u 0 * w 0 + u 1 * w 1 = 0) (hreg : C.region = pgramSet O u w) (σ : Equiv.Perm (Fin 3)) :
    ¬ (angleAt C.model (σ 0) = Real.pi / 6 ∧ angleAt C.model (σ 1) = Real.pi / 6 ∧
        angleAt C.model (σ 2) = 2 * Real.pi / 3) := by
  rintro ⟨a, b, c⟩
  have r : ∀ k, angleAt (relabelC C σ).model k = angleAt C.model (σ k) :=
    fun k => Erdos634.Laczkovich.L1990Z3.angleAt_relabel _ _ _
  have hreg' : (relabelC C σ).region = pgramSet O u w := hreg
  obtain ⟨C', hC', hang⟩ := normalize_h (relabelC C σ) O u w hu hw hperp hreg'
  have hpos := ratio_pos u w hu hw
  exact Erdos634.Laczkovich.L2B6I.no_rect_pi6_pi6_2pi3 C' (by norm_num) hpos hC'
    (by rw [hang, r]; exact a) (by rw [hang, r]; exact b) (by rw [hang, r]; exact c)

end Erdos634.Laczkovich.L2B6L

#print axioms Erdos634.Laczkovich.L2B6L.lem38_isosceles_pgram
#print axioms Erdos634.Laczkovich.L2B6L.no_rect_pi6_pi6_2pi3_pgram
#print axioms Erdos634.Laczkovich.L2B6K.lem38_pgram
