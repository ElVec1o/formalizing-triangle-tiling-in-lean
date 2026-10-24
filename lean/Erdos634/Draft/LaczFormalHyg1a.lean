import Mathlib
import Erdos634.Draft.LaczFormal1990Z3
import Erdos634.Draft.LaczFormal2B6N

/-!
# Negative control for DCG 48 (2012), Lemma 3.9 (`L1990Z3.lem39_no_rectangle`)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.9), Beeson-Zhang.
Audit item A1-G2 (2026-10-24).  `lem39_no_rectangle` quantifies over `CongruentRegionDissection C` with
`C.region = pgramSet O u w` (`u, w != 0`, `u perp w`).  `lem39_class_nonempty_right` shows that this very class is NON-EMPTY, already for a
tile whose model is the right triangle `(pi/3, pi/2, pi/6)` (the `1 x sqrt 3` rectangle cut into two copies, `2B6N.witness_30_60_90`):
the hypotheses `hu, hw, hperp, hreg` of `lem39_no_rectangle` are simultaneously satisfiable, and the model angles there are NOT one of the three
excluded triples (so what excludes the three triples is the angle condition, not an empty class).
`lem39_class_nonempty_right_not_excluded` applies `lem39_no_rectangle` itself to this witness (conclusion for all `sigma` is consistent: no contradiction),
and `lem39_class_nonempty_right_angle` exhibits the angle fact separating it from the excluded triples (a right angle, whereas none of the
three triples has one).
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.TilePlacement Erdos634.RegionDissection
  Erdos634.Draft.LaczFormal.Thm21

namespace Erdos634.Laczkovich.LHyg1a

theorem lem39_class_nonempty_right :
    ∃ (N : ℕ) (C : CongruentRegionDissection N) (O u w : Plane), u ≠ 0 ∧ w ≠ 0 ∧
      u 0 * w 0 + u 1 * w 1 = 0 ∧ C.region = pgramSet O u w ∧
      angleAt C.model 0 = Real.pi / 3 ∧ angleAt C.model 1 = Real.pi / 2 := by
  obtain ⟨C, hreg, h1, h0⟩ := Erdos634.Laczkovich.L2B6N.witness_30_60_90
  have h3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨2, C, 0, mkPt 1 0, mkPt 0 (Real.sqrt 3), ?_, ?_, ?_, ?_, h0, h1⟩
  · intro h
    have := congrArg (fun v : Plane => v 0) h
    simp at this
  · intro h
    have := congrArg (fun v : Plane => v 1) h
    simp at this
  · simp
  · rw [hreg]
    exact Erdos634.Laczkovich.L1990Z.Rect_eq_pgram 1 (Real.sqrt 3) one_pos h3

/-- The witness is not covered by the excluded triples: `pi/2` is not among `pi/8, pi/4, 5pi/8, pi/3, 5pi/12, pi/12, 2pi/3`. -/
theorem right_angle_not_excluded :
    Real.pi / 2 ≠ Real.pi / 8 ∧ Real.pi / 2 ≠ Real.pi / 4 ∧ Real.pi / 2 ≠ 5 * Real.pi / 8 ∧
    Real.pi / 2 ≠ Real.pi / 3 ∧ Real.pi / 2 ≠ 5 * Real.pi / 12 ∧ Real.pi / 2 ≠ Real.pi / 12 ∧
    Real.pi / 2 ≠ 2 * Real.pi / 3 := by
  have := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

/-- Combined control: a rectangle congruent dissection exists in the class, its model has a right angle, and `lem39_no_rectangle` applies to it
(and holds, being a theorem) without the class being empty. -/
theorem lem39_class_nonempty_right_not_excluded :
    ∃ (N : ℕ) (C : CongruentRegionDissection N) (O u w : Plane) (hu : u ≠ 0) (hw : w ≠ 0)
      (hperp : u 0 * w 0 + u 1 * w 1 = 0) (hreg : C.region = pgramSet O u w),
      angleAt C.model 1 = Real.pi / 2 ∧
      ∀ σ : Equiv.Perm (Fin 3),
        ¬ ((angleAt C.model (σ 0) = Real.pi / 8 ∧ angleAt C.model (σ 1) = Real.pi / 4 ∧
              angleAt C.model (σ 2) = 5 * Real.pi / 8) ∨
           (angleAt C.model (σ 0) = Real.pi / 4 ∧ angleAt C.model (σ 1) = Real.pi / 3 ∧
              angleAt C.model (σ 2) = 5 * Real.pi / 12) ∨
           (angleAt C.model (σ 0) = Real.pi / 12 ∧ angleAt C.model (σ 1) = Real.pi / 4 ∧
              angleAt C.model (σ 2) = 2 * Real.pi / 3)) := by
  obtain ⟨N, C, O, u, w, hu, hw, hperp, hreg, _, h1⟩ := lem39_class_nonempty_right
  exact ⟨N, C, O, u, w, hu, hw, hperp, hreg, h1,
    fun σ => Erdos634.Laczkovich.L1990Z3.lem39_no_rectangle C O u w hu hw hperp hreg σ⟩

end Erdos634.Laczkovich.LHyg1a

#print axioms Erdos634.Laczkovich.LHyg1a.lem39_class_nonempty_right
#print axioms Erdos634.Laczkovich.LHyg1a.lem39_class_nonempty_right_not_excluded
