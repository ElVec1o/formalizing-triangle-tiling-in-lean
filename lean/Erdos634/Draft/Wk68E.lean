import Mathlib
import Erdos634.Draft.Wk68D
import Erdos634.Draft.Wk48D
import Erdos634.Draft.Wk50A

/-!
# Wk68E: rational strips and rotation of rational polygons (item 15b, atom R5, part 1)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich, DCG 19 (1998) 411-425, Lemma 7 (the strip of `m` congruent trapezoids); DCG 48 (2012) p. 334-335.

* `ratSides_rot`: `RatSides u0` is invariant under listing the polygon from another vertex (`rotPoly`).
* `strip_trapDecR`: the strip `S.strip m` of `m` congruent trapezoids with `c = cot theta`, long base `qb u0`, height `ql u0 sin theta` (rational data) is `m` rational trapezoids.
Witness: `strip_witness` (a strip of three unit squares, `theta = pi/2`); control: none needed beyond `not_isRatTrap_zero`.
-/

namespace Erdos634.Draft.Wk68

open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk48 Erdos634.Draft.Wk50
open scoped RealInnerProductSpace Fin.NatCast

theorem ratSides_rot {γ δ u0 : ℝ} (A : PolyA γ δ) (s : Fin A.N) (h : RatSides u0 A.P.v) :
    RatSides u0 (rotPoly A s).P.v := by
  intro (j : Fin A.N)
  obtain ⟨q, hq⟩ := h (j + s)
  refine ⟨q, ?_⟩
  show ‖A.P.v (j + 1 + s) - A.P.v (j + s)‖ = _
  rw [add_right_comm]; exact hq

theorem strip_trapDecR {u0 γ δ θ : ℝ} {rc qb ql : ℚ} (S : StripData) (hθ : θ = γ ∨ θ = δ) (hcos : Real.cos θ = rc)
    (hsin : 0 < Real.sin θ) (hu0 : 0 < u0) (hc : S.c = cotR θ) (hb : S.b = (qb : ℝ) * u0)
    (hh : S.h = (ql : ℝ) * u0 * Real.sin θ) (hql : 0 < ql) (hqb : 0 < qb) (hqt : 0 < qb - 2 * ql * rc) (m : ℕ) :
    TrapDecR u0 γ δ (StripData.strip S m) m := by
  classical
  have hv0 : S.v ≠ 0 := by intro h; have := S.hv; rw [h] at this; simp at this
  refine ⟨(Finset.range m).image S.T, ?_, ?_, ?_, ?_⟩
  · exact (Finset.card_image_le).trans (by simp)
  · intro T hT
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hT
    have e : S.T j = frImg (S.O + (j : ℝ) • S.d) S.u S.v (trapCoords (cotR θ) ((qb : ℝ) * u0) ((ql : ℝ) * u0 * Real.sin θ)) := by
      unfold StripData.T; rw [hc, hb, hh]
    rw [e]
    exact isRatTrap_mk hθ hcos hsin hu0 S.hu S.hv S.huv hql hqb hqt
  · ext z; simp [StripData.strip]
  · intro T hT T' hT' hne
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp hT'
    rcases lt_trichotomy j j' with h | h | h
    · exact S.T_disjoint hv0 h
    · exact absurd (by rw [h]) hne
    · exact (S.T_disjoint hv0 h).symm

/-- witness: a strip of `m` unit squares along the `x`-axis is `m` rational trapezoids -/
theorem strip_witness (m : ℕ) :
    TrapDecR 1 (Real.pi / 2) (Real.pi / 2)
      (StripData.strip ⟨0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, 0, 1, 1, by simp, by simp,
        by simp [EuclideanSpace.inner_single_left], one_pos, one_pos, by norm_num⟩ m) m := by
  refine strip_trapDecR (rc := 0) (qb := 1) (ql := 1) _ (Or.inl rfl) (by simp) (by simp) one_pos ?_ (by simp) (by simp) one_pos one_pos (by norm_num) m
  simp [cotR]

end Erdos634.Draft.Wk68
