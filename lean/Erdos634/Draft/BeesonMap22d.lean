import Erdos634.Draft.BeesonMap22a
import Erdos634.Draft.BeesonMap21c

/-!
# Beeson map, batch 22d: I-L10.2 wired to a REAL `CongruentDissection` (vertex multiplicities derived)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemmas 10.1, 10.2), Rosu, Zhang, Laczkovich, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

Batch 21c proved `l10_2_count` with the vertex-multiplicity function `m` and the angle counts as INPUT.  Here both are derived
from a real `CongruentDissection D` whose tile has angles `(alpha, beta, gamma)` = model indices `(0,1,2)`,
`gamma = 2 alpha`, `alpha` not a rational multiple of `pi`, and whose target has corner angles `(alpha, alpha, alpha+beta)`
(printed: corners `A, C` carry `alpha`, `B` carries `alpha+beta`).

* `vertA D v` = sum of the corner angles of the tile corners sitting at the point `v`; `cntAt D v t` = how many of them have the
  model angle `t`; `vertA_eq`: `vertA = sum_t cnt_t * angle_t` (angles distinct).
* `sum_localAngle_split`: the tiles' local angles at `v` are `vertA D v` plus a nonnegative combination of `pi` and `2 pi`
  (tiles having `v` on an edge or inside), from `Dissection.sum_localAngle_eq` (the real angle sum, no sectors).
* `vertA_noncorner`: at a tile vertex that is not a target corner, `vertA` is `pi` or `2 pi`; `vertA_corner`: at a target corner it
  is the corner angle.
* `l10_2_real`: `C = S + 1` for the multiplicity function `m v = (cnt_0, cnt_1, cnt_2)` of the real dissection, over the
  non-corner tile vertices.  The vertex-multiplicity independence is `Geometry.angle_indep` (the engine of
  `Geometry.vertex_multiplicities`) applied to the corner counts.
-/

open Classical
open Erdos634.Geometry Erdos634.BeesonMap22a

namespace Erdos634.BeesonMap22d

variable {N : ℕ}

/-- The corner angle of the tile corner `ij = (tile, vertex)`. -/
noncomputable def angIJ (D : CongruentDissection N) (ij : Fin N × Fin 3) : ℝ :=
  cornerAngle ((D.tile ij.1).pts (ij.2 + 1)) ((D.tile ij.1).pts ij.2) ((D.tile ij.1).pts (ij.2 + 2))

/-- Number of tile corners at the point `v` with model angle `t`. -/
noncomputable def cntAt (D : CongruentDissection N) (v : Plane) (t : Fin 3) : ℕ :=
  (Finset.univ.filter fun ij : Fin N × Fin 3 => (D.tile ij.1).pts ij.2 = v ∧ angIJ D ij = mA D t).card

/-- Sum of the tile corner angles at the point `v`. -/
noncomputable def vertA (D : CongruentDissection N) (v : Plane) : ℝ :=
  ∑ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin 3 => (D.tile ij.1).pts ij.2 = v), angIJ D ij

theorem angIJ_mem (D : CongruentDissection N) (ij : Fin N × Fin 3) :
    angIJ D ij = mA D 0 ∨ angIJ D ij = mA D 1 ∨ angIJ D ij = mA D 2 := by
  obtain ⟨k, hk⟩ := congruent_corner_angles (D.tiles_congruent ij.1).symm ij.2
  unfold angIJ; rw [hk]; fin_cases k
  · left; rfl
  · right; left; rfl
  · right; right; rfl

theorem angIJ_pos (D : CongruentDissection N) (ij : Fin N × Fin 3) : 0 < angIJ D ij :=
  Erdos634.MarchFlank.cornerAngle_pos (D.tile ij.1) ij.2

theorem sum_ite_eq_card {ι : Type*} (P : Finset ι) (f : ι → ℝ) (a : ℝ) :
    ∑ x ∈ P, (if f x = a then a else 0) = ((P.filter (fun x => f x = a)).card : ℝ) * a := by
  rw [← Finset.sum_filter]; simp

theorem vertA_eq (D : CongruentDissection N) (d01 : mA D 0 ≠ mA D 1) (d02 : mA D 0 ≠ mA D 2)
    (d12 : mA D 1 ≠ mA D 2) (v : Plane) :
    vertA D v = (cntAt D v 0 : ℝ) * mA D 0 + (cntAt D v 1 : ℝ) * mA D 1 + (cntAt D v 2 : ℝ) * mA D 2 := by
  unfold vertA cntAt
  set P := Finset.univ.filter (fun ij : Fin N × Fin 3 => (D.tile ij.1).pts ij.2 = v) with hP
  have hpt : ∀ x ∈ P, angIJ D x = (if angIJ D x = mA D 0 then mA D 0 else 0) +
      (if angIJ D x = mA D 1 then mA D 1 else 0) + (if angIJ D x = mA D 2 then mA D 2 else 0) := by
    intro x _
    rcases angIJ_mem D x with h | h | h
    · rw [if_pos h, if_neg (by rw [h]; exact d01), if_neg (by rw [h]; exact d02)]; rw [h]; ring
    · rw [if_neg (by rw [h]; exact d01.symm), if_pos h, if_neg (by rw [h]; exact d12)]; rw [h]; ring
    · rw [if_neg (by rw [h]; exact d02.symm), if_neg (by rw [h]; exact d12.symm), if_pos h]; rw [h]; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_ite_eq_card, sum_ite_eq_card, sum_ite_eq_card]
  simp only [hP, Finset.filter_filter]

/-- Tiles' local angles at `v`: the corner angles at `v`, plus `x pi + y (2 pi)` from tiles having `v` on an edge/inside. -/
theorem sum_localAngle_split (D : CongruentDissection N) (v : Plane) :
    ∃ x y : ℕ, ∑ i, (D.tile i).localAngle v = vertA D v + x * Real.pi + y * (2 * Real.pi) := by
  have hrow : ∀ i, ∑ j, (if (D.tile i).pts j = v then angIJ D (i, j) else 0) =
      if (∃ j, (D.tile i).pts j = v) then (D.tile i).localAngle v else 0 := by
    intro i
    by_cases h : ∃ j, (D.tile i).pts j = v
    · obtain ⟨j0, hj0⟩ := h
      rw [if_pos ⟨j0, hj0⟩, Finset.sum_eq_single j0]
      · rw [if_pos hj0, ← hj0, Tri.localAngle_vertex]; rfl
      · intro j _ hj
        rw [if_neg]
        intro hjv
        exact hj ((D.tile i).indep.injective (hjv.trans hj0.symm))
      · intro h; exact absurd (Finset.mem_univ j0) h
    · rw [if_neg h]
      exact Finset.sum_eq_zero (fun j _ => if_neg (fun hj => h ⟨j, hj⟩))
  have hvA : vertA D v = ∑ i, if (∃ j, (D.tile i).pts j = v) then (D.tile i).localAngle v else 0 := by
    unfold vertA
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun i _ => hrow i)
  set W : Finset (Fin N) := Finset.univ.filter (fun i => ∃ j, (D.tile i).pts j = v) with hW
  have h1 : vertA D v = ∑ i ∈ W, (D.tile i).localAngle v := by
    rw [hvA, hW, Finset.sum_filter]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
    (fun i => ∃ j, (D.tile i).pts j = v) (fun i => (D.tile i).localAngle v)
  obtain ⟨x, y, z, hxyz⟩ := Erdos634.PinPlumbing.sum_of_values_real
    (Finset.univ.filter (fun i => ¬ ∃ j, (D.tile i).pts j = v)) (fun i => (D.tile i).localAngle v)
    Real.pi (2 * Real.pi) 0 (by
      intro e he
      have hne : ¬ ∃ j, (D.tile e).pts j = v := (Finset.mem_filter.mp he).2
      rcases Erdos634.PinPlumbing.localAngle_cases (D.tile e) v with ⟨j, hj, -⟩ | h | h | h
      · exact absurd ⟨j, hj.symm⟩ hne
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl h)
  refine ⟨x, y, ?_⟩
  rw [← hsplit, ← hW, ← h1, hxyz]; ring

theorem vertA_pos (D : CongruentDissection N) (v : Plane) (hex : ∃ i j, (D.tile i).pts j = v) :
    0 < vertA D v := by
  obtain ⟨i, j, h⟩ := hex
  unfold vertA
  exact Finset.sum_pos (fun x _ => angIJ_pos D x) ⟨(i, j), by simp [h]⟩

theorem vertA_nonneg (D : CongruentDissection N) (v : Plane) : 0 ≤ vertA D v :=
  Finset.sum_nonneg (fun x _ => (angIJ_pos D x).le)

/-- At a tile vertex which is not a target corner the corner angles sum to `pi` or `2 pi`. -/
theorem vertA_noncorner (D : CongruentDissection N) (v : Plane) (hv : v ∉ Set.range D.target.pts)
    (hex : ∃ i j, (D.tile i).pts j = v) : vertA D v = Real.pi ∨ vertA D v = 2 * Real.pi := by
  obtain ⟨x, y, hxy⟩ := sum_localAngle_split D v
  rw [D.sum_localAngle_eq v] at hxy
  have hpos := vertA_pos D v hex
  have hpi := Real.pi_pos
  have hS : D.target.localAngle v = Real.pi ∨ D.target.localAngle v = 2 * Real.pi := by
    rcases Erdos634.PinPlumbing.localAngle_cases D.target v with ⟨j, hj, -⟩ | h | h | h
    · exact absurd ⟨j, hj.symm⟩ hv
    · exact Or.inr h
    · exact Or.inl h
    · exfalso
      have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
      nlinarith [mul_nonneg hx hpi.le, mul_nonneg hy hpi.le]
  have hxy2 : x + 2 * y ≤ 1 := by
    by_contra hcon
    have : (2 : ℝ) ≤ (x : ℝ) + 2 * y := by
      have : 2 ≤ x + 2 * y := by omega
      exact_mod_cast this
    rcases hS with h | h <;> nlinarith [mul_le_mul_of_nonneg_right this hpi.le]
  have hcases : (x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hS with h | h
  · left; simp at hxy; linarith
  · right; simp at hxy; linarith
  · exfalso; simp at hxy; linarith
  · left; simp at hxy; linarith

/-- At a target corner the corner angles sum to the corner angle of the target. -/
theorem vertA_corner (D : CongruentDissection N) (k : Fin 3) : vertA D (D.target.pts k) = tA D k := by
  obtain ⟨x, y, hxy⟩ := sum_localAngle_split D (D.target.pts k)
  rw [D.sum_localAngle_eq, D.target.localAngle_vertex k] at hxy
  have hlt : tA D k < Real.pi := Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.target k
  have hA := vertA_nonneg D (D.target.pts k)
  have hpi := Real.pi_pos
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  have hx0 : x = 0 := by
    by_contra h
    have : (1 : ℝ) ≤ x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    unfold tA at hlt
    nlinarith [mul_le_mul_of_nonneg_right this hpi.le, mul_nonneg hy hpi.le]
  have hy0 : y = 0 := by
    by_contra h
    have : (1 : ℝ) ≤ y := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    unfold tA at hlt
    nlinarith [mul_le_mul_of_nonneg_right this hpi.le, mul_nonneg hx hpi.le]
  subst hx0 hy0
  unfold tA
  simp at hxy; linarith

/-- Integral independence of the corner counts (the engine of `vertex_multiplicities`). -/
theorem cnt_unique {α β γ : ℝ} (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hβ : β = Real.pi - 3 * α)
    (hγ : γ = 2 * α) (c0 c1 c2 : ℕ) (p q : ℤ)
    (h : (c0 : ℝ) * α + (c1 : ℝ) * β + (c2 : ℝ) * γ = (p : ℝ) * α + (q : ℝ) * Real.pi) :
    (c1 : ℤ) = q ∧ (c0 : ℤ) - 3 * c1 + 2 * c2 = p := by
  have key : ((((c0 : ℤ) - 3 * c1 + 2 * c2 - p : ℤ)) : ℝ) * α + (((c1 : ℤ) - q : ℤ) : ℝ) * Real.pi = 0 := by
    push_cast; rw [hβ, hγ] at h; linarith
  obtain ⟨h1, h2⟩ := angle_indep hirr _ _ key
  omega

end Erdos634.BeesonMap22d

#print axioms Erdos634.BeesonMap22d.vertA_noncorner
#print axioms Erdos634.BeesonMap22d.vertA_corner
#print axioms Erdos634.BeesonMap22d.sum_localAngle_split
