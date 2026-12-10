import Mathlib
import Erdos634.Draft.Wk22Turn

/-!
# Wk22PhiPar: the parity sign `(-1)^j` of a direction `j pi/3 + k alpha` (Laczkovich's invariant `Phi`), well defined (2026-11-22)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.
Credit: Beeson-Zhang (arXiv 2604.01314v1, Section 4.2: `Phi(j pi/3 + k alpha) := (-1)^j`, Lemma 4.3 multiplicativity), Laczkovich (DCG 48 (2012), p. 351, 365), Zhang.
Row: Z-L5.1 (this leaf is the machinery under it: the sign of a direction relative to a reference vector, and how it changes along a directed rotation).

* `par r = (-1)^r` on `Z` (`Even r` test), `par_add`, `par_neg`.
* `dirRot_comp`: directed rotations compose (`DirRot theta u v`, `DirRot psi v w` give `DirRot (theta + psi) u w`), `dirRot_symm`, `dirRot_smul`, `dirRot_antipodal`.
* `HasPar alpha u0 v s`: `s = par r` for some `(r, k)` with `DirRot (r pi/3 + k alpha) u0 v`.  `hasPar_unique`: for `alpha` not a rational multiple of `pi`, `s` is unique
  (the printed `Phi(theta)` is well defined: `j` is determined modulo 6, hence its parity).
* `hasPar_step`: if `v` is `u` rotated by `r pi/3 + k alpha` (in either direction) and `u` has sign `s`, then `v` has sign `par r * s` (Lemma 4.3: `Phi(theta + psi) = Phi(theta) Phi(psi)`).
* `hasPar_neg`: reversing a direction negates the sign.
Hypotheses of `hasPar_unique` are satisfiable: `hasPar_witness` (the reference vector itself has sign `1`; any irrational `alpha`, e.g. `alpha` with `cos alpha = 13/14`, is `Wk22Z42Real.lemma42_witness`).
-/

open scoped Classical
open Erdos634.Geometry Erdos634.Laczkovich.L1990G Erdos634.Laczkovich.L1990H Erdos634.Draft.Wk22Z42Real Erdos634.Draft.Wk22Turn

namespace Erdos634.Draft.Wk22PhiPar

/-- the sign `(-1)^r`. -/
def par (r : ℤ) : ℝ := if Even r then 1 else -1

theorem par_add (r s : ℤ) : par (r + s) = par r * par s := by
  unfold par
  by_cases hr : Even r <;> by_cases hs : Even s <;> simp [hr, hs, Int.even_add]

theorem par_neg (r : ℤ) : par (-r) = par r := by
  unfold par
  simp only [even_neg]

theorem par_six_mul (n : ℤ) : par (6 * n) = 1 := by
  unfold par
  rw [if_pos]
  exact ⟨3 * n, by ring⟩

theorem par_zero : par 0 = 1 := by
  unfold par; simp

theorem par_three : par 3 = -1 := by
  unfold par
  rw [if_neg]
  decide

theorem dirRot_symm {θ : ℝ} {u v : Plane} (h : DirRot θ u v) : DirRot (-θ) v u := by
  obtain ⟨h1, h2⟩ := h
  have h1' : Real.cos θ * cross u v = Real.sin θ * dot u v := h1
  refine ⟨?_, ?_⟩
  · show Real.cos (-θ) * cross v u = Real.sin (-θ) * dot v u
    rw [Real.cos_neg, Real.sin_neg, Erdos634.Draft.Wk22Turn.cross_swap, dot_swap]
    linarith
  · rw [Real.cos_neg, Real.sin_neg, Erdos634.Draft.Wk22Turn.cross_swap, dot_swap]
    linarith

theorem dirRot_smul {θ : ℝ} {u v : Plane} (t s : ℝ) (ht : 0 < t) (hs : 0 < s) (h : DirRot θ u v) :
    DirRot θ (t • u) (s • v) := by
  obtain ⟨h1, h2⟩ := h
  have h1' : Real.cos θ * cross u v = Real.sin θ * dot u v := h1
  have e1 : cross (t • u) (s • v) = t * s * cross u v := by unfold cross; simp; ring
  have e2 : dot (t • u) (s • v) = t * s * dot u v := by unfold dot; simp; ring
  refine ⟨?_, ?_⟩
  · show Real.cos θ * cross (t • u) (s • v) = Real.sin θ * dot (t • u) (s • v)
    rw [e1, e2]
    linear_combination (t * s) * h1'
  · rw [e1, e2]
    have : Real.cos θ * (t * s * dot u v) + Real.sin θ * (t * s * cross u v) =
        (t * s) * (Real.cos θ * dot u v + Real.sin θ * cross u v) := by ring
    rw [this]
    exact mul_pos (mul_pos ht hs) h2

theorem dirRot_antipodal (u : Plane) (hu : u ≠ 0) (t : ℝ) (ht : 0 < t) : DirRot Real.pi u ((-t) • u) := by
  have hq := plane_sq_pos u hu
  have e1 : cross u ((-t) • u) = 0 := by unfold cross; simp; ring
  have e2 : dot u ((-t) • u) = -t * (u 0 ^ 2 + u 1 ^ 2) := by unfold dot; simp; ring
  refine ⟨?_, ?_⟩
  · show Real.cos Real.pi * cross u ((-t) • u) = Real.sin Real.pi * dot u ((-t) • u)
    rw [e1, Real.sin_pi]; ring
  · rw [e2, Real.cos_pi, Real.sin_pi, e1]
    nlinarith [mul_pos ht hq]

theorem dirRot_comp {θ ψ : ℝ} {u v w : Plane} (h1 : DirRot θ u v) (h2 : DirRot ψ v w) (hv : v ≠ 0) :
    DirRot (θ + ψ) u w := by
  obtain ⟨a1, b1⟩ := dirRot_polar h1
  obtain ⟨a2, b2⟩ := dirRot_polar h2
  obtain ⟨r1, hr1⟩ : ∃ r, r = Real.cos θ * dot u v + Real.sin θ * cross u v := ⟨_, rfl⟩
  obtain ⟨r2, hr2⟩ : ∃ r, r = Real.cos ψ * dot v w + Real.sin ψ * cross v w := ⟨_, rfl⟩
  rw [← hr1] at a1 b1
  rw [← hr2] at a2 b2
  have p1 : 0 < r1 := by rw [hr1]; exact h1.2
  have p2 : 0 < r2 := by rw [hr2]; exact h2.2
  have hV := plane_sq_pos v hv
  have idd : dot u w * (v 0 ^ 2 + v 1 ^ 2) = dot u v * dot v w - cross u v * cross v w := by
    unfold dot cross; ring
  have idc : cross u w * (v 0 ^ 2 + v 1 ^ 2) = dot u v * cross v w + cross u v * dot v w := by
    unfold dot cross; ring
  have cθ := Real.sin_sq_add_cos_sq θ
  have cψ := Real.sin_sq_add_cos_sq ψ
  have hdw : dot u w * (v 0 ^ 2 + v 1 ^ 2) = r1 * r2 * Real.cos (θ + ψ) := by
    rw [idd, a1, b1, a2, b2, Real.cos_add]; ring
  have hcw : cross u w * (v 0 ^ 2 + v 1 ^ 2) = r1 * r2 * Real.sin (θ + ψ) := by
    rw [idc, a1, b1, a2, b2, Real.sin_add]; ring
  refine ⟨?_, ?_⟩
  · show Real.cos (θ + ψ) * cross u w = Real.sin (θ + ψ) * dot u w
    have : (Real.cos (θ + ψ) * cross u w - Real.sin (θ + ψ) * dot u w) * (v 0 ^ 2 + v 1 ^ 2) = 0 := by
      rw [sub_mul, mul_assoc, mul_assoc, hdw, hcw]; ring
    have h0 := (mul_eq_zero.mp this).resolve_right hV.ne'
    linarith
  · have key : (Real.cos (θ + ψ) * dot u w + Real.sin (θ + ψ) * cross u w) * (v 0 ^ 2 + v 1 ^ 2) = r1 * r2 := by
      rw [add_mul, mul_assoc, mul_assoc, hdw, hcw]
      have := Real.sin_sq_add_cos_sq (θ + ψ)
      linear_combination (r1 * r2) * this
    have hpos : 0 < (Real.cos (θ + ψ) * dot u w + Real.sin (θ + ψ) * cross u w) * (v 0 ^ 2 + v 1 ^ 2) := by
      rw [key]; exact mul_pos p1 p2
    exact (mul_pos_iff_of_pos_right hV).mp hpos

/-- the sign of the direction of `v` relative to the reference `u0` is `s`. -/
def HasPar (α : ℝ) (u₀ v : Plane) (s : ℝ) : Prop :=
  ∃ r k : ℤ, DirRot ((r : ℝ) * (Real.pi / 3) + (k : ℝ) * α) u₀ v ∧ s = par r

theorem rep_rel {α : ℝ} (hα : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) (r k r' k' n : ℤ)
    (h : (n : ℝ) * (2 * Real.pi) = ((r : ℝ) * (Real.pi / 3) + (k : ℝ) * α) - ((r' : ℝ) * (Real.pi / 3) + (k' : ℝ) * α)) :
    k = k' ∧ r = r' + 6 * n := by
  have hpi := Real.pi_pos
  by_cases hk : k = k'
  · subst hk
    refine ⟨rfl, ?_⟩
    have h6 : ((r : ℝ) - r') = 6 * n := by
      have : ((r : ℝ) - r') * (Real.pi / 3) = (6 * n) * (Real.pi / 3) := by nlinarith [h]
      exact mul_right_cancel₀ (by positivity) this
    have h6' : r - r' = 6 * n := by exact_mod_cast h6
    omega
  · exfalso
    apply hα
    have hkq : ((k : ℚ) - k') ≠ 0 := by
      intro h0
      apply hk
      have : ((k : ℤ) : ℚ) = (k' : ℚ) := by linarith
      exact_mod_cast this
    refine ⟨(2 * n - ((r : ℚ) - r') / 3) / ((k : ℚ) - k'), ?_⟩
    have hkr : ((k : ℝ) - k') ≠ 0 := by exact_mod_cast hkq
    push_cast
    field_simp
    nlinarith [h]

theorem hasPar_unique {α : ℝ} (hα : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) {u₀ v : Plane} {s s' : ℝ}
    (h : HasPar α u₀ v s) (h' : HasPar α u₀ v s') : s = s' := by
  obtain ⟨r, k, hd, rfl⟩ := h
  obtain ⟨r', k', hd', rfl⟩ := h'
  obtain ⟨n, hn⟩ := dirRot_unique hd hd'
  obtain ⟨-, hr⟩ := rep_rel hα r k r' k' n hn
  rw [hr, par_add, par_six_mul, mul_one]

theorem hasPar_step {α : ℝ} {u₀ u v : Plane} {s : ℝ} (hu : u ≠ 0) (r k : ℤ)
    (hrel : DirRot ((r : ℝ) * (Real.pi / 3) + (k : ℝ) * α) u v ∨ DirRot ((r : ℝ) * (Real.pi / 3) + (k : ℝ) * α) v u)
    (h : HasPar α u₀ u s) : HasPar α u₀ v (par r * s) := by
  obtain ⟨ru, ku, hdu, rfl⟩ := h
  rcases hrel with h1 | h2
  · have := dirRot_comp hdu h1 hu
    refine ⟨ru + r, ku + k, ?_, ?_⟩
    · have e : ((ru + r : ℤ) : ℝ) * (Real.pi / 3) + ((ku + k : ℤ) : ℝ) * α =
          ((ru : ℝ) * (Real.pi / 3) + (ku : ℝ) * α) + ((r : ℝ) * (Real.pi / 3) + (k : ℝ) * α) := by push_cast; ring
      rw [e]; exact this
    · rw [par_add]; ring
  · have := dirRot_comp hdu (dirRot_symm h2) hu
    refine ⟨ru - r, ku - k, ?_, ?_⟩
    · have e : ((ru - r : ℤ) : ℝ) * (Real.pi / 3) + ((ku - k : ℤ) : ℝ) * α =
          ((ru : ℝ) * (Real.pi / 3) + (ku : ℝ) * α) + -((r : ℝ) * (Real.pi / 3) + (k : ℝ) * α) := by push_cast; ring
      rw [e]; exact this
    · rw [sub_eq_add_neg, par_add, par_neg]; ring

/-- reversing a direction negates the sign. -/
theorem hasPar_neg {α : ℝ} {u₀ u : Plane} {s : ℝ} (hu : u ≠ 0) (t : ℝ) (ht : 0 < t) (h : HasPar α u₀ u s) :
    HasPar α u₀ ((-t) • u) (-s) := by
  have := hasPar_step (α := α) (u₀ := u₀) (u := u) (v := (-t) • u) (s := s) hu 3 0
    (Or.inl (by
      rw [show ((3 : ℤ) : ℝ) * (Real.pi / 3) + ((0 : ℤ) : ℝ) * α = Real.pi by push_cast; ring]
      exact dirRot_antipodal u hu t ht)) h
  rw [par_three] at this
  have e : (-1 : ℝ) * s = -s := by ring
  rw [e] at this
  exact this

/-- the reference vector itself has sign `1`. -/
theorem hasPar_refl (α : ℝ) {u₀ : Plane} (hu : u₀ ≠ 0) : HasPar α u₀ u₀ 1 := by
  refine ⟨0, 0, ?_, par_zero.symm⟩
  have hq := plane_sq_pos u₀ hu
  refine ⟨?_, ?_⟩
  · show Real.cos (((0 : ℤ) : ℝ) * (Real.pi / 3) + ((0 : ℤ) : ℝ) * α) * cross u₀ u₀ =
      Real.sin (((0 : ℤ) : ℝ) * (Real.pi / 3) + ((0 : ℤ) : ℝ) * α) * dot u₀ u₀
    simp [cross, mul_comm]
  · simp only [Int.cast_zero, zero_mul, add_zero, Real.cos_zero, Real.sin_zero, one_mul]
    unfold dot; nlinarith

/-- non-vacuity of the uniqueness statement: some `alpha` not a rational multiple of `pi` exists (`cos alpha = 13/14`, Niven), and the reference vector has a unique sign. -/
theorem hasPar_witness : ∃ (α : ℝ) (u₀ : Plane), (¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) ∧ u₀ ≠ 0 ∧ HasPar α u₀ u₀ 1 := by
  obtain ⟨D, α, hα, -⟩ := lemma42_witness
  refine ⟨α, side (D.tile 0) 0, hα, Erdos634.Laczkovich.L1990H.side_ne_zero _ _, ?_⟩
  exact hasPar_refl α (Erdos634.Laczkovich.L1990H.side_ne_zero _ _)

end Erdos634.Draft.Wk22PhiPar

#print axioms Erdos634.Draft.Wk22PhiPar.dirRot_comp
#print axioms Erdos634.Draft.Wk22PhiPar.hasPar_unique
#print axioms Erdos634.Draft.Wk22PhiPar.hasPar_step
#print axioms Erdos634.Draft.Wk22PhiPar.hasPar_neg
#print axioms Erdos634.Draft.Wk22PhiPar.hasPar_witness
