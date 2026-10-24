import Mathlib
import Erdos634.Draft.L1990Thm1D

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- part E: edge of a convex hull of finitely many points

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990) 281-306, Theorem 1), Beeson-Zhang.
Formalization debt, not progress on the /goal outcomes.

Part E1 (this file): for `v : Fin M -> Plane` with `interior (convexHull (range v))` nonempty there are two distinct
points `v a, v b` whose segment lies in the frontier of the hull.  This seeds the direction coset when the target is a
convex polygon given by its vertex set (part F).
-/

namespace Erdos634.Laczkovich.L1990T1E

open Erdos634.Geometry

/-- Rotation by a right angle (as a vector with prescribed coordinates). -/
noncomputable def rot90 (w : Plane) : Plane :=
  (-w 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + (w 0) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

@[simp] theorem rot90_zero (w : Plane) : rot90 w 0 = -w 1 := by simp [rot90]
@[simp] theorem rot90_one (w : Plane) : rot90 w 1 = w 0 := by simp [rot90]

theorem sq_pos_of_ne_zero {w : Plane} (hw : w ≠ 0) : 0 < w 0 ^ 2 + w 1 ^ 2 := by
  by_contra h
  apply hw
  have h0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  have h1 : w 1 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
  ext i; fin_cases i <;> simp [h0, h1]

/-- A point on the line `cross w (x - a) = 0` is not interior to a set lying in the closed half-plane `0 <= cross w (x - a)`. -/
theorem not_mem_interior_of_cross (S : Set Plane) (w a : Plane) (hw : w ≠ 0)
    (hS : ∀ x ∈ S, 0 ≤ cross w (x - a)) (p : Plane) (hp : cross w (p - a) = 0) : p ∉ interior S := by
  intro hpi
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hpi
  obtain ⟨ε, hε, hb⟩ := hpi
  have hpos := sq_pos_of_ne_zero hw
  have hne : rot90 w ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : Plane => v 0) h
    have h1 := congrArg (fun v : Plane => v 1) h
    simp at h0 h1
    rw [h0, h1] at hpos
    norm_num at hpos
  have hn : 0 < ‖rot90 w‖ := norm_pos_iff.2 hne
  set δ : ℝ := ε / (2 * ‖rot90 w‖) with hδ
  have hδpos : 0 < δ := by positivity
  have hq : p - δ • rot90 w ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : p - δ • rot90 w - p = -(δ • rot90 w) := by abel
    rw [this, norm_neg, norm_smul, Real.norm_of_nonneg hδpos.le, hδ]
    field_simp
    linarith
  have h := hS _ (hb hq)
  simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, rot90_zero, rot90_one] at h hp
  nlinarith [mul_pos hδpos hpos]

theorem convex_cross_nonneg (s a : Plane) : Convex ℝ {x : Plane | 0 ≤ cross s (x - a)} := by
  intro x hx y hy p q hp hq hpq
  simp only [Set.mem_setOf_eq] at *
  obtain rfl : q = 1 - p := by linarith
  simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at *
  nlinarith [mul_nonneg hp hx, mul_nonneg hq hy]

theorem hull_cross_nonneg {M : ℕ} (v : Fin M → Plane) (s a : Plane) (h : ∀ m, 0 ≤ cross s (v m - a)) :
    ∀ x ∈ convexHull ℝ (Set.range v), 0 ≤ cross s (x - a) := by
  intro x hx
  have : convexHull ℝ (Set.range v) ⊆ {x : Plane | 0 ≤ cross s (x - a)} :=
    convexHull_min (by rintro _ ⟨m, rfl⟩; exact h m) (convex_cross_nonneg s a)
  exact this hx

theorem exists_lexmin {M : ℕ} (hM : 0 < M) (v : Fin M → Plane) :
    ∃ a : Fin M, ∀ m, v a 0 ≤ v m 0 ∧ (v m 0 = v a 0 → v a 1 ≤ v m 1) := by
  haveI : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  classical
  obtain ⟨a0, ha0⟩ := Finite.exists_min (fun m => v m 0)
  obtain ⟨a, haS, ha⟩ := Finset.exists_min_image (Finset.univ.filter fun m => v m 0 = v a0 0)
    (fun m => v m 1) ⟨a0, by simp⟩
  have hax : v a 0 = v a0 0 := by simpa using haS
  refine ⟨a, fun m => ⟨by rw [hax]; exact ha0 m, fun hm => ha m (by simp [hm, hax])⟩⟩

/-- A supporting edge between two points of the family. -/
theorem exists_support_edge {M : ℕ} (v : Fin M → Plane)
    (hint : (interior (convexHull ℝ (Set.range v))).Nonempty) :
    ∃ a b : Fin M, v a ≠ v b ∧ ∀ c, 0 ≤ cross (v b - v a) (v c - v a) := by
  classical
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h
      exfalso
      obtain ⟨p, hp⟩ := hint
      have := interior_subset hp
      rw [Set.range_eq_empty, convexHull_empty] at this
      exact this
    · exact h
  obtain ⟨a, ha⟩ := exists_lexmin hM v
  by_cases hex : ∃ m, v a 0 < v m 0
  · obtain ⟨m0, hm0⟩ := hex
    obtain ⟨b, hbT, hb⟩ := Finset.exists_min_image (Finset.univ.filter fun m => v a 0 < v m 0)
      (fun m => (v m 1 - v a 1) / (v m 0 - v a 0)) ⟨m0, by simpa using hm0⟩
    have hbx : v a 0 < v b 0 := by simpa using hbT
    refine ⟨a, b, ?_, fun c => ?_⟩
    · intro h; rw [h] at hbx; exact lt_irrefl _ hbx
    · simp only [cross, PiLp.sub_apply]
      rcases (ha c).1.lt_or_eq with hlt | heq
      · have := hb c (by simpa using hlt)
        rw [div_le_div_iff₀ (by linarith) (by linarith)] at this
        nlinarith
      · have hy := (ha c).2 heq.symm
        rw [← heq]
        nlinarith
  · push Not at hex
    exfalso
    obtain ⟨p, hp⟩ := hint
    set s : Plane := EuclideanSpace.single (1 : Fin 2) (1 : ℝ) with hs
    have hs0 : s ≠ 0 := by
      intro h; have := congrArg (fun v : Plane => v 1) h; simp [hs] at this
    have hall : ∀ m, v m 0 = v a 0 := fun m => le_antisymm (hex m) (ha m).1
    have h1 := hull_cross_nonneg v s (v a) (fun m => by simp [cross, hs, hall m])
    have h2 := hull_cross_nonneg v (-s) (v a) (fun m => by simp [cross, hs, hall m])
    have hpH := interior_subset hp
    have a1 := h1 p hpH
    have a2 := h2 p hpH
    rw [cross_neg_left] at a2
    exact not_mem_interior_of_cross _ s (v a) hs0 h1 p (le_antisymm (by linarith) a1) hp

/-- **A segment between two points of the family on the frontier of the hull.** -/
theorem exists_hull_edge {M : ℕ} (v : Fin M → Plane)
    (hint : (interior (convexHull ℝ (Set.range v))).Nonempty) :
    ∃ a b : Fin M, v a ≠ v b ∧ segment ℝ (v a) (v b) ⊆ frontier (convexHull ℝ (Set.range v)) := by
  obtain ⟨a, b, hab, hc⟩ := exists_support_edge v hint
  refine ⟨a, b, hab, fun p hp => ?_⟩
  have hpH : p ∈ convexHull ℝ (Set.range v) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (Set.mem_range_self a)) (subset_convexHull ℝ _ (Set.mem_range_self b)) hp
  refine ⟨subset_closure hpH, ?_⟩
  have hw : v b - v a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hp
  obtain rfl : s = 1 - t := by linarith
  refine not_mem_interior_of_cross _ (v b - v a) (v a) hw (hull_cross_nonneg v _ _ hc) _ ?_
  simp only [cross, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

end Erdos634.Laczkovich.L1990T1E

#print axioms Erdos634.Laczkovich.L1990T1E.exists_hull_edge
