import Mathlib
import Erdos634.Draft.L1990NC2G
import Erdos634.Draft.LaczFormalDCG19Ear100

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- non-convex part NC2-H: witness for `PolyHyp` on the L-hexagon

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Theorem 1; DCG 19 (1998)), Beeson-Zhang.

`PolyHyp` is satisfied by the dissection `DL` of the L-shaped hexagon `hexSet` (three right isosceles tiles): the frontier is the
union of the six edges, the edges meet only in endpoints, every hexagon vertex is a tile vertex, and `hexSet` minus a finite set
is preconnected (`hexSet` is star-shaped about the open unit square).  So the hypotheses of `laczkovich1990_thm1_polygon` are
satisfiable by a genuinely non-convex polygon (a reflex vertex at `(1,1)`).
-/

namespace Erdos634.Laczkovich.L1990NC2

open Set Erdos634.Geometry Erdos634.CertCoord Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4E Erdos634.Draft.LaczFormal4

noncomputable def Pv : Fin 6 → Plane := ![mkPt 0 0, mkPt 2 0, mkPt 2 1, mkPt 1 1, mkPt 1 2, mkPt 0 2]
noncomputable def Qv : Fin 6 → Plane := ![mkPt 2 0, mkPt 2 1, mkPt 1 1, mkPt 1 2, mkPt 0 2, mkPt 0 0]
noncomputable def Nv : Fin 6 → Plane := ![mkPt 0 (-1), mkPt 1 0, mkPt 1 1, mkPt 1 1, mkPt 0 1, mkPt (-1) 0]

theorem not_interior_of_dir {S : Set Plane} {p : Plane} (n : Plane) (h : ∀ t : ℝ, 0 < t → p + t • n ∉ S) :
    p ∉ interior S := by
  intro hp
  have hopen : IsOpen ((fun t : ℝ => p + t • n) ⁻¹' interior S) :=
    isOpen_interior.preimage (by fun_prop)
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => p + t • n) ⁻¹' interior S := by simpa using hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0
  have hmem : (ε / 2) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  exact h (ε / 2) (by linarith) (interior_subset (hball hmem))

theorem mem_seg_mk {x y a b c d t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hx : x = a + t * (c - a)) (hy : y = b + t * (d - b)) :
    mkPt x y ∈ segment ℝ (mkPt a b) (mkPt c d) := by
  refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
  ext i; fin_cases i
  · simp [hx]; ring
  · simp [hy]; ring

theorem seg_ptwise {P Q z : Plane} (h : z ∈ segment ℝ P Q) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = mkPt (P 0 + t * (Q 0 - P 0)) (P 1 + t * (Q 1 - P 1)) := by
  obtain ⟨t, h0, h1, hx, hy⟩ := seg_coords h
  refine ⟨t, h0, h1, ?_⟩
  ext i; fin_cases i
  · simpa using hx
  · simpa using hy

theorem hexA {x y : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 2) (h3 : 0 ≤ y) (h4 : y ≤ 1) : mkPt x y ∈ hexSet := by
  left; simp only [mkPt_zero, mkPt_one]; exact ⟨h1, h2, h3, h4⟩

theorem hexB {x y : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 1) (h3 : 1 ≤ y) (h4 : y ≤ 2) : mkPt x y ∈ hexSet := by
  right; simp only [mkPt_zero, mkPt_one]; exact ⟨h1, h2, h3, h4⟩

theorem seg_in_hex (i : Fin 6) {z : Plane} (hz : z ∈ segment ℝ (Pv i) (Qv i)) : z ∈ hexSet := by
  obtain ⟨t, h0, h1, rfl⟩ := seg_ptwise hz
  rcases le_total t (1 / 2) with ht | ht <;>
  fin_cases i <;>
    first
    | (refine hexA ?_ ?_ ?_ ?_ <;> simp [Pv, Qv] <;> nlinarith)
    | (refine hexB ?_ ?_ ?_ ?_ <;> simp [Pv, Qv] <;> nlinarith)

theorem seg_not_int (i : Fin 6) {z : Plane} (hz : z ∈ segment ℝ (Pv i) (Qv i)) : z ∉ interior hexSet := by
  obtain ⟨t, h0, h1, rfl⟩ := seg_ptwise hz
  refine not_interior_of_dir (Nv i) (fun s hs hmem => ?_)
  fin_cases i <;> simp [Pv, Qv, Nv, hexSet] at hmem ⊢ <;> rcases hmem with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> nlinarith

end Erdos634.Laczkovich.L1990NC2
