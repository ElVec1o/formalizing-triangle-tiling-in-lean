import Erdos634.Draft.BeesonL85D
import Erdos634.Draft.BeesonL83A

/-!
# Beeson 1206.1974 v7, Lemma 7.2 (ii), BM-L75, STEP R4d(b): vertex cones, parallel vectors, tails on the same ray

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 proof), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`vertex_cone`: `pts k + s ((pts (k+1) - pts k) + (pts (k+2) - pts k))` is interior to the tile for `0 < s < 1/2` (barycentric coordinates `1-2s, s, s`).
`vertex_not_open`: a vertex of a tile is not in the open interior of an edge of the same tile.
`parallel_smul`: `cross w w' = 0`, `w != 0` gives `w' = t w`.
`tail_same_ray`: two internal segments `XY`, `X'Y` with `X' = Y + t (X - Y)`, `t > 0`, both left-maximal, have `X = X'`.
-/

open Erdos634.Geometry Erdos634.Draft.BeesonL71 Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonL85

variable {N : ℕ}

theorem tri_interior (T : Tri) : interior T.carrier = {x | ∀ i, 0 < T.basis.coord i x} := by
  have : T.carrier = convexHull ℝ (Set.range (T.basis : Fin 3 → Plane)) := rfl
  rw [this]
  exact AffineBasis.interior_convexHull T.basis

theorem vertex_cone (T : Tri) (k : Fin 3) (s : ℝ) (h0 : 0 < s) (h1 : s < 1 / 2) :
    T.pts k + s • ((T.pts (k + 1) - T.pts k) + (T.pts (k + 2) - T.pts k)) ∈ interior T.carrier := by
  rw [tri_interior]
  intro i
  have hP : T.pts k + s • ((T.pts (k + 1) - T.pts k) + (T.pts (k + 2) - T.pts k)) =
      (s • ((T.pts (k + 1) - T.pts k) + (T.pts (k + 2) - T.pts k))) +ᵥ T.pts k := by
    simp [vadd_eq_add, add_comm]
  rw [hP, AffineMap.map_vadd]
  have l1 : (T.basis.coord i).linear (T.pts (k + 1) - T.pts k) =
      T.basis.coord i (T.pts (k + 1)) - T.basis.coord i (T.pts k) := by
    have := (T.basis.coord i).linearMap_vsub (T.pts (k + 1)) (T.pts k)
    simpa using this
  have l2 : (T.basis.coord i).linear (T.pts (k + 2) - T.pts k) =
      T.basis.coord i (T.pts (k + 2)) - T.basis.coord i (T.pts k) := by
    have := (T.basis.coord i).linearMap_vsub (T.pts (k + 2)) (T.pts k)
    simpa using this
  have ce : ∀ i j : Fin 3, T.basis.coord i (T.pts j) = if i = j then 1 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h; simp only [if_true]; exact T.basis.coord_apply_eq _
    · simp only [h, if_false]; exact T.basis.coord_apply_ne h
  have n1 : ∀ k : Fin 3, k ≠ k + 1 := by decide
  have n2 : ∀ k : Fin 3, k ≠ k + 2 := by decide
  have n12 : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide
  have hi3 : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  rw [map_smul, map_add, l1, l2]
  simp only [vadd_eq_add, smul_eq_mul]
  rcases hi3 k i with h | h | h <;> simp [h, ce, n1 k, n2 k, n12 k, (n1 k).symm, (n2 k).symm, (n12 k).symm] <;> nlinarith

theorem vertex_not_open (T : Tri) (k m : Fin 3) (hY : T.pts k ∈ openSegment ℝ (T.pts (m + 1)) (T.pts (m + 2))) : False := by
  obtain ⟨a1, a2, a3⟩ := coords_edge T m hY
  have ce : ∀ i j : Fin 3, T.basis.coord i (T.pts j) = if i = j then 1 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h; simp only [if_true]; exact T.basis.coord_apply_eq _
    · simp only [h, if_false]; exact T.basis.coord_apply_ne h
  have n1 : ∀ k : Fin 3, k ≠ k + 1 := by decide
  have n2 : ∀ k : Fin 3, k ≠ k + 2 := by decide
  have n12 : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide
  have hk3 : ∀ m k : Fin 3, k = m ∨ k = m + 1 ∨ k = m + 2 := by decide
  rcases hk3 m k with h | h | h <;> simp [h, ce, n1 m, n2 m, n12 m, (n1 m).symm, (n2 m).symm, (n12 m).symm] at a1 a2 a3

theorem parallel_smul (w w' : Plane) (hc : cross w w' = 0) (hw : w ≠ 0) : ∃ t : ℝ, w' = t • w := by
  simp only [cross] at hc
  by_cases h0 : w 0 = 0
  · have h1 : w 1 ≠ 0 := by
      intro h1; apply hw; ext i; fin_cases i <;> simp [h0, h1]
    refine ⟨w' 1 / w 1, ?_⟩
    have : w' 0 = 0 := by
      have : w 1 * w' 0 = 0 := by rw [h0] at hc; linarith
      exact (mul_eq_zero.mp this).resolve_left h1
    ext i; fin_cases i
    · simp [this, h0]
    · simp; field_simp
  · refine ⟨w' 0 / w 0, ?_⟩
    ext i; fin_cases i
    · simp; field_simp
    · simp; field_simp; linarith

theorem tail_same_ray (D : Dissection N) {X X' Y : Plane} (h : InternalSeg D X Y) (h' : InternalSeg D X' Y)
    (hl : LeftMax D X Y) (hl' : LeftMax D X' Y) {t : ℝ} (ht : 0 < t) (hX : X' = Y + t • (X - Y)) : X = X' := by
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · exfalso
    apply hl'
    refine ⟨X, h, t, 1 - t, ht, by linarith, by ring, ?_⟩
    rw [hX]; ext i; simp; ring
  · rw [hX]; simp
  · exfalso
    apply hl
    refine ⟨X', h', 1 / t, 1 - 1 / t, by positivity, by
      have : 1 / t < 1 := by rw [div_lt_one ht]; exact hgt
      linarith, by ring, ?_⟩
    rw [hX]; ext i; simp; field_simp; ring

end Erdos634.Draft.BeesonL85

#print axioms Erdos634.Draft.BeesonL85.vertex_cone
#print axioms Erdos634.Draft.BeesonL85.vertex_not_open
#print axioms Erdos634.Draft.BeesonL85.parallel_smul
#print axioms Erdos634.Draft.BeesonL85.tail_same_ray
