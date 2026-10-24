import Erdos634.Draft.LaczFormal1990F1
import Erdos634.CellCoord
import Erdos634.InteriorCoord
import Erdos634.CertCoord
import Erdos634.RegionDissection

/-!
# Laczkovich 1990, Lemma 3 geometry (blocker B1), part F2: the bridge from `Tri` to the real section arithmetic

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3; DCG 48 (2012), Lemma 3.9).

* `coord_eq`: the barycentric coordinates of `Tri` are `N_k / DT`.
* `mem_carrier_iff`, `mem_interior_iff`: carrier and interior in terms of `InT`, `SInT` (F1).
* `reindexTri`, `exists_sorted`: reorder the vertices so that the abscissas are monotone (same carrier).
* `sec_tile`, `sec_tile_empty`: vertical sections of a sorted tile at an abscissa `x ∈ (p0,p2) \ {p1}` (resp. outside).
-/

namespace Erdos634.Laczkovich.L1990F2

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Laczkovich.L1990F1

/-- abscissa of vertex `k`. -/
abbrev px (T : Tri) (k : Fin 3) : ℝ := T.pts k 0
/-- ordinate of vertex `k`. -/
abbrev py (T : Tri) (k : Fin 3) : ℝ := T.pts k 1

/-- twice the signed area, in the notation of F1. -/
noncomputable def DT (T : Tri) : ℝ := Dd (px T 0) (px T 1) (px T 2) (py T 0) (py T 1) (py T 2)

theorem DT_eq_det (T : Tri) : DT T = T.det := by
  unfold DT Dd Tri.det
  simp only [px, py, PiLp.sub_apply]
  ring

theorem DT_ne_zero (T : Tri) : DT T ≠ 0 := by
  rw [DT_eq_det]; exact T.det_ne_zero

/-- the barycentric weights. -/
noncomputable def wN (T : Tri) (z : Plane) : Fin 3 → ℝ :=
  ![N0 (px T 0) (px T 1) (px T 2) (py T 0) (py T 1) (py T 2) (z 0) (z 1) / DT T,
    N1 (px T 0) (px T 1) (px T 2) (py T 0) (py T 1) (py T 2) (z 0) (z 1) / DT T,
    N2 (px T 0) (px T 1) (px T 2) (py T 0) (py T 1) (py T 2) (z 0) (z 1) / DT T]

theorem coord_eq (T : Tri) (z : Plane) (k : Fin 3) : T.basis.coord k z = wN T z k := by
  have hD := DT_ne_zero T
  have hsum : wN T z 0 + wN T z 1 + wN T z 2 = 1 := by
    show _ / DT T + _ / DT T + _ / DT T = 1
    rw [← add_div, ← add_div, N_sum]
    exact div_self hD
  apply Erdos634.Subdivision.Tri.coord_eq_of_combo T z (wN T z) hsum _ k
  have hx := N_x (px T 0) (px T 1) (px T 2) (py T 0) (py T 1) (py T 2) (z 0) (z 1)
  have hy := N_y (px T 0) (px T 1) (px T 2) (py T 0) (py T 1) (py T 2) (z 0) (z 1)
  ext j
  fin_cases j
  · show z 0 = (wN T z 0 • T.pts 0 + wN T z 1 • T.pts 1 + wN T z 2 • T.pts 2) 0
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    show z 0 = _ / DT T * px T 0 + _ / DT T * px T 1 + _ / DT T * px T 2
    field_simp
    have e : DT T = Dd (px T 0) (px T 1) (px T 2) (py T 0) (py T 1) (py T 2) := rfl
    rw [e]
    linarith
  · show z 1 = (wN T z 0 • T.pts 0 + wN T z 1 • T.pts 1 + wN T z 2 • T.pts 2) 1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    show z 1 = _ / DT T * py T 0 + _ / DT T * py T 1 + _ / DT T * py T 2
    field_simp
    have e : DT T = Dd (px T 0) (px T 1) (px T 2) (py T 0) (py T 1) (py T 2) := rfl
    rw [e]
    linarith

theorem mem_carrier_iff (T : Tri) (z : Plane) :
    z ∈ T.carrier ↔ InT (px T 0) (px T 1) (px T 2) (py T 0) (py T 1) (py T 2) (z 0) (z 1) := by
  rw [T.carrier_eq_nonneg_coord]
  constructor
  · intro h
    exact ⟨by have := h 0; rwa [coord_eq] at this, by have := h 1; rwa [coord_eq] at this,
      by have := h 2; rwa [coord_eq] at this⟩
  · rintro ⟨a, b, c⟩ i
    show 0 ≤ T.basis.coord i z
    rw [coord_eq]
    fin_cases i
    · exact a
    · exact b
    · exact c

theorem mem_interior_iff (T : Tri) (z : Plane) :
    z ∈ interior T.carrier ↔ SInT (px T 0) (px T 1) (px T 2) (py T 0) (py T 1) (py T 2) (z 0) (z 1) := by
  rw [T.interior_iff_pos_coord]
  constructor
  · intro h
    exact ⟨by have := h 0; rwa [coord_eq] at this, by have := h 1; rwa [coord_eq] at this,
      by have := h 2; rwa [coord_eq] at this⟩
  · rintro ⟨a, b, c⟩ i
    rw [coord_eq]
    fin_cases i
    · exact a
    · exact b
    · exact c

/-! ### Sorting the vertices -/

/-- reorder the vertices of a triangle. -/
def reindexTri (T : Tri) (σ : Equiv.Perm (Fin 3)) : Tri :=
  ⟨T.pts ∘ σ, T.indep.comp_embedding σ.toEmbedding⟩

theorem reindexTri_pts (T : Tri) (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    (reindexTri T σ).pts k = T.pts (σ k) := rfl

theorem carrier_reindexTri (T : Tri) (σ : Equiv.Perm (Fin 3)) :
    (reindexTri T σ).carrier = T.carrier := by
  unfold Tri.carrier reindexTri
  rw [Function.Surjective.range_comp σ.surjective]

theorem exists_sorted (T : Tri) : ∃ σ : Equiv.Perm (Fin 3),
    px (reindexTri T σ) 0 ≤ px (reindexTri T σ) 1 ∧ px (reindexTri T σ) 1 ≤ px (reindexTri T σ) 2 := by
  refine ⟨Tuple.sort (fun i => T.pts i 0), ?_, ?_⟩
  · exact Tuple.monotone_sort (fun i => T.pts i 0) (by decide : (0 : Fin 3) ≤ 1)
  · exact Tuple.monotone_sort (fun i => T.pts i 0) (by decide : (1 : Fin 3) ≤ 2)

/-! ### Sections of a sorted tile -/

/-- **Section of a sorted tile.**  For `p0 < x < p2`, `x ≠ p1`: closed interval, interior positivity, tent length. -/
theorem sec_tile (T : Tri) (h01 : px T 0 ≤ px T 1) (h12 : px T 1 ≤ px T 2) {x : ℝ}
    (hx0 : px T 0 < x) (hx2 : x < px T 2) (hx1 : x ≠ px T 1) :
    ∃ lo hi : ℝ, lo < hi ∧ (∀ y, mkPt x y ∈ T.carrier ↔ lo ≤ y ∧ y ≤ hi) ∧
      (∀ y, lo < y → y < hi → mkPt x y ∈ interior T.carrier) ∧
      hi - lo = tent (px T 0) (px T 1) (px T 2) (|DT T| / (px T 2 - px T 0)) x := by
  obtain ⟨lo, hi, hlt, hiff, hstr, hlen⟩ := sec_exists (q0 := py T 0) (q1 := py T 1) (q2 := py T 2)
    h01 h12 (DT_ne_zero T) hx0 hx2 hx1
  refine ⟨lo, hi, hlt, ?_, ?_, hlen⟩
  · intro y; rw [mem_carrier_iff]; simpa using hiff y
  · intro y h1 h2; rw [mem_interior_iff]; simpa using hstr y h1 h2

/-- outside `[p0,p2]`: empty section. -/
theorem sec_tile_empty (T : Tri) (h01 : px T 0 ≤ px T 1) (h12 : px T 1 ≤ px T 2) {x : ℝ}
    (hx : x < px T 0 ∨ px T 2 < x) (y : ℝ) : mkPt x y ∉ T.carrier := by
  rw [mem_carrier_iff]
  simpa using sec_empty (q0 := py T 0) (q1 := py T 1) (q2 := py T 2) h01 h12 (DT_ne_zero T) hx y

end Erdos634.Laczkovich.L1990F2
