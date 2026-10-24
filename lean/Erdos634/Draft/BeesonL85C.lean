import Erdos634.Draft.BeesonL85B
import Erdos634.Draft.BeesonL84C

/-!
# Beeson 1206.1974 v7, Lemma 7.2 (ii), BM-L75, STEP R4d(a): two links with the same head and non-collinear tails cannot coexist

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 proof: "the in-degree of each node of Gamma_c is at most 1"), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`pivot_cone`: `PivStrong D sigma X Y` (a tile edge on the line `XY` with `Y` in its open interior, the tile on Side 2) gives a tile `i` with `Y + s u` in its interior for ALL small `s > 0`, for every `u` pointing to the tile's side.
`tail_noncollinear`: if `PivStrong D sigma X Y` and `PivStrong D sigma' X' Y` and `X, X', Y` are not collinear then `False` (the two half-discs at `Y` overlap, so the pivot tiles coincide, but a tile cannot have `Y` in the open
interior of two different edge lines).  The collinear cases (same ray: `LeftMax`; opposite rays: clauses (i), (iii)) are NOT in this file.
-/

open Erdos634.Geometry Erdos634.Draft.BeesonL71 Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonL85

variable {N : ℕ}

theorem cross_sub_pt (w a Y : Plane) : cross w (a - Y) = cross w a - cross w Y := by
  have := (crossL w).map_sub a Y
  simpa using this

theorem cone_into_tile (T : Tri) (k : Fin 3) (w u Y : Plane)
    (h0 : cross w (T.pts k - Y) = 0) (h1 : cross w (T.pts (k + 1) - Y) = 0) (h2 : 0 < cross w (T.pts (k + 2) - Y))
    (hY : Y ∈ openSegment ℝ (T.pts k) (T.pts (k + 1))) (hu : 0 < cross w u) :
    ∃ s0 : ℝ, 0 < s0 ∧ ∀ s : ℝ, 0 < s → s ≤ s0 → Y + s • u ∈ interior T.carrier := by
  have hco := Erdos634.LaczMJ.open_coords T k hY
  rw [cross_sub_pt] at h0 h1 h2
  have hfu : 0 < (crossL w) u := by rw [crossL_apply]; exact hu
  exact Erdos634.GLC.hover_of_edge_rel_interior T k (crossL w) (cross w Y)
    (by simpa using (sub_eq_zero.mp h0)) (by simpa using (sub_eq_zero.mp h1)) (by simpa using (sub_pos.mp h2))
    (Z := Y) (u := u) hco.1 hco.2.1 (by simp) hfu

theorem pivot_cone (D : Dissection N) {σ : Bool} {X Y : Plane} (h : PivStrong D σ X Y) :
    ∃ (i : Fin N) (m : Fin 3) (sg : ℝ), (sg = 1 ∨ sg = -1) ∧
      cross (Y - X) ((D.tile i).pts (m + 1) - X) = 0 ∧ cross (Y - X) ((D.tile i).pts (m + 2) - X) = 0 ∧
      Y ∈ openSegment ℝ ((D.tile i).pts (m + 1)) ((D.tile i).pts (m + 2)) ∧
      ∀ u : Plane, 0 < sg * cross (Y - X) u →
        ∃ s0 : ℝ, 0 < s0 ∧ ∀ s : ℝ, 0 < s → s ≤ s0 → Y + s • u ∈ interior (D.tile i).carrier := by
  obtain ⟨i, m, hO, c1, c2, hYs⟩ := h
  have c1' : cross (Y - X) ((D.tile i).pts (m + 1) - X) = 0 := by simpa [crX, crs_toV2] using c1
  have c2' : cross (Y - X) ((D.tile i).pts (m + 2) - X) = 0 := by simpa [crX, crs_toV2] using c2
  have hsub : ∀ (sg : ℝ) (a : Plane), cross (sg • (Y - X)) (a - Y) = sg * cross (Y - X) (a - X) := by
    intro sg a
    rw [cross_smul_left]
    congr 1
    simp only [cross, PiLp.sub_apply]; ring
  have key : ∀ sg : ℝ, (sg = 1 ∨ sg = -1) → 0 < sg * cross (Y - X) ((D.tile i).pts m - X) →
      ∃ (i : Fin N) (m : Fin 3) (sg : ℝ), (sg = 1 ∨ sg = -1) ∧
      cross (Y - X) ((D.tile i).pts (m + 1) - X) = 0 ∧ cross (Y - X) ((D.tile i).pts (m + 2) - X) = 0 ∧
      Y ∈ openSegment ℝ ((D.tile i).pts (m + 1)) ((D.tile i).pts (m + 2)) ∧
      ∀ u : Plane, 0 < sg * cross (Y - X) u →
        ∃ s0 : ℝ, 0 < s0 ∧ ∀ s : ℝ, 0 < s → s ≤ s0 → Y + s • u ∈ interior (D.tile i).carrier := by
    intro sg hsg hC
    refine ⟨i, m, sg, hsg, c1', c2', hYs, fun u hu => ?_⟩
    exact cone_into_tile (D.tile i) (m + 1) (sg • (Y - X)) u Y
      (by rw [hsub, c1']; ring) (by rw [Erdos634.Draft.BeesonL84.fin3_p11, hsub, c2']; ring)
      (by rw [Erdos634.Draft.BeesonL84.fin3_p12, hsub]; exact hC)
      (by rw [Erdos634.Draft.BeesonL84.fin3_p11]; exact hYs) (by rw [cross_smul_left]; exact hu)
  cases σ
  · have : 0 < crX X Y ((D.tile i).pts m) := by simpa [OnSide] using hO
    have h' : 0 < cross (Y - X) ((D.tile i).pts m - X) := by simpa [crX, crs_toV2] using this
    exact key 1 (Or.inl rfl) (by simpa using h')
  · have : crX X Y ((D.tile i).pts m) < 0 := by simpa [OnSide] using hO
    have h' : cross (Y - X) ((D.tile i).pts m - X) < 0 := by simpa [crX, crs_toV2] using this
    exact key (-1) (Or.inr rfl) (by simpa using h')

end Erdos634.Draft.BeesonL85

#print axioms Erdos634.Draft.BeesonL85.pivot_cone
