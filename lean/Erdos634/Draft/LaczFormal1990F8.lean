import Erdos634.Draft.LaczFormal1990F7
import Erdos634.Draft.LaczFormal1990Z2
import Erdos634.MarchInduction

/-!
# Laczkovich 1990, Lemma 3 geometry (blocker B1), part F8: witness for the vertical-side branches

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3); Beeson-Zhang.

`V` is the rectangle `[0,2] x [0,1]` cut into four triangles (the unit square `sqR` cut along its diagonal, and its translate by
`(1,0)`).  Slopes are `0, 1 ∈ ⊥`; the abscissa `x1 = 1` is strictly between `min = 0` and `max = 2`, and the tile `triA` has a
vertical side on `x = 1` (its vertices `1, 2`).  `lemma3_geometry` gives `Balance ⊥ (absc V) 1` at that abscissa, so the
vertical-side branches are not vacuous.
-/

namespace Erdos634.Laczkovich.L1990F8

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.CertCoord Erdos634.MarchInduction
open Erdos634.Laczkovich.L1990F2 Erdos634.Laczkovich.L1990F3 Erdos634.Laczkovich.L1990F5
open Erdos634.Laczkovich.L1990F6c Erdos634.Laczkovich.L1990N Erdos634.Laczkovich.L1990O Erdos634.Laczkovich.L1990Z
open Erdos634.Laczkovich.L1990A (Balance)

theorem disj_halfspace {A B : Set Plane} (hA : ∀ p ∈ A, p 0 ≤ 1) (hB : ∀ p ∈ B, 1 ≤ p 0) :
    Disjoint (interior A) (interior B) := by
  rw [Set.disjoint_iff]
  rintro z ⟨h1, h2⟩
  let e : Plane := mkPt 1 0
  have hc : Continuous (fun t : ℝ => z + t • e) := by fun_prop
  have hA' : ∀ᶠ t in nhds (0:ℝ), z + t • e ∈ A := by
    have hc0 : Filter.Tendsto (fun t : ℝ => z + t • e) (nhds 0) (nhds z) := by simpa using hc.tendsto 0
    exact hc0.eventually (mem_interior_iff_mem_nhds.1 h1)
  have hB' : ∀ᶠ t in nhds (0:ℝ), z + t • e ∈ B := by
    have hc0 : Filter.Tendsto (fun t : ℝ => z + t • e) (nhds 0) (nhds z) := by simpa using hc.tendsto 0
    exact hc0.eventually (mem_interior_iff_mem_nhds.1 h2)
  obtain ⟨ε, hε, hall⟩ := Metric.eventually_nhds_iff.1 (hA'.and hB')
  have := hall (y := ε / 2) (by rw [Real.dist_eq]; rw [sub_zero, abs_of_pos (by linarith)]; linarith)
  have a1 := hA _ this.1
  have a2 := hB (z + (ε / 2) • e) this.2
  have a3 := hA z (interior_subset h1)
  have a4 := hB z (interior_subset h2)
  simp [e] at a1 a2
  linarith

noncomputable def vt : Fin 4 → Tri :=
  ![triA 1 1 one_ne, triB 1 1 one_ne, translateTri (mkPt 1 0) (triA 1 1 one_ne), translateTri (mkPt 1 0) (triB 1 1 one_ne)]

theorem left_le (T : Tri) (h : T.carrier ⊆ Rect 1 1) : ∀ p ∈ T.carrier, p 0 ≤ 1 := fun p hp => (h hp).2.1

theorem tA_sub : (triA 1 1 one_ne).carrier ⊆ Rect 1 1 := by
  rw [rect_eq_union 1 1 one_pos one_pos one_ne]; exact Set.subset_union_left
theorem tB_sub : (triB 1 1 one_ne).carrier ⊆ Rect 1 1 := by
  rw [rect_eq_union 1 1 one_pos one_pos one_ne]; exact Set.subset_union_right

theorem right_ge (T : Tri) (h : T.carrier ⊆ Rect 1 1) : ∀ p ∈ (translateTri (mkPt 1 0) T).carrier, 1 ≤ p 0 := by
  intro p hp
  rw [translateTri_carrier] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  have := (h hq).1
  simp
  linarith

theorem translate_disj (S T : Tri) (h : Disjoint (interior S.carrier) (interior T.carrier)) :
    Disjoint (interior (translateTri (mkPt 1 0) S).carrier) (interior (translateTri (mkPt 1 0) T).carrier) := by
  rw [translateTri_carrier, translateTri_carrier]
  have e : ∀ X : Set Plane, interior ((fun p => mkPt 1 0 + p) '' X) = (fun p => mkPt 1 0 + p) '' interior X :=
    fun X => ((Homeomorph.addLeft (mkPt 1 0)).image_interior X).symm
  rw [e, e]
  exact (Set.disjoint_image_iff (add_right_injective _)).2 h

/-- the rectangle `[0,2] x [0,1]` as four triangles. -/
noncomputable def V : RegionDissection 4 where
  region := Rect 2 1
  tile := vt
  covers := by
    have hR : Rect 2 1 = Rect 1 1 ∪ (fun p => mkPt 1 0 + p) '' Rect 1 1 := by
      ext z
      simp only [Rect, Set.mem_union, Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        by_cases hz : z 0 ≤ 1
        · exact Or.inl ⟨h1, hz, h3, h4⟩
        · refine Or.inr ⟨z - mkPt 1 0, ?_, by simp⟩
          simp
          refine ⟨by linarith, by linarith, h3, h4⟩
      · rintro (⟨h1, h2, h3, h4⟩ | ⟨q, ⟨h1, h2, h3, h4⟩, rfl⟩)
        · exact ⟨h1, by linarith, h3, h4⟩
        · simp
          refine ⟨by linarith, by linarith, h3, h4⟩
    rw [hR, rect_eq_union 1 1 one_pos one_pos one_ne]
    ext z
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · change z ∈ (translateTri (mkPt 1 0) (triA 1 1 one_ne)).carrier at hi
        rw [translateTri_carrier] at hi
        exact Or.inr (hi.imp fun q hq => ⟨Or.inl hq.1, hq.2⟩)
      · change z ∈ (translateTri (mkPt 1 0) (triB 1 1 one_ne)).carrier at hi
        rw [translateTri_carrier] at hi
        exact Or.inr (hi.imp fun q hq => ⟨Or.inr hq.1, hq.2⟩)
    · rintro ((h | h) | ⟨q, (h | h), rfl⟩)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · refine ⟨2, ?_⟩
        show _ ∈ (translateTri (mkPt 1 0) (triA 1 1 one_ne)).carrier
        rw [translateTri_carrier]; exact ⟨q, h, rfl⟩
      · refine ⟨3, ?_⟩
        show _ ∈ (translateTri (mkPt 1 0) (triB 1 1 one_ne)).carrier
        rw [translateTri_carrier]; exact ⟨q, h, rfl⟩
  interiors_disjoint := by
    have d01 : Disjoint (interior (triA 1 1 one_ne).carrier) (interior (triB 1 1 one_ne).carrier) :=
      sqR.interiors_disjoint (i := 0) (j := 1) (by decide)
    have L : ∀ T : Tri, T.carrier ⊆ Rect 1 1 → ∀ S : Tri, S.carrier ⊆ Rect 1 1 →
        Disjoint (interior T.carrier) (interior (translateTri (mkPt 1 0) S).carrier) :=
      fun T hT S hS => disj_halfspace (left_le T hT) (right_ge S hS)
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact d01
    · exact L _ tA_sub _ tA_sub
    · exact L _ tA_sub _ tB_sub
    · exact d01.symm
    · exact absurd rfl hij
    · exact L _ tB_sub _ tA_sub
    · exact L _ tB_sub _ tB_sub
    · exact (L _ tA_sub _ tA_sub).symm
    · exact (L _ tB_sub _ tA_sub).symm
    · exact absurd rfl hij
    · exact translate_disj _ _ d01
    · exact (L _ tA_sub _ tB_sub).symm
    · exact (L _ tB_sub _ tB_sub).symm
    · exact translate_disj _ _ d01.symm
    · exact absurd rfl hij

theorem V_convex : Convex ℝ V.region := by
  show Convex ℝ (Rect 2 1)
  rw [← RectI_eq_Rect 2 1 (by norm_num) one_pos]; exact convex_RectI 2 1

theorem vt_px (i : Fin 4) (k : Fin 3) : px (V.tile i) k ∈ (⊥ : Subfield ℝ) := by
  have h1 : (1 : ℝ) ∈ (⊥ : Subfield ℝ) := Subfield.one_mem _
  have h2 : (2 : ℝ) ∈ (⊥ : Subfield ℝ) := Erdos634.Laczkovich.L1990A.two_mem' _
  have h0 : (0 : ℝ) ∈ (⊥ : Subfield ℝ) := Subfield.zero_mem _
  have h11 : (1 + 1 : ℝ) ∈ (⊥ : Subfield ℝ) := add_mem h1 h1
  fin_cases i <;> fin_cases k <;>
    simp [V, vt, px, translateTri_pts, triA, triB, mkTri_pts, mkPt_zero, h0, h1, h2, h11] <;>
    first | exact h0 | exact h1 | exact h2 | (norm_num; first | exact h0 | exact h1 | exact h2) | skip

theorem vt_py (i : Fin 4) (k : Fin 3) : py (V.tile i) k ∈ (⊥ : Subfield ℝ) := by
  have h1 : (1 : ℝ) ∈ (⊥ : Subfield ℝ) := Subfield.one_mem _
  have h0 : (0 : ℝ) ∈ (⊥ : Subfield ℝ) := Subfield.zero_mem _
  fin_cases i <;> fin_cases k <;>
    simp [V, vt, py, translateTri_pts, triA, triB, mkTri_pts, mkPt_one, h0, h1] <;>
    first | exact h0 | exact h1 | skip

theorem V_slopes : ∀ i, SlopeIn (⊥ : Subfield ℝ) (V.tile i) := by
  intro i j k _
  exact (⊥ : Subfield ℝ).div_mem ((⊥ : Subfield ℝ).sub_mem (vt_py i j) (vt_py i k))
    ((⊥ : Subfield ℝ).sub_mem (vt_px i j) (vt_px i k))

theorem V_absc (x : ℝ) (i : Fin 4) (k : Fin 3) (h : px (V.tile i) k = x) : x ∈ absc V :=
  (mem_absc_iff V x).2 ⟨i, k, h⟩

/-- **Nonvacuity (vertical-side branch)**: `x1 = 1` is strictly inside `(0,2)`, and `Balance ⊥ (absc V) 1` follows. -/
theorem V_balance : Balance (⊥ : Subfield ℝ) (absc V) 1 :=
  lemma3_geometry V V_convex ⊥ V_slopes
    (V_absc 1 0 1 (by simp [V, vt, px, triA, mkTri_pts, mkPt_zero]))
    ⟨0, V_absc 0 0 0 (by simp [V, vt, px, triA, mkTri_pts, mkPt_zero]), by norm_num⟩
    ⟨2, V_absc 2 2 2 (by simp [V, vt, px, translateTri_pts, triA, mkTri_pts, mkPt_zero]; norm_num), by norm_num⟩

/-- the tile `triA` has a vertical side on `x = 1` (vertices 1 and 2). -/
theorem V_vertical_side : px (V.tile 0) 1 = 1 ∧ px (V.tile 0) 2 = 1 := by
  constructor <;> simp [V, vt, px, triA, mkTri_pts, mkPt_zero]

end Erdos634.Laczkovich.L1990F8
