import Erdos634.Draft.BeesonL81A

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP 2a: the first bad piece along a wall (`first_bad`), the maximal run (`max_run`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 (i): "let `R` lie on the internal segment containing that edge, as far as possible from `Q`"),
Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`first_bad`: a nonempty finite family of nondegenerate sub-segments `[P i, Q i]` of a segment `[X, Y]` has a member `i` whose nearer endpoint `R` (nearer to `X`) is
minimal: no member lies inside `[X, R]`, and `i` extends beyond `R` in the direction `Y - X`.
`max_run`: for a wall `[X, Y]` and a predicate `Pr` on chain edges (`Pr e` = "`e` is a `c` edge"): there is `R ∈ [X, Y]` such that every chain edge inside `[X, R]` satisfies `Pr`
(the run of `c` edges), and EITHER `R = Y` and every chain edge inside `[X, Y]` satisfies `Pr`, OR a chain edge inside `[X, Y]` with `¬ Pr` starts at `R` and extends beyond `R`
(the shape of Def. 6.1 (iii)).
-/

open Erdos634.Geometry Erdos634.BeesonFan5

namespace Erdos634.Draft.BeesonL81

variable {N : ℕ}

theorem par_le_of_mem_seg {X Y R z : Plane} (hXY : X ≠ Y) (hR : R ∈ segment ℝ X Y) (hz : z ∈ segment ℝ X R) :
    par X Y z ≤ par X Y R := by
  have hR' := eq_lineMap_par hXY hR
  obtain ⟨s, hs0, hs1, rfl⟩ := seg_param hz
  have hr0 := (par_mem hXY hR).1
  have : X + s • (R - X) = X + (s * par X Y R) • (Y - X) := by
    conv_lhs => rw [hR']
    rw [add_sub_cancel_left, smul_smul]
  rw [this, par_lineMap hXY]
  nlinarith

theorem first_bad {ι : Type*} (B : Finset ι) (hB : B.Nonempty) (P Q : ι → Plane) {X Y : Plane} (hXY : X ≠ Y)
    (hP : ∀ i ∈ B, P i ∈ segment ℝ X Y) (hQ : ∀ i ∈ B, Q i ∈ segment ℝ X Y) (hne : ∀ i ∈ B, P i ≠ Q i) :
    ∃ i ∈ B, ∃ R ∈ segment ℝ X Y, ∃ t : ℝ, 0 < t ∧
      ((P i = R ∧ Q i = R + t • (Y - X)) ∨ (Q i = R ∧ P i = R + t • (Y - X))) ∧
      ∀ j ∈ B, ¬ segment ℝ (P j) (Q j) ⊆ segment ℝ X R := by
  set l : ι → ℝ := fun i => min (par X Y (P i)) (par X Y (Q i)) with hl
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image B l hB
  have hPe := eq_lineMap_par hXY (hP i0 hi0)
  have hQe := eq_lineMap_par hXY (hQ i0 hi0)
  have hlt : par X Y (P i0) ≠ par X Y (Q i0) := by
    intro h; apply hne i0 hi0; rw [hPe, hQe, h]
  have hRmem : X + l i0 • (Y - X) ∈ segment ℝ X Y := by
    rcases le_total (par X Y (P i0)) (par X Y (Q i0)) with h | h
    · have : l i0 = par X Y (P i0) := min_eq_left h
      rw [this, ← hPe]; exact hP i0 hi0
    · have : l i0 = par X Y (Q i0) := min_eq_right h
      rw [this, ← hQe]; exact hQ i0 hi0
  have hRpar : par X Y (X + l i0 • (Y - X)) = l i0 := par_lineMap hXY _
  refine ⟨i0, hi0, X + l i0 • (Y - X), hRmem, |par X Y (P i0) - par X Y (Q i0)|, abs_pos.mpr (sub_ne_zero.mpr hlt), ?_, ?_⟩
  · rcases le_total (par X Y (P i0)) (par X Y (Q i0)) with h | h
    · have e : l i0 = par X Y (P i0) := min_eq_left h
      left
      refine ⟨by rw [e]; exact hPe, ?_⟩
      rw [abs_of_nonpos (by linarith), e, hQe]
      conv_lhs => rw [hQe]
      rw [add_assoc, ← add_smul]; congr 2; ring
    · have e : l i0 = par X Y (Q i0) := min_eq_right h
      right
      refine ⟨by rw [e]; exact hQe, ?_⟩
      rw [abs_of_nonneg (by linarith), e]
      conv_lhs => rw [hPe]
      rw [add_assoc, ← add_smul]; congr 2; ring
  · intro j hj hsub
    have h1 := par_le_of_mem_seg hXY hRmem (hsub (left_mem_segment _ _ _))
    have h2 := par_le_of_mem_seg hXY hRmem (hsub (right_mem_segment _ _ _))
    rw [hRpar] at h1 h2
    have h3 := hmin j hj
    have h4 : par X Y (P j) = par X Y (Q j) := by
      simp only [hl, le_min_iff] at h3
      have := min_le_left (par X Y (P j)) (par X Y (Q j))
      have := min_le_right (par X Y (P j)) (par X Y (Q j))
      simp only [hl] at *
      rcases le_total (par X Y (P j)) (par X Y (Q j)) with h | h
      · rw [min_eq_left h] at *; linarith
      · rw [min_eq_right h] at *; linarith
    apply hne j hj
    rw [eq_lineMap_par hXY (hP j hj), eq_lineMap_par hXY (hQ j hj), h4]

end Erdos634.Draft.BeesonL81

#print axioms Erdos634.Draft.BeesonL81.first_bad
