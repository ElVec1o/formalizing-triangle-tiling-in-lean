import Erdos634.Draft.BeesonL85C

/-!
# Beeson 1206.1974 v7, Lemma 7.2 (ii), BM-L75, STEP R4d(a): `tail_noncollinear`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 proof, in-degree at most 1), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`tail_noncollinear`: if `PivStrong D sigma X Y` and `PivStrong D sigma' X' Y` and `cross (Y - X) (Y - X') != 0` (`X, X', Y` not collinear) then `False`.  Proof: both pivot tiles contain `Y + s u` in their
interiors for small `s` and a suitable direction `u`; disjoint interiors force the tiles to be one tile `T`; `Y` lies in the open interior of an edge of `T` on the line `XY` and of an edge on the line `X'Y`; the same edge
(coordinates) would put both lines through two distinct points, hence parallel, a contradiction.
-/

open Erdos634.Geometry Erdos634.Draft.BeesonL71 Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonL85

variable {N : ℕ}

theorem cross_par_of_dir (w w' e : Plane) (hw : cross w e = 0) (hw' : cross w' e = 0) (he : e ≠ 0) :
    cross w w' = 0 := by
  simp only [cross] at *
  have k0 : (w 0 * w' 1 - w 1 * w' 0) * e 0 = 0 := by linear_combination (w' 0) * hw - (w 0) * hw'
  have k1 : (w 0 * w' 1 - w 1 * w' 0) * e 1 = 0 := by linear_combination (w' 1) * hw - (w 1) * hw'
  by_cases h0 : e 0 = 0
  · have h1 : e 1 ≠ 0 := by
      intro h1; apply he; ext i; fin_cases i <;> simp [h0, h1]
    exact (mul_eq_zero.mp k1).resolve_right h1
  · exact (mul_eq_zero.mp k0).resolve_right h0

theorem cross_sub_vec (w a b : Plane) : cross w (a - b) = cross w a - cross w b := by
  have := (crossL w).map_sub a b
  simpa using this

theorem cross_comb (w w' : Plane) (a b : ℝ) :
    cross w (a • w + b • w') = b * cross w w' ∧ cross w' (a • w + b • w') = -a * cross w w' := by
  constructor <;> simp only [cross, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem coords_edge (T : Tri) (m : Fin 3) {Y : Plane} (hY : Y ∈ openSegment ℝ (T.pts (m + 1)) (T.pts (m + 2))) :
    0 < T.basis.coord (m + 1) Y ∧ 0 < T.basis.coord (m + 2) Y ∧ T.basis.coord m Y = 0 := by
  have h := Erdos634.LaczMJ.open_coords T (m + 1) (by rw [Erdos634.Draft.BeesonL84.fin3_p11]; exact hY)
  rw [Erdos634.Draft.BeesonL84.fin3_p11, Erdos634.Draft.BeesonL84.fin3_p12] at h
  exact h

theorem tail_noncollinear (D : Dissection N) {σ σ' : Bool} {X X' Y : Plane} (h : PivStrong D σ X Y)
    (h' : PivStrong D σ' X' Y) (hnc : cross (Y - X) (Y - X') ≠ 0) : False := by
  obtain ⟨i, m, sg, hsg, c1, c2, hY, cone⟩ := pivot_cone D h
  obtain ⟨i', m', sg', hsg', c1', c2', hY', cone'⟩ := pivot_cone D h'
  set w : Plane := Y - X with hw
  set w' : Plane := Y - X' with hw'
  set C : ℝ := cross w w' with hC
  let u : Plane := (-sg' / C) • w + (sg / C) • w'
  have hu1 : cross w u = sg := by
    rw [(cross_comb w w' _ _).1, ← hC]; field_simp
  have hu2 : cross w' u = sg' := by
    rw [(cross_comb w w' _ _).2, ← hC]; field_simp
  have sq : ∀ s : ℝ, (s = 1 ∨ s = -1) → 0 < s * s := by
    intro s hs; rcases hs with rfl | rfl <;> norm_num
  obtain ⟨s0, hs0, hall⟩ := cone u (by rw [hu1]; exact sq _ hsg)
  obtain ⟨s1, hs1, hall'⟩ := cone' u (by rw [hu2]; exact sq _ hsg')
  have hs : 0 < min s0 s1 := lt_min hs0 hs1
  have p1 := hall _ hs (min_le_left _ _)
  have p2 := hall' _ hs (min_le_right _ _)
  by_cases hii : i = i'
  · subst hii
    by_cases hmm : m = m'
    · subst hmm
      have hne : (D.tile i).pts (m + 1) ≠ (D.tile i).pts (m + 2) := by
        intro heq
        have := (D.tile i).indep.injective heq
        exact (by decide : ∀ m : Fin 3, m + 1 ≠ m + 2) m this
      set e : Plane := (D.tile i).pts (m + 1) - (D.tile i).pts (m + 2) with he
      have hene : e ≠ 0 := sub_ne_zero.mpr hne
      have hee : ∀ (Z : Plane), e = ((D.tile i).pts (m + 1) - Z) - ((D.tile i).pts (m + 2) - Z) := by
        intro Z; simp [he]
      have hcw : cross w e = 0 := by
        rw [hee X, cross_sub_vec, c1, c2]; ring
      have hcw' : cross w' e = 0 := by
        rw [hee X', cross_sub_vec, c1', c2']; ring
      exact hnc (cross_par_of_dir w w' e hcw hcw' hene)
    · have hcase : ∀ m m' : Fin 3, m ≠ m' → m = m' + 1 ∨ m = m' + 2 := by decide
      obtain ⟨a1, a2, a3⟩ := coords_edge (D.tile i) m hY
      obtain ⟨b1, b2, b3⟩ := coords_edge (D.tile i) m' hY'
      rcases hcase m m' hmm with e | e
      · rw [e] at a3; linarith
      · rw [e] at a3; linarith
  · exact Set.disjoint_left.mp (D.interiors_disjoint hii) p1 p2

end Erdos634.Draft.BeesonL85

#print axioms Erdos634.Draft.BeesonL85.tail_noncollinear
