import Erdos634.Draft.BeesonFan8Qcorner
import Erdos634.Draft.BeesonFan8FactC
import Erdos634.Draft.BeesonFan3L7

/-!
# SpokeLabels 8, part 17: Beeson-Rosu Lemma 31, final assembly: the side `AC` cannot carry exactly one `c` edge

NOTE, UNAUDITED.  Credit: Beeson-Rosu (2607.23453v3) Lemma 31, Beeson 1206.2229 Lemma 8, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`c_edge_angles`: the endpoints of a `c` edge carry `alpha` and `beta`.
`lemma31_not_unique`: with printed (i) `gamma > pi/2`, (ii) `alpha/beta` irrational, (iii) no `gamma` at the corners of the side `k`, (iv) = `Hyp4`, (v) = `NotSingleEdge`, and `a < b < c`
(the printed w.l.o.g. `alpha < beta` is `a < b`): it is impossible that the tile edge `(i₁, j₁)` is the ONLY `c` edge on the side `k`.  Together with the printed first paragraph
("each side has a c edge") this is "at least two c edges on AC".
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.SideWall Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem c_edge_angles (D : CongruentDissection N) (i : Fin N) (j j' : Fin 3) (hjj : j ≠ j')
    (hc : dist ((D.tile i).pts j) ((D.tile i).pts j') = dist (D.model.pts 0) (D.model.pts 1))
    (hca : dist (D.model.pts 0) (D.model.pts 1) ≠ dist (D.model.pts 1) (D.model.pts 2))
    (hcb : dist (D.model.pts 0) (D.model.pts 1) ≠ dist (D.model.pts 0) (D.model.pts 2)) :
    ((D.tile i).localAngle ((D.tile i).pts j) = mA D 0 ∧ (D.tile i).localAngle ((D.tile i).pts j') = mA D 1) ∨
    ((D.tile i).localAngle ((D.tile i).pts j) = mA D 1 ∧ (D.tile i).localAngle ((D.tile i).pts j') = mA D 0) := by
  obtain ⟨σ, hang, hd⟩ := tile_sigma D i
  have hkk : σ.symm j ≠ σ.symm j' := fun h => hjj (σ.symm.injective h)
  have hdk := hd (σ.symm j) (σ.symm j')
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hc] at hdk
  have hj := hang (σ.symm j)
  have hj' := hang (σ.symm j')
  rw [Equiv.apply_symm_apply] at hj hj'
  generalize σ.symm j = k at *
  generalize σ.symm j' = k' at *
  fin_cases k <;> fin_cases k' <;> simp at hkk hdk hj hj' ⊢
  all_goals first
    | exact Or.inl ⟨hj, hj'⟩
    | exact Or.inr ⟨hj, hj'⟩
    | (exfalso; first
        | exact hcb hdk.symm | exact hca hdk.symm
        | (rw [dist_comm] at hdk; first | exact hcb hdk.symm | exact hca hdk.symm)
        | (have := dist_comm (D.model.pts 2) (D.model.pts 1); first | exact hca (hdk.symm.trans this) | exact hca (this.symm.trans hdk.symm)))


theorem wall_frontier (T : Tri) (k : Fin 3) {Y : Plane} (hY : Y ∈ T.carrier) (h0 : wallFun T k Y = 0) :
    Y ∈ frontier T.carrier := by
  refine ⟨subset_closure hY, fun hint => ?_⟩
  have := (T.mem_interior_iff_coord_pos _).mp hint (k + 2)
  have h' : -(T.basis.coord (k + 2) Y) = 0 := h0
  linarith

/-- **Beeson-Rosu Lemma 31: the side cannot carry exactly one `c` edge.**  `(i₁, j₁)` is a `c` edge on the side `k` (oriented `pts j₁ -> pts (j₁+1)`), and every `c` edge on the side is it. -/
theorem lemma31_not_unique (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3) (hγ : Real.pi / 2 < mA D 2)
    (hirr : ¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1)
    (hnoA : ∀ i, (D.tile i).localAngle (D.target.pts k) ≠ mA D 2)
    (hnoC : ∀ i, (D.tile i).localAngle (D.target.pts (k + 1)) ≠ mA D 2)
    (hv5 : NotSingleEdge D.toDissection k) (hiv4 : Hyp4 D k)
    (i₁ : Fin N) (j₁ : Fin 3)
    (hgQ : wallFun D.target k ((D.tile i₁).pts j₁) = 0) (hgP : wallFun D.target k ((D.tile i₁).pts (j₁ + 1)) = 0)
    (hc1 : dist ((D.tile i₁).pts j₁) ((D.tile i₁).pts (j₁ + 1)) = dist (D.model.pts 0) (D.model.pts 1))
    (hone : ∀ i j, wallFun D.target k ((D.tile i).pts j) = 0 → wallFun D.target k ((D.tile i).pts (j + 1)) = 0 →
      dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.model.pts 0) (D.model.pts 1) → i = i₁ ∧ j = j₁)
    (hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2))
    (hbc : dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1)) : False := by
  classical
  have e3 : ∀ x : Fin 3, x + 2 + 1 = x := by decide
  have e5 : ∀ x : Fin 3, x + 1 + 2 = x := by decide
  obtain ⟨k₁, rfl⟩ : ∃ k₁, j₁ = k₁ + 2 := ⟨j₁ + 1, (e5 j₁).symm⟩
  have hgP' : wallFun D.target k ((D.tile i₁).pts k₁) = 0 := by rw [e3] at hgP; exact hgP
  have hcarr : ∀ (i : Fin N) (j : Fin 3), (D.tile i).pts j ∈ D.target.carrier := by
    intro i j; rw [← D.covers]; exact Set.mem_iUnion.mpr ⟨i, pts_mem_carrier _ j⟩
  have hgR : wallFun D.target k ((D.tile i₁).pts (k₁ + 1)) < 0 := by
    rcases (wallFun_le D.target k (hcarr i₁ (k₁ + 1))).lt_or_eq with h | h
    · exact h
    · exfalso
      apply tile_not_on_coord D.toDissection i₁ (k + 2)
      intro j
      have hwc : ∀ y, wallFun D.target k y = 0 → D.target.basis.coord (k + 2) y = 0 := by
        intro y hy
        have : -(D.target.basis.coord (k + 2) y) = 0 := hy
        linarith
      have hall : ∀ a j : Fin 3, j = a ∨ j = a + 1 ∨ j = a + 2 := by decide
      rcases hall k₁ j with rfl | rfl | rfl
      · exact hwc _ hgP'
      · exact hwc _ h
      · exact hwc _ hgQ
  have hone' : ∀ i j, wallFun D.target k ((D.tile i).pts j) = 0 → wallFun D.target k ((D.tile i).pts (j + 1)) = 0 →
      dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.model.pts 0) (D.model.pts 1) → i = i₁ ∧ j = k₁ + 2 :=
    hone
  have hα : 0 < mA D 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
  have hsum := mA_sum D
  have hpi := Real.pi_pos
  have hca : dist (D.model.pts 0) (D.model.pts 1) ≠ dist (D.model.pts 1) (D.model.pts 2) := by linarith
  have hcb : dist (D.model.pts 0) (D.model.pts 1) ≠ dist (D.model.pts 0) (D.model.pts 2) := by linarith
  have hne' : ∀ x : Fin 3, x + 2 ≠ x + 2 + 1 := by decide
  have hne := hne' k₁
  rcases c_edge_angles D i₁ (k₁ + 2) (k₁ + 2 + 1) hne hc1 hca hcb with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- alpha at the start Q = pts (k₁+2), beta at the end pts k₁
    rw [e3] at h2
    by_cases hQc : (D.tile i₁).pts k₁ ∈ Set.range D.target.pts
    · exact lemma31_Qcorner_end hN D k hγ hirr hnoA hnoC i₁ k₁ hgP' hgQ hgR hone' hc1 h2 hQc hv5 hiv4
        (wall_frontier D.target k (hcarr i₁ _) hgQ) hab hbc
    · have hQnc : (D.tile i₁).pts k₁ ∉ Set.range D.target.pts := hQc
      exact lemma31_Qnoncorner_end hN D k hγ hirr hnoA hnoC i₁ k₁ hgP' hgQ hgR hone' hc1 h2 hQnc
        (wall_frontier D.target k (hcarr i₁ _) hgQ) hab hbc
  · -- beta at the start Q = pts (k₁+2)
    by_cases hQc : (D.tile i₁).pts (k₁ + 2) ∈ Set.range D.target.pts
    · exact lemma31_Qcorner hN D k hγ hirr hnoA hnoC i₁ k₁ hgP' hgQ hgR hone' hc1 h1 hQc hv5 hiv4
        (wall_frontier D.target k (hcarr i₁ _) hgP') hab hbc
    · exact lemma31_Qnoncorner hN D k hγ hirr hnoA hnoC i₁ k₁ hgP' hgQ hgR hone' hc1 h1 hQc
        (wall_frontier D.target k (hcarr i₁ _) hgP') hab hbc



/-- **Beeson-Rosu Lemma 31 (printed form): at least two `c` edges on the side.**  (i)-(v) as in `lemma31_not_unique`; `l7_side` supplies the printed "every side has a `c` edge". -/
theorem lemma31_two_c_edges (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3) (hγ : Real.pi / 2 < mA D 2)
    (hirr : ¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1)
    (hnoA : ∀ i, (D.tile i).localAngle (D.target.pts k) ≠ mA D 2)
    (hnoC : ∀ i, (D.tile i).localAngle (D.target.pts (k + 1)) ≠ mA D 2)
    (hv5 : NotSingleEdge D.toDissection k) (hiv4 : Hyp4 D k)
    (hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2))
    (hbc : dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1)) :
    ∃ (i i' : Fin N) (a a' : Fin 3), (i, a) ≠ (i', a') ∧
      wallFun D.target k ((D.tile i).pts a) = 0 ∧ wallFun D.target k ((D.tile i).pts (a + 1)) = 0 ∧
      dist ((D.tile i).pts a) ((D.tile i).pts (a + 1)) = dist (D.model.pts 0) (D.model.pts 1) ∧
      wallFun D.target k ((D.tile i').pts a') = 0 ∧ wallFun D.target k ((D.tile i').pts (a' + 1)) = 0 ∧
      dist ((D.tile i').pts a') ((D.tile i').pts (a' + 1)) = dist (D.model.pts 0) (D.model.pts 1) := by
  classical
  -- at least one c edge
  have hex : ∃ i a, wallFun D.target k ((D.tile i).pts a) = 0 ∧ wallFun D.target k ((D.tile i).pts (a + 1)) = 0 ∧
      dist ((D.tile i).pts a) ((D.tile i).pts (a + 1)) = dist (D.model.pts 0) (D.model.pts 1) := by
    by_contra hno
    push_neg at hno
    obtain ⟨i, a, -, -, hang⟩ := Erdos634.BeesonFan3.l7_side hN D k hγ (fun i a h1 h2 => hno i a h1 h2)
    rcases hang with h | h
    · exact hnoA i h
    · exact hnoC i h
  obtain ⟨i₁, a₁, h1, h2, h3⟩ := hex
  by_contra hne
  push_neg at hne
  refine lemma31_not_unique hN D k hγ hirr hnoA hnoC hv5 hiv4 i₁ a₁ h1 h2 h3 (fun i j hw1 hw2 hd => ?_) hab hbc
  by_contra hcon
  have hcon' : (i, j) ≠ (i₁, a₁) := fun h => hcon ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
  exact hne i i₁ j a₁ hcon' hw1 hw2 hd h1 h2 h3 |>.elim

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.lemma31_not_unique
#print axioms Erdos634.Draft.BeesonFan.lemma31_two_c_edges
