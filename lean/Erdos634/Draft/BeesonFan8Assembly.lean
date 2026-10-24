import Erdos634.Draft.BeesonFan8Line
import Erdos634.Draft.BeesonFan6B
import Erdos634.Draft.BeesonFan6SideA

/-!
# SpokeLabels 8, part 12: Beeson-Rosu Lemma 31, assembly for `Q` not a vertex (printed "neither P nor Q" and Case 2)

NOTE, UNAUDITED.  Credit: Beeson-Rosu Lemma 31, Beeson 1206.2229 Lemma 8, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`lemma31_Qnoncorner`: side `k`, Tile 1 `(i₁, k₁)` with its `c` edge `(pts (k₁+2), pts k₁) = (Q, P)` on the side (the unique one: `hone`), `R = pts (k₁+1)`, `beta` at `Q`, `Q` not a vertex of
the target, `a < b < c`, `gamma > pi/2`, `alpha/beta` irrational, no `gamma` at the corners of the side (iii): `False`.  (The printed contradiction "only one c edge"; `P` may be a corner.)
Route: fact (A) gives Tile 3; `neighbor_identity` puts `R` in an open edge of Tile 4; `factC_noncorner` shows `R` is interior; `hPgamma_31` is the printed (B); `lemma31_close_interior`
closes (printed (D), (E) and the pigeon-hole argument).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.SideWall Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem lemma31_Qnoncorner (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3) (hγ : Real.pi / 2 < mA D 2)
    (hirr : ¬ ∃ q : ℚ, mA D 0 = (q : ℝ) * mA D 1)
    (hnoA : ∀ i, (D.tile i).localAngle (D.target.pts k) ≠ mA D 2)
    (hnoC : ∀ i, (D.tile i).localAngle (D.target.pts (k + 1)) ≠ mA D 2)
    (i₁ : Fin N) (k₁ : Fin 3)
    (hgP : wallFun D.target k ((D.tile i₁).pts k₁) = 0) (hgQ : wallFun D.target k ((D.tile i₁).pts (k₁ + 2)) = 0)
    (hgR : wallFun D.target k ((D.tile i₁).pts (k₁ + 1)) < 0)
    (hone : ∀ i j, wallFun D.target k ((D.tile i).pts j) = 0 → wallFun D.target k ((D.tile i).pts (j + 1)) = 0 →
      dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.model.pts 0) (D.model.pts 1) → i = i₁ ∧ j = k₁ + 2)
    (hc1 : dist ((D.tile i₁).pts (k₁ + 2)) ((D.tile i₁).pts (k₁ + 2 + 1)) = dist (D.model.pts 0) (D.model.pts 1))
    (hβ : (D.tile i₁).localAngle ((D.tile i₁).pts (k₁ + 2)) = mA D 1)
    (hQnc : (D.tile i₁).pts (k₁ + 2) ∉ Set.range D.target.pts)
    (hPfr : (D.tile i₁).pts k₁ ∈ frontier D.target.carrier)
    (hab : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 2))
    (hbc : dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1)) : False := by
  classical
  have e3 : ∀ x : Fin 3, x + 2 + 1 = x := by decide
  have e4 : ∀ x : Fin 3, x + 2 + 2 = x + 1 := by decide
  have hα : 0 < mA D 0 := Erdos634.MarchFlank.cornerAngle_pos D.model 0
  have hβp : 0 < mA D 1 := Erdos634.MarchFlank.cornerAngle_pos D.model 1
  have hsum := mA_sum D
  have hpi := Real.pi_pos
  have h01 : mA D 0 ≠ mA D 1 := fun h => hirr ⟨1, by simp [h]⟩
  have h02 : mA D 0 ≠ mA D 2 := fun h => by linarith
  have h12 : mA D 1 ≠ mA D 2 := fun h => by linarith
  have hac : dist (D.model.pts 1) (D.model.pts 2) ≠ dist (D.model.pts 0) (D.model.pts 1) := by linarith
  have hc1' := hc1
  rw [e3 k₁] at hc1'
  have f3 : ∀ x : Fin 3, x ≠ x + 2 ∧ x + 1 ≠ x + 2 ∧ x ≠ x + 1 := by decide
  have hpa : k₁ ≠ k₁ + 2 := (f3 k₁).1
  have hra : k₁ + 1 ≠ k₁ + 2 := (f3 k₁).2.1
  have hpr : k₁ ≠ k₁ + 1 := (f3 k₁).2.2
  obtain ⟨hαP, hγR, hb⟩ := beta_c_edge D i₁ (k₁ + 2) k₁ (k₁ + 1) hpa hra hpr h01 h02 h12 hβ hc1' hac
  -- the line functional of PR
  obtain ⟨f, c, hf, hfc, hfq⟩ := exists_line_functional (D.tile i₁) (k₁ + 2)
  have hP : f ((D.tile i₁).pts k₁) = c := hfc k₁ hpa
  have hR : f ((D.tile i₁).pts (k₁ + 1)) = c := hfc (k₁ + 1) hra
  have hle1 : ∀ j, f ((D.tile i₁).pts j) ≤ c := by
    intro j
    by_cases hj : j = k₁ + 2
    · rw [hj, hfq]; linarith
    · rw [hfc j hj]
  have hPγ := Erdos634.BeesonFan6.hPgamma_31 hN D k hγ hnoA hnoC i₁ k₁ f c hf hP hR hgP hgQ hgR hγR hc1 hone
  have hcarr : ∀ (i : Fin N) (j : Fin 3), (D.tile i).pts j ∈ D.target.carrier := by
    intro i j; rw [← D.covers]; exact Set.mem_iUnion.mpr ⟨i, pts_mem_carrier _ j⟩
  -- Tile 3 by printed fact (A) at Q
  have hXA : (D.tile i₁).pts (k₁ + 2) ≠ D.target.pts k := fun h => hQnc ⟨k, h.symm⟩
  have hXC : (D.tile i₁).pts (k₁ + 2) ≠ D.target.pts (k + 1) := fun h => hQnc ⟨k + 1, h.symm⟩
  obtain ⟨i3, j3, hi3, hw3a, hw3b, hX3, hang3, ⟨hQfr, hQv⟩, -⟩ :=
    Erdos634.BeesonFan6.fact_A hN D k hγ hnoA hnoC i₁ (k₁ + 2) ⟨hgQ, by rw [e3 k₁]; exact hgP⟩ hone hc1
      (Or.inl rfl) hXA hXC
  have hb3 : ∃ b3 : Fin 3, wallFun D.target k ((D.tile i3).pts b3) = 0 ∧ (D.tile i3).pts b3 ≠ (D.tile i₁).pts (k₁ + 2) := by
    rcases hX3 with h | h
    · refine ⟨j3 + 1, hw3b, fun h' => ?_⟩
      have := (D.tile i3).indep.injective (h'.trans h)
      exact fin3_ne_one j3 this
    · refine ⟨j3, hw3a, fun h' => ?_⟩
      have := (D.tile i3).indep.injective (h'.trans h)
      exact fin3_ne_one j3 this.symm
  obtain ⟨b3, hb3w, hb3Q⟩ := hb3
  have hwc : ∀ y, wallFun D.target k y = 0 → D.target.basis.coord (k + 2) y = 0 := by
    intro y hy
    have : -(D.target.basis.coord (k + 2) y) = 0 := hy
    linarith
  have h0 := hwc _ hgQ
  have hQc := hcarr i₁ (k₁ + 2)
  have hpos : ∀ j, j ≠ k + 2 → 0 < D.target.basis.coord j ((D.tile i₁).pts (k₁ + 2)) := by
    intro j hj
    have hnn : 0 ≤ D.target.basis.coord j ((D.tile i₁).pts (k₁ + 2)) := by
      have := hQc; rw [D.target.carrier_eq_nonneg_coord] at this; exact this j
    rcases hnn.lt_or_eq with h | h
    · exact h
    · exfalso; exact hQnc (vertex_of_two_zero D.target (Ne.symm hj) h0 h.symm)
  have hpr' : (k₁ = k₁ + 2 + 1 ∧ k₁ + 1 = k₁ + 2 + 2) ∨ (k₁ = k₁ + 2 + 2 ∧ k₁ + 1 = k₁ + 2 + 1) :=
    Or.inl ⟨(e3 k₁).symm, (e4 k₁).symm⟩
  have hacl : dist (D.model.pts 1) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1) := by linarith
  have hPcoord := hwc _ hgP
  have hP3coord := hwc _ hb3w
  have hid := neighbor_identity D (k + 2) i₁ i3 hi3.symm (k₁ + 2) k₁ (k₁ + 1) hpr' h0 hpos hQfr hQv hPcoord b3 hP3coord hb3Q
    hβ hang3 hγ hirr hab hacl hc1'
  obtain ⟨z, -, -, -, k', m', hk', hm', hseg⟩ := hid
  have hRc := hcarr i₁ (k₁ + 1)
  have hRint : (D.tile i₁).pts (k₁ + 1) ∈ interior D.target.carrier := by
    by_contra hn
    exact factC_noncorner D (k + 2) i₁ i3 hi3.symm (k₁ + 2) k₁ (k₁ + 1) hpr' h0 hpos hQfr hQv hPcoord b3 hP3coord hb3Q
      hβ hang3 hγ hirr hab hacl hc1' ⟨subset_closure hRc, hn⟩
  have hint : openSegment ℝ ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) ⊆ interior D.target.carrier := by
    rw [openSegment_symm]
    exact D.target.convex.openSegment_interior_closure_subset_interior hRint (subset_closure (hcarr i₁ k₁))
  have hfQ : f ((D.tile z).pts k') = c - 1 := by rw [hk']; exact hfq
  rcases fin3_cases m' k' hm' with h | h
  · have hRk : (D.tile i₁).pts (k₁ + 1) ∈ openSegment ℝ ((D.tile z).pts k') ((D.tile z).pts (k' + 1)) := by
      rw [← h]; exact hseg
    refine Erdos634.BeesonFan6.lemma31_close_interior D hγ i₁ k₁ f c hf hle1 hP hR hb ?_ hPfr hRint hγR z k' hRk ?_ hPγ
    · exact hint
    · rintro ⟨h1, -⟩; rw [hfQ] at h1; linarith
  · have hRk : (D.tile i₁).pts (k₁ + 1) ∈ openSegment ℝ ((D.tile z).pts m') ((D.tile z).pts (m' + 1)) := by
      have : m' + 1 = k' := by rw [h]; exact e3 k'
      rw [this, openSegment_symm]; exact hseg
    have hm1 : m' + 1 = k' := by rw [h]; exact e3 k'
    refine Erdos634.BeesonFan6.lemma31_close_interior D hγ i₁ k₁ f c hf hle1 hP hR hb ?_ hPfr hRint hγR z m' hRk ?_ hPγ
    · exact hint
    · rintro ⟨-, h2⟩; rw [hm1, hfQ] at h2; linarith

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.lemma31_Qnoncorner
