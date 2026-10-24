import Erdos634.Draft.BeesonFan6Tile0

/-!
# VertexFan 6, part 4: Beeson-Rosu Lemma 31, printed (B) as a theorem: `hPγ` of the closing step

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (2607.23453 v2, Lemma 31, facts (A), (B), (D)), Zhang, Laczkovich, Paliy.  Formalization
debt, not progress on the /goal outcomes.

`hPgamma_31`: no northwest tile with an edge inside `PR` has its `gamma` angle at `P`.  This is the hypothesis `hPγ` of
`BeesonFan6.lemma31_close_side` / `lemma31_close_interior`.  Cases: `P` a corner of the side (printed hypothesis (iii)); otherwise Tile 0
has `gamma` at `P` by fact (A) (`fact_A`), a second tile with `gamma` at `P` would be a second obtuse angle at a boundary non-corner point
(`at_most_one_obtuse`), and the remaining possibility, Tile 0 itself having an edge on `PR`, is excluded by `tile0_not_on_PR` (the printed
proof of (D) overlooks it).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Geometry.Dissection Erdos634.SideWall Erdos634.BeesonFan3

namespace Erdos634.BeesonFan6

variable {N : ℕ}

theorem hPgamma_31 (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3) (hγ : Real.pi / 2 < mA D 2)
    (hnoA : ∀ i, (D.tile i).localAngle (D.target.pts k) ≠ mA D 2)
    (hnoC : ∀ i, (D.tile i).localAngle (D.target.pts (k + 1)) ≠ mA D 2)
    (i₁ : Fin N) (k₁ : Fin 3) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hP : f ((D.tile i₁).pts k₁) = c) (hR : f ((D.tile i₁).pts (k₁ + 1)) = c)
    (hgP : wallFun D.target k ((D.tile i₁).pts k₁) = 0) (hgQ : wallFun D.target k ((D.tile i₁).pts (k₁ + 2)) = 0)
    (hgR : wallFun D.target k ((D.tile i₁).pts (k₁ + 1)) < 0)
    (hγR : (D.tile i₁).localAngle ((D.tile i₁).pts (k₁ + 1)) = mA D 2)
    (hc1 : dist ((D.tile i₁).pts (k₁ + 2)) ((D.tile i₁).pts (k₁ + 2 + 1)) = dist (D.model.pts 0) (D.model.pts 1))
    (hone : ∀ i j, wallFun D.target k ((D.tile i).pts j) = 0 → wallFun D.target k ((D.tile i).pts (j + 1)) = 0 →
      dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) = dist (D.model.pts 0) (D.model.pts 1) → i = i₁ ∧ j = k₁ + 2) :
    ∀ e ∈ D.lineChain (-f) (-c), (D.tile e.1).edge e.2 ⊆ segment ℝ ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) →
      (D.tile e.1).localAngle ((D.tile i₁).pts k₁) ≠ mA D 2 := by
  classical
  intro e he hein hang
  have F6 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  by_cases hPA : (D.tile i₁).pts k₁ = D.target.pts k
  · exact hnoA e.1 (by rw [← hPA]; exact hang)
  by_cases hPC : (D.tile i₁).pts k₁ = D.target.pts (k + 1)
  · exact hnoC e.1 (by rw [← hPC]; exact hang)
  have hgQ' : wallFun D.target k ((D.tile i₁).pts (k₁ + 2 + 1)) = 0 := by rw [F6]; exact hgP
  obtain ⟨i₀, j, hi0, w0, w1, hXj, hγ0, hfr, Q', hQ', hQne, hsb⟩ :=
    fact_A hN D k hγ hnoA hnoC i₁ (k₁ + 2) ⟨hgQ, hgQ'⟩ hone hc1 (X := (D.tile i₁).pts k₁)
      (Or.inr (by rw [F6])) hPA hPC
  have he0 : e.1 = i₀ := by
    by_contra hne
    exact Erdos634.BeesonMap22b.at_most_one_obtuse D.toDissection hfr.1 hfr.2 hne
      (by rw [hang]; exact hγ) (by rw [hγ0]; exact hγ)
  obtain ⟨hl0, hl1, -⟩ := Dissection.mem_lineChain.mp he
  simp only [LinearMap.neg_apply] at hl0 hl1
  subst he0
  refine tile0_not_on_PR D (wallFun D.target k) f c hf i₁ k₁ hP hR hgP hgR hγR e.1 j w0 w1 hXj ?_ e.2
    (by linarith) (by linarith) hein hang
  intro P' hP' hne
  have hQ'' : Q' = (D.tile i₁).pts (k₁ + 2) := by
    rcases hQ' with h | h
    · -- `Q' = pts (k₁+2)`
      exact h
    · exact absurd (by rw [h, F6]) hQne
  rw [← hQ'']
  exact hsb P' hP' hne

end Erdos634.BeesonFan6

#print axioms Erdos634.BeesonFan6.hPgamma_31
