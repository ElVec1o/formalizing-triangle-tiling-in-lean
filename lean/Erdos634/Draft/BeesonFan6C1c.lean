import Erdos634.Draft.BeesonFan6B

/-!
# VertexFan 6, part 5: Beeson-Rosu Lemma 31, Case 1c, last branch: the edges northwest of `PR` partition `PR` into `a` edges, so `b` is an integer multiple of `a`

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (2607.23453 v2, Lemma 31, Case 1c; hypothesis (iv)), Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed: "By (E) no tile edge along the line `PR` contains `R` in its interior, so the edges of the tiles northwest of `PR` partition `PR`,
and none of them is a `c` edge.  Tile 2 does not have its `b` edge on `PR`.  Hence Tile 2 has its `a` edge on `PR`.  Then every other edge along
`PR` is shorter than `b` and so is an `a` edge, and `b` is an integer multiple of `a`, contrary to (iv)."

`case1c_multiple` is the arithmetic and partition part on a real `CongruentDissection`, with `no chain edge inside PR has length b` (printed:
"Tile 2 does not have its `b` edge on `PR`", which with the partition says no edge does) as the hypothesis `hnob`, and the non-straddling
(printed (E)) in vertex form `hno`.  Conclusion: `b = n a` for a natural `n`; with printed (iv) this is the contradiction.
NOT here: the derivation of `hnob` (printed: a `b` edge on `PR` forces `P = A`, `Q = C`, against (v)).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.BeesonFan3 Erdos634.BeesonFan5 MeasureTheory Set

namespace Erdos634.BeesonFan6

variable {N : ℕ}

theorem case1c_multiple (D : CongruentDissection N) (hγ : Real.pi / 2 < mA D 2) (i₁ : Fin N) (k₁ : Fin 3)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hP : f ((D.tile i₁).pts k₁) = c) (hR : f ((D.tile i₁).pts (k₁ + 1)) = c)
    (hb : dist ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) = dist (D.model.pts 0) (D.model.pts 2))
    (hint : openSegment ℝ ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) ⊆ interior D.target.carrier)
    (hno : ∀ e ∈ D.lineChain (-f) (-c),
      (D.tile i₁).pts k₁ ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) ∧
      (D.tile i₁).pts (k₁ + 1) ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
    (hnob : ∀ e ∈ D.lineChain (-f) (-c),
      (D.tile e.1).edge e.2 ⊆ segment ℝ ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) →
      dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) ≠ dist (D.model.pts 0) (D.model.pts 2)) :
    ∃ n : ℕ, dist (D.model.pts 0) (D.model.pts 2) = (n : ℝ) * dist (D.model.pts 1) (D.model.pts 2) := by
  classical
  set P := (D.tile i₁).pts k₁ with hPdef
  set R := (D.tile i₁).pts (k₁ + 1) with hRdef
  have hPR : P ≠ R := by
    intro h
    have h1 : k₁ = k₁ + 1 := (D.tile i₁).indep.injective h
    have h2 : ∀ m : Fin 3, m ≠ m + 1 := by decide
    exact h2 _ h1
  have hf' : (-f) ≠ 0 := fun h => hf (neg_eq_zero.mp h)
  have hP' : (-f) P = -c := by simp [hP]
  have hR' : (-f) R = -c := by simp [hR]
  have hS : segment ℝ P R ⊆ {y | (-f) y = -c} := f_const_on_segment (-f) (-c) hP' hR'
  have hwall : ∀ y ∈ openSegment ℝ P R, ∀ i, y ∉ interior (D.tile i).carrier := by
    intro y hy
    exact D.toDissection.edge_point_not_interior (openSegment_subset_segment ℝ _ _ hy : y ∈ (D.tile i₁).edge k₁)
  have hNS := hNS_of_vertex D.toDissection (-f) hf' (-c) hPR hP' hR' hno
  obtain ⟨part, hpc, hin, -, hsum⟩ := interior_wall_part D.toDissection (-f) (-c) hf' hPR hS hint hwall hNS
  have hlt := model_b_lt_c D hγ
  have hall : ∀ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = dist (D.model.pts 1) (D.model.pts 2) := by
    intro e he
    rcases edge_len_cases D e.1 e.2 with h | h | h
    · exact h
    · exact absurd h (hnob e (hpc he) (hin e he) |> fun h' => by simpa using h')
    · exfalso
      have hle : dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) ≤ dist P R :=
        dist_le_of_seg (hin e he (left_mem_segment _ _ _)) (hin e he (right_mem_segment _ _ _))
      rw [h, hb] at hle
      exact absurd hlt (not_lt.mpr hle)
  refine ⟨part.card, ?_⟩
  rw [← hb, ← hsum, Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]

/-- **Printed (E), `R` interior with a second `gamma` angle at `R` (Tile 4):** no northwest chain edge has `R` in its interior
(`gamma + gamma + pi > 2 pi`). -/
theorem no_straddle_R_two_gamma (D : CongruentDissection N) (hγ : Real.pi / 2 < mA D 2) (i₁ : Fin N) (k₁ : Fin 3)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0) (hle1 : ∀ j, f ((D.tile i₁).pts j) ≤ c)
    (hRint : (D.tile i₁).pts (k₁ + 1) ∈ interior D.target.carrier)
    (hγR : (D.tile i₁).localAngle ((D.tile i₁).pts (k₁ + 1)) = mA D 2)
    (k : Fin N) (hk : k ≠ i₁) (hkγ : (D.tile k).localAngle ((D.tile i₁).pts (k₁ + 1)) = mA D 2)
    {e : Fin N × Fin 3} (he : e ∈ D.lineChain (-f) (-c)) :
    (D.tile i₁).pts (k₁ + 1) ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) := by
  intro hmem
  have hpj := localAngle_pi_of_open_edge (D.tile e.1) e.2 hmem
  have hlt : mA D 2 < Real.pi := Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.model 2
  have hj1 : e.1 ≠ i₁ := chain_ne_tile1 D.toDissection i₁ f c hf hle1 he
  have hjk : e.1 ≠ k := by
    intro h; rw [h, hkγ] at hpj; linarith
  have h3 := Erdos634.BeesonMap33.three_le_total_interior D.toDissection hRint hj1 hjk hk.symm
  rw [hpj, hγR, hkγ] at h3
  linarith

/-- **Lemma 31, Case 1c, last branch, closed:** with `R` interior to the target, Tile 1 and a second tile (Tile 4) both having `gamma` at `R`,
`P` a boundary point, `PR` the `b` edge of Tile 1, no `b` edge inside `PR` (printed, Tile 2) and printed (iv) (`b` not an integer multiple of
`a`): contradiction. -/
theorem case1c_close (D : CongruentDissection N) (hγ : Real.pi / 2 < mA D 2) (i₁ : Fin N) (k₁ : Fin 3)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0) (hle1 : ∀ j, f ((D.tile i₁).pts j) ≤ c)
    (hP : f ((D.tile i₁).pts k₁) = c) (hR : f ((D.tile i₁).pts (k₁ + 1)) = c)
    (hb : dist ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) = dist (D.model.pts 0) (D.model.pts 2))
    (hint : openSegment ℝ ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) ⊆ interior D.target.carrier)
    (hPfr : (D.tile i₁).pts k₁ ∈ frontier D.target.carrier)
    (hRint : (D.tile i₁).pts (k₁ + 1) ∈ interior D.target.carrier)
    (hγR : (D.tile i₁).localAngle ((D.tile i₁).pts (k₁ + 1)) = mA D 2)
    (k : Fin N) (hk : k ≠ i₁) (hkγ : (D.tile k).localAngle ((D.tile i₁).pts (k₁ + 1)) = mA D 2)
    (hnob : ∀ e ∈ D.lineChain (-f) (-c),
      (D.tile e.1).edge e.2 ⊆ segment ℝ ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) →
      dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) ≠ dist (D.model.pts 0) (D.model.pts 2))
    (hiv : ¬ ∃ n : ℕ, dist (D.model.pts 0) (D.model.pts 2) = (n : ℝ) * dist (D.model.pts 1) (D.model.pts 2)) : False :=
  hiv (case1c_multiple D hγ i₁ k₁ f c hf hP hR hb hint
    (fun e he => ⟨no_straddle_P D i₁ k₁ f c hf hle1 hPfr he,
      no_straddle_R_two_gamma D hγ i₁ k₁ f c hf hle1 hRint hγR k hk hkγ he⟩) hnob)

end Erdos634.BeesonFan6

#print axioms Erdos634.BeesonFan6.case1c_multiple
#print axioms Erdos634.BeesonFan6.case1c_close
