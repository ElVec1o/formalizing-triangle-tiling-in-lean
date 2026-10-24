import Erdos634.Draft.BeesonFan5L8PR
import Erdos634.Draft.LaczFormalL6Wit3

/-!
# VertexFan 5, part 6: witness for the interior-segment walk (hypotheses satisfiable)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 8), Laczkovich, Beeson-Rosu, Zhang, Paliy.

The altitude 2-split of the equilateral triangle `(0,0),(6,0),(3,3 sqrt 3)` into two congruent `(30,60,90)` tiles is a real
`CongruentDissection 2` (`LaczFormalL6Wit3`).  Its altitude `X = (3,0)`, `Y = (3, 3 sqrt 3)` is an INTERIOR wall: all hypotheses of
`interior_wall_walk` (`hf`, `hS`, `hint`, `hwall`, `hNS`) hold, the near-side chain `lineChain x 3` is the single edge `[X, Y]` of the
left tile, and the walk equation `P a + Q b + R c = dist X Y` is produced.

NOT witnessed here: `interior_wall_gamma_end` / `lemma8_pigeonhole_PR` need `gamma > pi/2` AND an interior wall.  The only obtuse
real dissection in the corpus with a witness file is the one-tile `wit7D` (`BeesonFan3L7Wit`), which has no interior wall; the
28 and 44 tilings (`Tiling44Bridge.dissection`) would need a per-edge `hno`/`hint` check over 44 tiles, not done.
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal Erdos634.Draft.CentroidSplit MeasureTheory Set

namespace Erdos634.BeesonFan5

/-- The coordinate functional `x`. -/
noncomputable def fx : Plane →ₗ[ℝ] ℝ where
  toFun := fun p => p 0
  map_add' := by intro p q; simp
  map_smul' := by intro c p; simp

theorem fx_apply (p : Plane) : fx p = p 0 := rfl

theorem fx_ne_zero : fx ≠ 0 := by
  intro h
  have := congrArg (fun g : Plane →ₗ[ℝ] ℝ => g (mkPt 1 0)) h
  simp [fx_apply] at this

theorem exists_wit5D : ∃ D : CongruentDissection 2,
    D.target = TT3 ∧ D.model = P0 ∧ D.tile 0 = P0 ∧ D.tile 1 = P1 := by
  have hs := halve_split TT3 P0 P1
    (by show mkPt (0 : ℝ) 0 = mkPt 0 0; rfl) (by rw [mid_eq]; rfl)
    (by show mkPt (3 : ℝ) (3 * Real.sqrt 3) = mkPt 3 (3 * Real.sqrt 3); rfl)
    (by show mkPt (6 : ℝ) 0 = mkPt 6 0; rfl) (by rw [mid_eq]; rfl)
    (by show mkPt (3 : ℝ) (3 * Real.sqrt 3) = mkPt 3 (3 * Real.sqrt 3); rfl)
  obtain ⟨hcov, hdis⟩ := hs
  have c1 : P1.Congruent P0 :=
    SssCongruent.congruent_of_dist_three (by rw [P1_d01, P0_d01]) (by rw [P1_d12, P0_d12])
      (by rw [P1_d20, P0_d20])
  refine ⟨⟨⟨TT3, ![P0, P1], ?_, ?_⟩, P0, ?_⟩, rfl, rfl, rfl, rfl⟩
  · rw [← hcov]
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hdis | exact hdis.symm
  · intro i; fin_cases i
    · exact Tri.Congruent.refl P0
    · exact c1

theorem interior_wall_witness :
    ∃ (D : CongruentDissection 2) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (X Y : Plane), f ≠ 0 ∧ X ≠ Y ∧
      segment ℝ X Y ⊆ {y | f y = c} ∧ openSegment ℝ X Y ⊆ interior D.target.carrier ∧
      (∀ y ∈ openSegment ℝ X Y, ∀ i, y ∉ interior (D.tile i).carrier) ∧
      (∀ e ∈ D.lineChain f c, ((D.tile e.1).edge e.2 ∩ segment ℝ X Y).Subsingleton ∨
        (D.tile e.1).edge e.2 ⊆ segment ℝ X Y) ∧
      (∃ e ∈ D.lineChain f c, (D.tile e.1).edge e.2 ⊆ segment ℝ X Y) ∧
      ∃ P Q R : ℕ, (P : ℝ) * dist (D.model.pts 1) (D.model.pts 2) + (Q : ℝ) * dist (D.model.pts 0) (D.model.pts 2)
        + (R : ℝ) * dist (D.model.pts 0) (D.model.pts 1) = dist X Y ∧ P + Q + R ≤ 3 * 2 := by
  obtain ⟨D, hT, hM, h0, h1⟩ := exists_wit5D
  have hX : P0.pts 1 = Mid TT3 := by rw [mid_eq]; rfl
  have hY : P0.pts 2 = TT3.pts 2 := rfl
  have hXY : P0.pts 1 ≠ P0.pts 2 := by
    intro h
    have h1 : (1 : Fin 3) = 2 := P0.indep.injective h
    exact absurd h1 (by decide)
  have hfX : fx (P0.pts 1) = 3 := by
    show (mkPt 3 0) 0 = 3; simp
  have hfY : fx (P0.pts 2) = 3 := by
    show (mkPt 3 (3 * Real.sqrt 3)) 0 = 3; simp
  have hS : segment ℝ (P0.pts 1) (P0.pts 2) ⊆ {y | fx y = 3} := f_const_on_segment fx 3 hfX hfY
  have hint : openSegment ℝ (P0.pts 1) (P0.pts 2) ⊆ interior D.target.carrier := by
    intro z hz
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    rw [hT, Tri.mem_interior_iff_coord_pos]
    have hc : ∀ k, TT3.basis.coord k (a • P0.pts 1 + b • P0.pts 2) = ![a / 2, a / 2, b] k := by
      intro k
      refine Erdos634.Subdivision.Tri.coord_eq_of_combo TT3 _ ![a / 2, a / 2, b]
        (by simp; linarith) ?_ k
      rw [hX, hY]
      unfold Mid
      show a • ((1 / 2 : ℝ) • (TT3.pts 0 + TT3.pts 1)) + b • TT3.pts 2 =
        (a / 2) • TT3.pts 0 + (a / 2) • TT3.pts 1 + b • TT3.pts 2
      module
    intro j
    rw [hc j]
    fin_cases j <;> simp <;> positivity
  have hwall : ∀ y ∈ openSegment ℝ (P0.pts 1) (P0.pts 2), ∀ i, y ∉ interior (D.tile i).carrier := by
    intro y hy
    have hy' : y ∈ (D.tile 0).edge 1 := by
      rw [h0]; exact openSegment_subset_segment ℝ _ _ hy
    exact D.toDissection.edge_point_not_interior hy'
  have hNS : ∀ e ∈ D.lineChain fx 3, ((D.tile e.1).edge e.2 ∩ segment ℝ (P0.pts 1) (P0.pts 2)).Subsingleton ∨
      (D.tile e.1).edge e.2 ⊆ segment ℝ (P0.pts 1) (P0.pts 2) := by
    rintro ⟨i, k⟩ he
    obtain ⟨c1, c2, c3⟩ := Dissection.mem_lineChain.mp he
    simp only at c1 c2 c3
    fin_cases i
    · have e0 : D.tile ⟨0, by norm_num⟩ = P0 := h0
      rw [e0] at c1 c2 c3 ⊢
      fin_cases k
      · exfalso
        simp [fx_apply] at c1
      · right; exact subset_rfl
      · exfalso
        simp [fx_apply] at c2
    · have e1 : D.tile ⟨1, by norm_num⟩ = P1 := h1
      rw [e1] at c1 c2 c3 ⊢
      exfalso
      have h6 := c3 0
      simp [fx_apply] at h6
      norm_num at h6
  have hmem : ((0 : Fin 2), (1 : Fin 3)) ∈ D.lineChain fx 3 := by
    rw [Dissection.mem_lineChain]
    refine ⟨?_, ?_, ?_⟩
    · show fx ((D.tile 0).pts 1) = 3; rw [h0]; exact hfX
    · show fx ((D.tile 0).pts (1 + 1)) = 3; rw [h0]; exact hfY
    · intro j
      show fx ((D.tile 0).pts j) ≤ 3
      rw [h0]
      fin_cases j
      · show (mkPt 0 0) 0 ≤ 3; simp
      · show (mkPt 3 0) 0 ≤ 3; simp
      · show (mkPt 3 (3 * Real.sqrt 3)) 0 ≤ 3; simp
  have hin : (D.tile (0 : Fin 2)).edge 1 ⊆ segment ℝ (P0.pts 1) (P0.pts 2) := by
    rw [h0]; exact subset_rfl
  have hdXY : (P0.pts 1) ≠ (P0.pts 2) := hXY
  obtain ⟨P, Q, R, hPQR, hb⟩ := interior_wall_walk D fx 3 fx_ne_zero hdXY hS hint hwall hNS
  exact ⟨D, fx, 3, P0.pts 1, P0.pts 2, fx_ne_zero, hXY, hS, hint, hwall, hNS,
    ⟨_, hmem, hin⟩, P, Q, R, hPQR, hb⟩

end Erdos634.BeesonFan5

#print axioms Erdos634.BeesonFan5.interior_wall_witness
