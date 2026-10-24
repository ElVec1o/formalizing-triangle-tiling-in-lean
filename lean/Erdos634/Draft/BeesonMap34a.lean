import Erdos634.Draft.LaczFormalL5
import Erdos634.Draft.LaczFormal9j
import Erdos634.Draft.LaczFormalL6Wit2
import Erdos634.Draft.LaczFormalL2a

/-!
# Beeson (arXiv 1206.1974 v7) Table 1 / Theorem 3.1  =  Beeson-Rosu (arXiv 2607.23453 v2) Table 3 / Theorem 7,
# in FULL (commensurable + incommensurable halves), and Beeson Lemma 7.7 from it.

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Thm 3.1 and Lemma 7.7), Beeson-Rosu (Thm 7), M. Laczkovich
(Combinatorica 10 (1990) Thms 4.1, 2.4; Discrete Math. 140 (1995) Thms 5.1, 5.3, from which Beeson assembles the table),
Beeson-Zhang.  Formalization debt, not progress on the /goal outcomes.

IDENTIFICATION (LACZ_TABLES_NOTES.md): "Table 1" (Beeson Iso) and "Table 3" (Beeson-Rosu) are the SAME seven-line table, Beeson's own
assembly (not a table printed by Laczkovich) of Laczkovich Thm 4.1 + 5.1 + 5.3 (+ Thm 2.4 of the 1990 paper for lines 5-7).
`table3` states it for a `CongruentDissection` of an isosceles non-equilateral target; line 1 is the angle form of
"similar to T" (`AngSim`; a triangle is determined up to similarity by its angles, and `SimilarTM D -> AngSim D` is proved).
The incommensurable half is `table3_irr` (LaczFormalL5); the commensurable half (only lines 1, 2) is
`thm53_c_classify` (Laczkovich DM140 Thm 5.3 in Lean) + `lemma1a`.
-/

open scoped Classical

namespace Erdos634.BeesonMap34

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.TheoremPConditional Erdos634.Draft.LaczFormal
  Erdos634.Laczkovich9

/-- Line 1: the tile is similar to the target (angle form). -/
def AngSim {N : ℕ} (D : CongruentDissection N) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), ∀ k, D.model.angleAt (σ k) = D.target.angleAt k

theorem angSim_of_similarTM {N : ℕ} {D : CongruentDissection N} (h : SimilarTM D) : AngSim D := by
  obtain ⟨μ, τ, h⟩ := h
  exact ⟨τ, fun k => (h k).1.symm⟩

/-- **The seven-line table** (Beeson Iso Table 1 = Beeson-Rosu Table 3), exactly as printed; `α ∉ ℚπ` in lines 3-7. -/
def Table3 {N : ℕ} (D : CongruentDissection N) : Prop :=
  AngSim D ∨
  (∃ α β : ℝ, TileAngles D α β (Real.pi / 2) ∧ TgtAngles D β β (2 * α)) ∨
  (∃ α β : ℝ, IrrPi α ∧ TileAngles D α β (2 * α) ∧ TgtAngles D α α (Real.pi - 2 * α)) ∨
  (∃ α β : ℝ, IrrPi α ∧ TileAngles D α β (2 * Real.pi / 3) ∧ TgtAngles D α α (Real.pi - 2 * α)) ∨
  (∃ α β : ℝ, IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧ TileAngles D α β (2 * α + β) ∧
      TgtAngles D α α (α + 2 * β)) ∨
  (∃ α β : ℝ, IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧ TileAngles D α β (2 * α + β) ∧
      TgtAngles D β β (3 * α)) ∨
  (∃ α β : ℝ, IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧ TileAngles D α β (2 * α + β) ∧
      TgtAngles D (α + β) (α + β) α)

/-- **Beeson Thm 3.1 / Beeson-Rosu Thm 7 (Table 3), full.** -/
theorem table3 {N : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) (hne : ¬ Equilateral D) :
    Table3 D := by
  by_cases hirr : ∃ k, IrrPi (D.model.angleAt k)
  · rcases table3_irr D hiso hne hirr with h | ⟨α, β, -, h1, h2⟩ | h | h | h | h | h
    · exact Or.inl (angSim_of_similarTM h)
    · exact Or.inr (Or.inl ⟨α, β, h1, h2⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  · have hrat : ∀ k, ∃ q : ℚ, D.model.angleAt k = (q : ℝ) * Real.pi := fun k => by
      by_contra h; exact hirr ⟨k, h⟩
    have hm : CommAngles D.model := (commAngles_iff _).mpr hrat
    have hc : CommAngles D.target := lemma1a D hm
    rcases thm53_c_classify D hne hc with h | ⟨α, j₁, j₂, hj, g1, g2, ht⟩
    · exact Or.inl h
    · refine Or.inr (Or.inl ⟨Real.pi / 2 - α, α, ht.swap, ?_⟩)
      exact tgt_congr3 (tgt_of_two D j₁ j₂ hj α g1 g2) (by ring)

/-! ### Lemma 7.7 -/

theorem tile_sum {N : ℕ} {D : CongruentDissection N} {x y z : ℝ} (h : TileAngles D x y z) :
    x + y + z = Real.pi := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  have hs := angleAt_sum D.model
  have := Equiv.sum_comp σ (fun k => D.model.angleAt k)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
  rw [← h0, ← h1, ← h2]; linarith

theorem fin3_eq : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide

theorem right_mem {N : ℕ} {D : CongruentDissection N} {x y z a b : ℝ} (h : TileAngles D x y z)
    (hr : TileAngles D a b (Real.pi / 2)) : Real.pi / 2 = x ∨ Real.pi / 2 = y ∨ Real.pi / 2 = z := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  obtain ⟨σ', g0, g1, g2⟩ := hr
  obtain ⟨k, hk⟩ := σ.surjective (σ' 2)
  rcases fin3_eq k with rfl | rfl | rfl
  · left; rw [← h0, hk, g2]
  · right; left; rw [← h1, hk, g2]
  · right; right; rw [← h2, hk, g2]

/-- two equal values among three positions. -/
theorem two_eq (f : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (u v w : ℝ) (h0 : f (σ 0) = u) (h1 : f (σ 1) = v)
    (h2 : f (σ 2) = w) (p q : Fin 3) (hpq : p ≠ q) (hf : f p = f q) :
    (u = v ∧ f p = u) ∨ (u = w ∧ f p = u) ∨ (v = w ∧ f p = v) := by
  obtain ⟨a, rfl⟩ := σ.surjective p
  obtain ⟨b, rfl⟩ := σ.surjective q
  rcases fin3_eq a with rfl | rfl | rfl <;> rcases fin3_eq b with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hpq
    | (simp only [h0, h1, h2] at hf ⊢; subst hf; simp)

theorem mem_tile {N : ℕ} {D : CongruentDissection N} {x y z : ℝ} (h : TileAngles D x y z) (k : Fin 3) :
    D.model.angleAt k = x ∨ D.model.angleAt k = y ∨ D.model.angleAt k = z := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  obtain ⟨m, hm⟩ := σ.surjective k
  rcases fin3_eq m with rfl | rfl | rfl
  · left; rw [← hm, h0]
  · right; left; rw [← hm, h1]
  · right; right; rw [← hm, h2]

theorem tile_pos {N : ℕ} {D : CongruentDissection N} {x y z : ℝ} (h : TileAngles D x y z) :
    0 < x ∧ 0 < y ∧ 0 < z := by
  obtain ⟨σ, h0, h1, h2⟩ := h
  exact ⟨h0 ▸ Erdos634.MarchFlank.cornerAngle_pos D.model _, h1 ▸ Erdos634.MarchFlank.cornerAngle_pos D.model _,
    h2 ▸ Erdos634.MarchFlank.cornerAngle_pos D.model _⟩

/-- **Beeson 1206.1974 v7, Lemma 7.7 (I-L7.7), from `table3`.**  An isosceles non-equilateral target tiled by a tile
`(alpha, beta, pi/2)`: the base angles (the equal pair of target angles) are `alpha` or `beta`. -/
theorem lemma77 {N : ℕ} (D : CongruentDissection N)
    (hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) (hne : ¬ Equilateral D)
    {α β : ℝ} (ht : TileAngles D α β (Real.pi / 2)) :
    ∀ i j : Fin 3, i ≠ j → D.target.angleAt i = D.target.angleAt j →
      D.target.angleAt i = α ∨ D.target.angleAt i = β := by
  intro i j hij hij'
  have hpi := Real.pi_pos
  have hs := tile_sum ht
  obtain ⟨pα, pβ, -⟩ := tile_pos ht
  rcases table3 D hiso hne with ⟨τ, hτ⟩ | ⟨a, b, hab, htg⟩ | ⟨a, b, ha, h1, -⟩ | ⟨a, b, ha, h1, -⟩ |
    ⟨a, b, ha, hr, h1, -⟩ | ⟨a, b, ha, hr, h1, -⟩ | ⟨a, b, ha, hr, h1, -⟩
  · obtain ⟨σ, h0, h1, h2⟩ := ht
    have := two_eq D.model.angleAt σ α β (Real.pi / 2) h0 h1 h2 (τ i) (τ j) (τ.injective.ne hij)
      (by rw [hτ i, hτ j]; exact hij')
    rw [← hτ i]
    rcases this with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr h
  · obtain ⟨ρ, r0, r1, r2⟩ := htg
    have hx := two_eq D.target.angleAt ρ b b (2 * a) r0 r1 r2 i j hij hij'
    have hxb : D.target.angleAt i = b := by
      rcases hx with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
    rw [hxb]
    have hs' := tile_sum hab
    have m1 := mem_tile hab
    -- α is a tile angle of the second description
    obtain ⟨σ, h0, h1, h2⟩ := ht
    have hA := m1 (σ 0); have hB := m1 (σ 1)
    rw [h0] at hA; rw [h1] at hB
    rcases hA with hA | hA | hA
    · right; linarith
    · left; exact hA.symm
    · exfalso; linarith
  · exfalso
    have := right_mem h1 ht
    have hs' := tile_sum h1
    rcases this with h | h | h
    · exact ha ⟨1 / 2, by push_cast; linarith⟩
    · exact ha ⟨1 / 6, by push_cast; linarith⟩
    · exact ha ⟨1 / 4, by push_cast; linarith⟩
  · exfalso
    have := right_mem h1 ht
    have hs' := tile_sum h1
    rcases this with h | h | h
    · exact ha ⟨1 / 2, by push_cast; linarith⟩
    · exact ha ⟨-1 / 6, by push_cast; linarith⟩
    · linarith
  · exfalso
    have := right_mem h1 ht
    rcases this with h | h | h
    · exact ha ⟨1 / 2, by push_cast; linarith⟩
    · exact ha ⟨0, by push_cast; linarith⟩
    · exact ha ⟨0, by push_cast; linarith⟩
  · exfalso
    have := right_mem h1 ht
    rcases this with h | h | h
    · exact ha ⟨1 / 2, by push_cast; linarith⟩
    · exact ha ⟨0, by push_cast; linarith⟩
    · exact ha ⟨0, by push_cast; linarith⟩
  · exfalso
    have := right_mem h1 ht
    rcases this with h | h | h
    · exact ha ⟨1 / 2, by push_cast; linarith⟩
    · exact ha ⟨0, by push_cast; linarith⟩
    · exact ha ⟨0, by push_cast; linarith⟩

/-! ### Witnesses -/

/-- `table3` has a real instance: the certified 44-tiling (line 6), hypotheses of `table3` all satisfied. -/
theorem table3_witness : ∃ (N : ℕ) (D : CongruentDissection N),
    (∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) ∧ ¬ Equilateral D ∧ Table3 D := by
  obtain ⟨N, D, hiso, hne, -⟩ := table3_irr_witness
  exact ⟨N, D, hiso, hne, table3 D hiso hne⟩

/-- Real tiling for `lemma77` (commensurable half): the 30-30-120 triangle `TM3` cut by its altitude into two
`(pi/6, pi/3, pi/2)` tiles (`N = 2`, `thm53_c_isosceles`).  Hypotheses of `lemma77` hold; the conclusion
is that the base angle `pi/6` is the tile angle `alpha`. -/
theorem lemma77_witness : ∃ (D : CongruentDissection 2),
    (∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j) ∧ ¬ Equilateral D ∧
    ∃ α β : ℝ, TileAngles D α β (Real.pi / 2) ∧
      ∀ i j : Fin 3, i ≠ j → D.target.angleAt i = D.target.angleAt j →
        D.target.angleAt i = α ∨ D.target.angleAt i = β := by
  have hpi := Real.pi_pos
  obtain ⟨a0, a1, a2⟩ := TM3_angles
  have o0 := TM3_opp0
  have o1 := TM3_opp1
  have hd : dist (TM3.pts 2) (TM3.pts 0) = dist (TM3.pts 2) (TM3.pts 1) := by
    have e1 : TM3.oppLen 1 = dist (TM3.pts 2) (TM3.pts 0) := rfl
    have e0 : TM3.oppLen 0 = dist (TM3.pts 1) (TM3.pts 2) := rfl
    rw [← e1, o1, dist_comm, ← e0, o0]
  have hcomm : CommAngles TM3 := by
    rw [commAngles_iff]; intro k; fin_cases k
    · exact ⟨1 / 6, by simp [a0]; ring⟩
    · exact ⟨1 / 6, by simp [a1]; ring⟩
    · exact ⟨2 / 3, by simp [a2]; ring⟩
  obtain ⟨-, -, ⟨D, hD, hT⟩, -⟩ := thm53_c_isosceles TM3 hd hcomm (by rw [a0]; intro h; linarith)
    (by rw [a0]; intro h; linarith)
  have t0 : D.target.angleAt 0 = Real.pi / 6 := by rw [hD]; exact a0
  have t1 : D.target.angleAt 1 = Real.pi / 6 := by rw [hD]; exact a1
  have t2 : D.target.angleAt 2 = 2 * Real.pi / 3 := by rw [hD]; exact a2
  have hne : ¬ Equilateral D := by
    intro hE; have := hE 0; rw [t0] at this; linarith
  have hiso : ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = D.target.angleAt j :=
    ⟨0, 1, by decide, t0.trans t1.symm⟩
  rw [a0] at hT
  exact ⟨D, hiso, hne, _, _, hT, lemma77 D hiso hne hT⟩

end Erdos634.BeesonMap34

#print axioms Erdos634.BeesonMap34.table3
#print axioms Erdos634.BeesonMap34.lemma77
#print axioms Erdos634.BeesonMap34.table3_witness
#print axioms Erdos634.BeesonMap34.lemma77_witness
