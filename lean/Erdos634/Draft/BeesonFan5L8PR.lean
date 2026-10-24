import Erdos634.Draft.BeesonFan5Straddle

/-!
# VertexFan 5, part 5: Beeson (1206.2229 v4) Lemma 8, fact (D) and its pigeonhole on the segment `PR`, on a real tiling

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 8, facts (B), (D), (E) and "the pigeon-hole argument"),
Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Printed setting: `PR` is the `b` edge of Tile 1 (`gamma` at `R`), lying inside the target; the tiles on the far side of the line `PR`
(the "northwest" tiles) form the chain `lineChain (-f) (-c)`.  Printed (D): if no tile edge along the line contains `R` (and `P`) in
its interior, every such edge lies inside `PR` and none is a `c` edge, as `c > b = |PR|`.  Printed pigeonhole: if no northwest tile
has its `gamma` angle at `P` (printed (B)) or at `R` (printed: "Tile 1 has its `gamma` angle at `R` and `2 gamma > pi`"), the `n`
northwest tiles (each with its `gamma` at an end of its own edge on `PR`) would occupy the `n - 1` interior breakpoints of `PR`, one
to a point: impossible.

`lemma8_pigeonhole_PR` is exactly this, with the printed facts (B) (`hPγ`) and "none at `R`" (`hRγ`) as hypotheses, the
non-straddling hypothesis in the printed vertex form (`hno`), and the `c`-edge exclusion DERIVED from `|PR| = b < c`.

NOT included (see `DELTA_FAN5.tsv`): the derivation of (A), (B), (C), the proof that `hno` follows from (E), and the case tree
(Case 1a-1c, Case 2) that supplies `hRγ`.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.BeesonFan3 MeasureTheory Set

namespace Erdos634.BeesonFan5

variable {N : ℕ}

/-- `gamma > pi/2` makes the side opposite `gamma` the longest: `b < c` (`b = dist (model 0) (model 2)`, `c = dist (model 0) (model 1)`). -/
theorem model_b_lt_c (D : CongruentDissection N) (hγ : Real.pi / 2 < mA D 2) :
    dist (D.model.pts 0) (D.model.pts 2) < dist (D.model.pts 0) (D.model.pts 1) := by
  have hl := EuclideanGeometry.law_cos (D.model.pts 0) (D.model.pts 2) (D.model.pts 1)
  rw [← mA_two] at hl
  have hcos : Real.cos (mA D 2) < 0 := by
    have hlt : mA D 2 < Real.pi := Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.model 2
    exact Real.cos_neg_of_pi_div_two_lt_of_lt hγ (by linarith)
  have hne : D.model.pts 2 ≠ D.model.pts 1 := by
    intro h
    have h1 : (2 : Fin 3) = 1 := D.model.indep.injective h
    exact absurd h1 (by decide)
  have hne0 : D.model.pts 0 ≠ D.model.pts 2 := by
    intro h
    have h1 : (0 : Fin 3) = 2 := D.model.indep.injective h
    exact absurd h1 (by decide)
  have h12 : 0 < dist (D.model.pts 1) (D.model.pts 2) := dist_pos.mpr (fun h => hne h.symm)
  have h02 : 0 < dist (D.model.pts 0) (D.model.pts 2) := dist_pos.mpr hne0
  have : dist (D.model.pts 0) (D.model.pts 2) * dist (D.model.pts 0) (D.model.pts 2)
      < dist (D.model.pts 0) (D.model.pts 1) * dist (D.model.pts 0) (D.model.pts 1) := by
    rw [hl]
    nlinarith [mul_pos h12 h12, mul_neg_of_pos_of_neg (mul_pos h02 h12) hcos]
  have hc : 0 ≤ dist (D.model.pts 0) (D.model.pts 1) := dist_nonneg
  nlinarith

theorem dist_le_of_seg {X Y p q : Plane} (hp : p ∈ segment ℝ X Y) (hq : q ∈ segment ℝ X Y) :
    dist p q ≤ dist X Y := by
  obtain ⟨a, a0, a1, rfl⟩ := seg_param hp
  obtain ⟨b, b0, b1, rfl⟩ := seg_param hq
  rw [dist_param, dist_comm X Y, dist_eq_norm]
  have : |a - b| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  exact mul_le_of_le_one_left (norm_nonneg _) this

theorem f_const_on_segment (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) {X Y : Plane} (hX : f X = c) (hY : f Y = c) :
    segment ℝ X Y ⊆ {y | f y = c} := by
  intro y hy
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  show f (a • X + b • Y) = c
  rw [map_add, map_smul, map_smul, hX, hY, smul_eq_mul, smul_eq_mul, ← add_mul, hab, one_mul]

/-- **Beeson Lemma 8, fact (D) and the pigeonhole on `PR`, real tiling.**  See the module header. -/
theorem lemma8_pigeonhole_PR (D : CongruentDissection N) (hγ : Real.pi / 2 < mA D 2) (i₁ : Fin N) (k₁ : Fin 3)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hP : f ((D.tile i₁).pts k₁) = c) (hR : f ((D.tile i₁).pts (k₁ + 1)) = c)
    (hb : dist ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) = dist (D.model.pts 0) (D.model.pts 2))
    (hint : openSegment ℝ ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) ⊆ interior D.target.carrier)
    (hno : ∀ e ∈ D.lineChain (-f) (-c),
      (D.tile i₁).pts k₁ ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) ∧
      (D.tile i₁).pts (k₁ + 1) ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
    (hPγ : ∀ e ∈ D.lineChain (-f) (-c), (D.tile e.1).edge e.2 ⊆ segment ℝ ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) →
      (D.tile e.1).localAngle ((D.tile i₁).pts k₁) ≠ mA D 2)
    (hRγ : ∀ e ∈ D.lineChain (-f) (-c), (D.tile e.1).edge e.2 ⊆ segment ℝ ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) →
      (D.tile e.1).localAngle ((D.tile i₁).pts (k₁ + 1)) ≠ mA D 2) : False := by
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
  obtain ⟨e, he, hin, hcase⟩ := interior_wall_gamma_end D hγ (-f) (-c) hf' hPR hS hint hwall hNS
  rcases hcase with h | h | h
  · -- a `c` edge inside `PR` would be longer than `b = |PR|`
    have hle : dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) ≤ dist P R :=
      dist_le_of_seg (hin (left_mem_segment _ _ _)) (hin (right_mem_segment _ _ _))
    rw [h, hb] at hle
    exact absurd (model_b_lt_c D hγ) (not_lt.mpr hle)
  · exact hPγ e he hin h
  · exact hRγ e he hin h


/-- **Beeson Lemma 8, Case 1a core (printed): `R` on a side of `ABC`.**  `hRγ` of `lemma8_pigeonhole_PR` is DERIVED: `R` is a boundary
non-corner point, Tile 1 has its `gamma` angle at `R`, and two `gamma` angles (`2 gamma > pi`) do not fit at such a point
(`at_most_one_obtuse`).  Tile 1 lies in `f <= c` (`hle1`) and a far-side chain tile lies in `f >= c`, so they are different tiles. -/
theorem lemma8_case1a_core (D : CongruentDissection N) (hγ : Real.pi / 2 < mA D 2) (i₁ : Fin N) (k₁ : Fin 3)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hP : f ((D.tile i₁).pts k₁) = c) (hR : f ((D.tile i₁).pts (k₁ + 1)) = c)
    (hle1 : ∀ j, f ((D.tile i₁).pts j) ≤ c)
    (hb : dist ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) = dist (D.model.pts 0) (D.model.pts 2))
    (hint : openSegment ℝ ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) ⊆ interior D.target.carrier)
    (hno : ∀ e ∈ D.lineChain (-f) (-c),
      (D.tile i₁).pts k₁ ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) ∧
      (D.tile i₁).pts (k₁ + 1) ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
    (hPγ : ∀ e ∈ D.lineChain (-f) (-c), (D.tile e.1).edge e.2 ⊆ segment ℝ ((D.tile i₁).pts k₁) ((D.tile i₁).pts (k₁ + 1)) →
      (D.tile e.1).localAngle ((D.tile i₁).pts k₁) ≠ mA D 2)
    (hRfront : (D.tile i₁).pts (k₁ + 1) ∈ frontier D.target.carrier)
    (hRnv : (D.tile i₁).pts (k₁ + 1) ∉ Set.range D.target.pts)
    (hγR : (D.tile i₁).localAngle ((D.tile i₁).pts (k₁ + 1)) = mA D 2) : False := by
  refine lemma8_pigeonhole_PR D hγ i₁ k₁ f c hf hP hR hb hint hno hPγ ?_
  intro e he _ hang
  obtain ⟨-, -, hle⟩ := Dissection.mem_lineChain.mp he
  have hne : e.1 ≠ i₁ := by
    intro h
    apply hf
    refine tri_not_on_line (D.tile i₁) f c (fun j => ?_)
    have h1 := hle1 j
    have h2 := hle j
    rw [h] at h2
    simp only [LinearMap.neg_apply] at h2
    linarith
  exact Erdos634.BeesonMap22b.at_most_one_obtuse D.toDissection hRfront hRnv hne
    (by rw [hang]; exact hγ) (by rw [hγR]; exact hγ)

end Erdos634.BeesonFan5

#print axioms Erdos634.BeesonFan5.lemma8_case1a_core
#print axioms Erdos634.BeesonFan5.lemma8_pigeonhole_PR
#print axioms Erdos634.BeesonFan5.model_b_lt_c
