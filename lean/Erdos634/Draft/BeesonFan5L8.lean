import Erdos634.Draft.BeesonFan5Walk
import Erdos634.Draft.BeesonFan3L7

/-!
# VertexFan 5, part 3: Beeson (1206.2229 v4) Lemma 8, the interior-segment tile walk and its pigeonhole

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 8 and the "pigeon-hole argument", facts (A), (D)),
Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

On a real `CongruentDissection`, for a segment `S = [X, Y]` strictly inside the target that is a wall (e.g. a tile edge):

* `interior_wall_walk`: the whole tile edges on one side of `S` lying inside `S` have lengths (each one of the three tile sides)
  summing to `dist X Y`: the tile walk along an INTERIOR segment (the corpus had it only along the three sides).
* `two_angles_le_pi`: two distinct tiles lying in a closed half-plane at a point of its boundary line have angles summing to
  at most `pi` (area comparison in a small ball).
* `interior_wall_gamma_end`: the printed "pigeon-hole argument" of Lemma 8 as a theorem: if `gamma > pi/2`, some edge of the chain
  inside `S` is a `c` edge or has its `gamma` angle at `X` or `Y`.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.BeesonFan3 MeasureTheory Set

namespace Erdos634.BeesonFan5

variable {N : ℕ}

/-- A tile cannot have all three vertices on a line `f = c`, `f ≠ 0`. -/
theorem tri_not_on_line (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (h : ∀ j, f (T.pts j) = c) : f = 0 := by
  apply (T.basis.basisOf 0).ext
  intro j
  rw [AffineBasis.basisOf_apply]
  have hbT : ∀ m : Fin 3, (T.basis : Fin 3 → Plane) m = T.pts m := fun m => rfl
  rw [hbT, hbT, vsub_eq_sub, map_sub, h, h]
  simp

/-- Two distinct chain edges of a line lie on different tiles. -/
theorem chain_tiles_distinct (D : Dissection N) {f : Plane →ₗ[ℝ] ℝ} {c : ℝ} (hf : f ≠ 0)
    {e₁ e₂ : Fin N × Fin 3} (h₁ : e₁ ∈ D.lineChain f c) (h₂ : e₂ ∈ D.lineChain f c) (hne : e₁ ≠ e₂) :
    e₁.1 ≠ e₂.1 := by
  intro heq
  obtain ⟨i, k₁⟩ := e₁
  obtain ⟨i', k₂⟩ := e₂
  simp only at heq
  subst heq
  have hk : k₁ ≠ k₂ := fun h => hne (by rw [h])
  obtain ⟨a1, a2, -⟩ := Dissection.mem_lineChain.mp h₁
  obtain ⟨b1, b2, -⟩ := Dissection.mem_lineChain.mp h₂
  simp only at a1 a2 b1 b2
  apply hf
  refine tri_not_on_line (D.tile i) f c ?_
  have hcase : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → (k₂ = k₁ + 1 ∨ k₂ = k₁ + 2) := by decide
  have hall : ∀ k₁ k₂ j : Fin 3, k₁ ≠ k₂ → (j = k₁ ∨ j = k₁ + 1 ∨ j = k₂ ∨ j = k₂ + 1) := by decide
  intro j
  rcases hall k₁ k₂ j hk with rfl | rfl | rfl | rfl
  · exact a1
  · exact a2
  · exact b1
  · exact b2

/-- **Two tiles in a closed half-plane, at a point of its boundary line.**  The sum of their angles at the point is at most `pi`. -/
theorem two_angles_le_pi (D : Dissection N) {i j : Fin N} (hij : i ≠ j) (F : Plane →ₗ[ℝ] ℝ) (hF : F ≠ 0) (C : ℝ)
    {p : Plane} (hp : F p = C)
    (hi : ∀ y ∈ (D.tile i).carrier, F y ≤ C) (hj : ∀ y ∈ (D.tile j).carrier, F y ≤ C) :
    (D.tile i).localAngle p + (D.tile j).localAngle p ≤ Real.pi := by
  let g : Plane →ᵃ[ℝ] ℝ :=
    { toFun := fun y => C - F y
      linear := -F
      map_vadd' := by intro q v; simp [vadd_eq_add, map_add]; ring }
  have hL : g.linear ≠ 0 := fun h => hF (neg_eq_zero.mp h)
  have hx : g p = 0 := by show C - F p = 0; rw [hp]; ring
  have hgi : ∀ y ∈ (D.tile i).carrier, 0 ≤ g y := fun y hy => by
    show 0 ≤ C - F y; linarith [hi y hy]
  have hgj : ∀ y ∈ (D.tile j).carrier, 0 ≤ g y := fun y hy => by
    show 0 ≤ C - F y; linarith [hj y hy]
  obtain ⟨ri, hri, hvi⟩ := (D.tile i).volume_inter_ball_localAngle p
  obtain ⟨rj, hrj, hvj⟩ := (D.tile j).volume_inter_ball_localAngle p
  set r := min ri rj with hrdef
  have hr : 0 < r := lt_min hri hrj
  have h1 := hvi r hr (min_le_left _ _)
  have h2 := hvj r hr (min_le_right _ _)
  have hdis : AEDisjoint volume ((D.tile i).carrier ∩ Metric.ball p r)
      ((D.tile j).carrier ∩ Metric.ball p r) :=
    MeasureTheory.measure_mono_null (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left)
      (D.aedisjoint hij)
  have hunion := MeasureTheory.measure_union₀
    (((D.tile j).nullMeasurableSet).inter Metric.isOpen_ball.measurableSet.nullMeasurableSet) hdis
  have hsub : ((D.tile i).carrier ∩ Metric.ball p r) ∪ ((D.tile j).carrier ∩ Metric.ball p r)
      ⊆ {y : Plane | 0 ≤ g y} ∩ Metric.ball p r := by
    rintro y (⟨hy, hb⟩ | ⟨hy, hb⟩)
    · exact ⟨hgi y hy, hb⟩
    · exact ⟨hgj y hy, hb⟩
  have hle := MeasureTheory.measure_mono (μ := volume) hsub
  rw [hunion, h1, h2, Erdos634.Geometry.half_ball_area g hL hx hr.le] at hle
  have hai := (D.tile i).localAngle_nonneg p
  have haj := (D.tile j).localAngle_nonneg p
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hle
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  by_contra hcon
  push_neg at hcon
  have hr2 : 0 < r ^ 2 := by positivity
  nlinarith

/-- The three tile side lengths of a real congruent dissection: every tile edge is a model side. -/
theorem edge_len_cases (D : CongruentDissection N) (i : Fin N) (k : Fin 3) :
    dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = dist (D.model.pts 1) (D.model.pts 2) ∨
    dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = dist (D.model.pts 0) (D.model.pts 2) ∨
    dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = dist (D.model.pts 0) (D.model.pts 1) := by
  obtain ⟨σ, hd, -⟩ := cong_data (D.tiles_congruent i)
  rw [hd]
  have hne : σ k ≠ σ (k + 1) := by
    intro h
    have h2 : ∀ m : Fin 3, m ≠ m + 1 := by decide
    exact h2 k (σ.injective h)
  have hp : ∀ x y : Fin 3, x ≠ y → (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by decide
  rcases hp _ _ hne with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
  · exact Or.inl rfl
  · exact Or.inl (dist_comm _ _)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl (dist_comm _ _))
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inr (dist_comm _ _))

/-- **The tile walk along an interior segment, real congruent dissection.**  For a wall segment `[X, Y]` strictly inside the target
and the chain of tile edges on its line (tile on the side `f <= c`), the chain edges lying in `[X, Y]` have lengths `a, b, c` (the
three sides of the model tile) with multiplicities `P, Q, R` and `P a + Q b + R c = dist X Y`, `P + Q + R <= 3 N`. -/
theorem interior_wall_walk (D : CongruentDissection N) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0) {X Y : Plane}
    (hXY : X ≠ Y) (hS : segment ℝ X Y ⊆ {y | f y = c})
    (hint : openSegment ℝ X Y ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ X Y, ∀ i, y ∉ interior (D.tile i).carrier)
    (hNS : ∀ e ∈ D.lineChain f c, ((D.tile e.1).edge e.2 ∩ segment ℝ X Y).Subsingleton ∨
      (D.tile e.1).edge e.2 ⊆ segment ℝ X Y) :
    ∃ P Q R : ℕ, (P : ℝ) * dist (D.model.pts 1) (D.model.pts 2) + (Q : ℝ) * dist (D.model.pts 0) (D.model.pts 2)
      + (R : ℝ) * dist (D.model.pts 0) (D.model.pts 1) = dist X Y ∧ P + Q + R ≤ 3 * N := by
  classical
  obtain ⟨part, -, -, -, hsum⟩ := interior_wall_part D.toDissection f c hf hXY hS hint hwall hNS
  obtain ⟨P, Q, R, hPQR, hcard⟩ := Erdos634.Geometry.sum_three_values part
    (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
    (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2))
    (dist (D.model.pts 0) (D.model.pts 1)) (fun e _ => edge_len_cases D e.1 e.2)
  refine ⟨P, Q, R, by rw [hPQR, hsum], ?_⟩
  have hle : part.card ≤ Fintype.card (Fin N × Fin 3) := Finset.card_le_univ part
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  omega

/-- **Printed Lemma 8, the "pigeon-hole argument" on an interior segment.**  `gamma = mA D 2 > pi/2`.  `[X, Y]` is a wall strictly inside
the target, `f <= c` the side of the chain, and no chain edge straddles `X` or `Y` (`hNS`).  Then some chain edge lying inside `[X, Y]`
is a `c` edge (`dist (model 0) (model 1)`) or has its `gamma` angle at `X` or `Y`. -/
theorem interior_wall_gamma_end (D : CongruentDissection N) (hγ : Real.pi / 2 < mA D 2) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    (hf : f ≠ 0) {X Y : Plane} (hXY : X ≠ Y) (hS : segment ℝ X Y ⊆ {y | f y = c})
    (hint : openSegment ℝ X Y ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ X Y, ∀ i, y ∉ interior (D.tile i).carrier)
    (hNS : ∀ e ∈ D.lineChain f c, ((D.tile e.1).edge e.2 ∩ segment ℝ X Y).Subsingleton ∨
      (D.tile e.1).edge e.2 ⊆ segment ℝ X Y) :
    ∃ e ∈ D.lineChain f c, (D.tile e.1).edge e.2 ⊆ segment ℝ X Y ∧
      (dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = dist (D.model.pts 0) (D.model.pts 1) ∨
        (D.tile e.1).localAngle X = mA D 2 ∨ (D.tile e.1).localAngle Y = mA D 2) := by
  classical
  by_contra H
  push Not at H
  obtain ⟨part, hpc, hin, hdisj, hsum⟩ := interior_wall_part D.toDissection f c hf hXY hS hint hwall hNS
  have hpne : ∀ e : Fin N × Fin 3, (D.tile e.1).pts e.2 ≠ (D.tile e.1).pts (e.2 + 1) := by
    intro e h
    have h1 : e.2 = e.2 + 1 := (D.tile e.1).indep.injective h
    have h2 : ∀ m : Fin 3, m ≠ m + 1 := by decide
    exact h2 _ h1
  have hPm : ∀ e ∈ part, (D.tile e.1).pts e.2 ∈ segment ℝ X Y :=
    fun e he => hin e he (left_mem_segment _ _ _)
  have hQm : ∀ e ∈ part, (D.tile e.1).pts (e.2 + 1) ∈ segment ℝ X Y :=
    fun e he => hin e he (right_mem_segment _ _ _)
  obtain ⟨V, hXV, hYV, hVc, hVe⟩ := part_endpoints hXY part (fun e => (D.tile e.1).pts e.2)
    (fun e => (D.tile e.1).pts (e.2 + 1)) hPm hQm (fun e _ => hpne e) hdisj hsum
  -- the gamma endpoint of each chain edge
  have hg : ∀ e ∈ part, ∃ q : Plane, ((q = (D.tile e.1).pts e.2) ∨ (q = (D.tile e.1).pts (e.2 + 1))) ∧
      (D.tile e.1).localAngle q = mA D 2 := by
    intro e he
    have hH := H e (hpc he) (hin e he)
    rcases gamma_end D e.1 e.2 hH.1 with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  choose! q hqend hqang using hg
  have hqS : ∀ e ∈ part, q e ∈ segment ℝ X Y := by
    intro e he
    rcases hqend e he with h | h
    · rw [h]; exact hPm e he
    · rw [h]; exact hQm e he
  have hqV : ∀ e ∈ part, q e ∈ V := by
    intro e he
    rcases hqend e he with h | h
    · rw [h]; exact (hVe e he).1
    · rw [h]; exact (hVe e he).2
  have hqX : ∀ e ∈ part, q e ≠ X := by
    intro e he h
    have hH := H e (hpc he) (hin e he)
    apply hH.2.1
    rw [← h]; exact hqang e he
  have hqY : ∀ e ∈ part, q e ≠ Y := by
    intro e he h
    have hH := H e (hpc he) (hin e he)
    apply hH.2.2
    rw [← h]; exact hqang e he
  have hinj : Set.InjOn q (part : Set (Fin N × Fin 3)) := by
    intro e₁ h₁ e₂ h₂ heq
    by_contra hne
    have h₁' : e₁ ∈ part := h₁
    have h₂' : e₂ ∈ part := h₂
    have hi12 : e₁.1 ≠ e₂.1 := chain_tiles_distinct D.toDissection hf (hpc h₁') (hpc h₂') hne
    obtain ⟨-, -, hle₁⟩ := Dissection.mem_lineChain.mp (hpc h₁')
    obtain ⟨-, -, hle₂⟩ := Dissection.mem_lineChain.mp (hpc h₂')
    have hline : f (q e₁) = c := hS (hqS e₁ h₁')
    have := two_angles_le_pi D.toDissection hi12 f hf c hline
      ((D.tile e₁.1).carrier_subset_halfplane f c hle₁) ((D.tile e₂.1).carrier_subset_halfplane f c hle₂)
    rw [hqang e₁ h₁', heq, hqang e₂ h₂'] at this
    linarith
  have hmaps : ∀ e ∈ part, q e ∈ (V.erase X).erase Y := by
    intro e he
    exact Finset.mem_erase.mpr ⟨hqY e he, Finset.mem_erase.mpr ⟨hqX e he, hqV e he⟩⟩
  have hcard := Finset.card_le_card_of_injOn q hmaps hinj
  have hc1 : ((V.erase X).erase Y).card = V.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hXY.symm, hYV⟩),
      Finset.card_erase_of_mem hXV]
    omega
  have hne : 0 < part.card := by
    rcases Nat.eq_zero_or_pos part.card with h0 | h0
    · exfalso
      have : part = ∅ := Finset.card_eq_zero.mp h0
      subst this
      simp at hsum
      first | exact hXY hsum | exact hXY hsum.symm
    · exact h0
  have hV2 : 2 ≤ V.card := by
    have : ({X, Y} : Finset Plane) ⊆ V := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hXV
      · exact hYV
    have h2 := Finset.card_le_card this
    rw [Finset.card_pair hXY] at h2
    exact h2
  omega

end Erdos634.BeesonFan5

#print axioms Erdos634.BeesonFan5.interior_wall_walk
#print axioms Erdos634.BeesonFan5.interior_wall_gamma_end
#print axioms Erdos634.BeesonFan5.two_angles_le_pi
