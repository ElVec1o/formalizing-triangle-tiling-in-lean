import Erdos634.Draft.BeesonL81C

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP 2c: some piece of an exact partition of `[X, Y]` starts at `X` (`first_piece`); chain edges overlapping along a ray coincide

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 (i)), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

`first_piece`: pieces `[P i, Q i] ⊆ [X, Y]` of positive length, pairwise meeting in at most a point, total length `dist X Y`: some piece has an endpoint at `X`
(the least left parameter is `0`, by `seg_pred`).  Proof reuses the setup of `BeesonSegWalk.seg_chain_adj`.
`chain_edges_eq_of_ray`: two edges of ONE near chain with an endpoint at `X` and the other endpoint on the same open ray from `X` are the same edge (they overlap in more than a point,
`sameside_edges_subsingleton`).  This is the content of `edge_len_unique` for chain edges, with no fan.
-/

open Erdos634.Geometry MeasureTheory Set Erdos634.BeesonFan5 Erdos634.BeesonSegWalk

namespace Erdos634.Draft.BeesonL81

variable {N : ℕ}

theorem first_piece {ι : Type*} [DecidableEq ι] {X Y : Plane} (hXY : X ≠ Y) (part : Finset ι) (P Q : ι → Plane)
    (hP : ∀ i ∈ part, P i ∈ segment ℝ X Y) (hQ : ∀ i ∈ part, Q i ∈ segment ℝ X Y)
    (hne : ∀ i ∈ part, P i ≠ Q i)
    (hdisj : ∀ i ∈ part, ∀ j ∈ part, i ≠ j → (segment ℝ (P i) (Q i) ∩ segment ℝ (P j) (Q j)).Subsingleton)
    (hsum : ∑ i ∈ part, dist (P i) (Q i) = dist X Y) :
    ∃ i ∈ part, P i = X ∨ Q i = X := by
  classical
  set v : Plane := Y - X with hv
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hXY.symm)
  set a : ι → ℝ := fun i => par X Y (P i) with ha
  set b : ι → ℝ := fun i => par X Y (Q i) with hb
  set l : ι → ℝ := fun i => min (a i) (b i) with hl
  set r : ι → ℝ := fun i => max (a i) (b i) with hr
  have hPe : ∀ i ∈ part, P i = X + a i • v := fun i hi => eq_lineMap_par hXY (hP i hi)
  have hQe : ∀ i ∈ part, Q i = X + b i • v := fun i hi => eq_lineMap_par hXY (hQ i hi)
  have hab : ∀ i ∈ part, a i ≠ b i := by
    intro i hi h
    apply hne i hi
    rw [hPe i hi, hQe i hi, h]
  have hbnd : ∀ i ∈ part, 0 ≤ l i ∧ l i < r i ∧ r i ≤ 1 := by
    intro i hi
    obtain ⟨a0, a1⟩ := par_mem hXY (hP i hi)
    obtain ⟨b0, b1⟩ := par_mem hXY (hQ i hi)
    refine ⟨le_min a0 b0, ?_, max_le a1 b1⟩
    rcases lt_or_gt_of_ne (hab i hi) with h | h
    · simp only [hl, hr, min_eq_left h.le, max_eq_right h.le]; exact h
    · simp only [hl, hr, min_eq_right h.le, max_eq_left h.le]; exact h
  have hmem : ∀ i ∈ part, ∀ θ, l i ≤ θ → θ ≤ r i → X + θ • v ∈ segment ℝ (P i) (Q i) := by
    intro i hi θ h1 h2
    rw [hPe i hi, hQe i hi]
    exact mem_seg_between h1 h2
  have hdisj' : ∀ i ∈ part, ∀ j ∈ part, i ≠ j → r i ≤ l j ∨ r j ≤ l i := by
    intro i hi j hj hij
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    have bi := hbnd i hi
    have bj := hbnd j hj
    have hlt : max (l i) (l j) < min (r i) (r j) :=
      max_lt (lt_min bi.2.1 h2) (lt_min h1 bj.2.1)
    have m1 : ∀ θ, max (l i) (l j) ≤ θ → θ ≤ min (r i) (r j) →
        X + θ • v ∈ segment ℝ (P i) (Q i) ∩ segment ℝ (P j) (Q j) := fun θ t1 t2 =>
      ⟨hmem i hi θ ((le_max_left _ _).trans t1) (t2.trans (min_le_left _ _)),
        hmem j hj θ ((le_max_right _ _).trans t1) (t2.trans (min_le_right _ _))⟩
    have := hdisj i hi j hj hij (m1 _ le_rfl hlt.le) (m1 _ hlt.le le_rfl)
    have h3 : (min (r i) (r j) - max (l i) (l j)) • v = 0 := by
      rw [sub_smul]; exact sub_eq_zero.mpr (add_left_cancel this).symm
    rcases smul_eq_zero.mp h3 with h4 | h4
    · linarith
    · exact absurd h4 (norm_pos_iff.mp hvn)
  have hlen : ∑ i ∈ part, (r i - l i) = 1 := by
    have h1 : ∀ i ∈ part, dist (P i) (Q i) = (r i - l i) * ‖v‖ := by
      intro i hi
      rw [hPe i hi, hQe i hi, dist_param]
      simp only [hl, hr, max_sub_min_eq_abs', hv]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul] at hsum
    have h2 : dist X Y = ‖v‖ := by rw [dist_comm, dist_eq_norm]
    rw [h2] at hsum
    exact (mul_left_eq_self₀.mp hsum).resolve_right hvn.ne'
  have hend : ∀ j ∈ part, (X + l j • v = P j ∨ X + l j • v = Q j) ∧ (X + r j • v = P j ∨ X + r j • v = Q j) := by
    intro j hj
    rcases le_total (a j) (b j) with h | h
    · have e1 : l j = a j := min_eq_left h
      have e2 : r j = b j := max_eq_right h
      rw [e1, e2, ← hPe j hj, ← hQe j hj]; exact ⟨Or.inl rfl, Or.inr rfl⟩
    · have e1 : l j = b j := min_eq_right h
      have e2 : r j = a j := max_eq_left h
      rw [e1, e2, ← hPe j hj, ← hQe j hj]; exact ⟨Or.inr rfl, Or.inl rfl⟩
  have hnon : part.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hlen
    simp at hlen
  obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image part l hnon
  have b0 := hbnd i0 hi0
  rcases b0.1.lt_or_eq with hpos | hz
  · exfalso
    obtain ⟨j, hj, hjr⟩ := seg_pred l r part 1 zero_le_one hbnd hdisj' hlen i0 hi0 hpos
    have := hmin j hj
    have := (hbnd j hj).2.1
    linarith
  · refine ⟨i0, hi0, ?_⟩
    have := (hend i0 hi0).1
    rw [← hz] at this
    have h' : X = P i0 ∨ X = Q i0 := by simpa using this
    rcases h' with h' | h'
    · exact Or.inl h'.symm
    · exact Or.inr h'.symm

theorem chain_edges_eq_of_ray (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (c0 : ℝ) (hf : f ≠ 0) {X v : Plane} (hv : v ≠ 0)
    {e₁ e₂ : Fin N × Fin 3} (h₁ : e₁ ∈ D.lineChain f c0) (h₂ : e₂ ∈ D.lineChain f c0)
    {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (a₁ : ((D.tile e₁.1).pts e₁.2 = X ∧ (D.tile e₁.1).pts (e₁.2 + 1) = X + s₁ • v) ∨
          ((D.tile e₁.1).pts (e₁.2 + 1) = X ∧ (D.tile e₁.1).pts e₁.2 = X + s₁ • v))
    (a₂ : ((D.tile e₂.1).pts e₂.2 = X ∧ (D.tile e₂.1).pts (e₂.2 + 1) = X + s₂ • v) ∨
          ((D.tile e₂.1).pts (e₂.2 + 1) = X ∧ (D.tile e₂.1).pts e₂.2 = X + s₂ • v)) :
    e₁ = e₂ := by
  by_contra hne
  obtain ⟨hP₁, hQ₁, hle₁⟩ := Dissection.mem_lineChain.mp h₁
  obtain ⟨hP₂, hQ₂, hle₂⟩ := Dissection.mem_lineChain.mp h₂
  have hsub := D.sameside_edges_subsingleton f c0 hf hne
    ((D.tile e₁.1).carrier_subset_halfplane f c0 hle₁) ((D.tile e₂.1).carrier_subset_halfplane f c0 hle₂)
    (D.lineChain_edge_subset h₁) (D.lineChain_edge_subset h₂)
  have hseg : ∀ (e : Fin N × Fin 3) (s : ℝ), 0 < s →
      (((D.tile e.1).pts e.2 = X ∧ (D.tile e.1).pts (e.2 + 1) = X + s • v) ∨
        ((D.tile e.1).pts (e.2 + 1) = X ∧ (D.tile e.1).pts e.2 = X + s • v)) →
      ∀ u : ℝ, 0 ≤ u → u ≤ s → X + u • v ∈ (D.tile e.1).edge e.2 := by
    intro e s hs ha u hu0 hu1
    have hm : X + u • v ∈ segment ℝ X (X + s • v) := by
      refine ⟨1 - u / s, u / s, by rw [sub_nonneg]; exact (div_le_one hs).mpr hu1, div_nonneg hu0 hs.le, by ring, ?_⟩
      rw [smul_add, smul_smul]
      have : s ≠ 0 := hs.ne'
      have e1 : u / s * s = u := by field_simp
      rw [e1, ← add_assoc, ← add_smul]; simp
    rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · show X + u • v ∈ segment ℝ _ _
      rw [h1, h2]; exact hm
    · show X + u • v ∈ segment ℝ _ _
      rw [h1, h2, segment_symm]; exact hm
  set m := min s₁ s₂ with hm
  have hm0 : 0 < m := lt_min hs₁ hs₂
  have x1 : X + (0:ℝ) • v ∈ (D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2 :=
    ⟨hseg e₁ s₁ hs₁ a₁ 0 le_rfl hs₁.le, hseg e₂ s₂ hs₂ a₂ 0 le_rfl hs₂.le⟩
  have x2 : X + m • v ∈ (D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2 :=
    ⟨hseg e₁ s₁ hs₁ a₁ m hm0.le (min_le_left _ _), hseg e₂ s₂ hs₂ a₂ m hm0.le (min_le_right _ _)⟩
  have := hsub x1 x2
  simp only [zero_smul, add_zero] at this
  have h3 : m • v = 0 := by
    have := congrArg (fun w => w - X) this
    simpa using this.symm
  rcases smul_eq_zero.mp h3 with h | h
  · exact hm0.ne' h
  · exact hv h

end Erdos634.Draft.BeesonL81

#print axioms Erdos634.Draft.BeesonL81.first_piece
#print axioms Erdos634.Draft.BeesonL81.chain_edges_eq_of_ray
