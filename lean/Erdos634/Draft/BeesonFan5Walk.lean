import Erdos634.StraightEdgeSums
import Erdos634.Draft.BeesonFan5Interval

/-!
# VertexFan 5, part 2: the tiles along an INTERIOR segment (exact partition, endpoint count)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 8, facts (A), (D) and the "pigeon-hole argument"),
Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

The corpus had `Dissection.side_walk` (along the three SIDES of the target) and `Dissection.wall_partition` (the near/far chain of an
interior wall covers it exactly once in `muH^1`).  Here:

* `interior_wall_part`: for a segment `S = [X, Y]` strictly inside the target that is a wall (no tile interior meets it), and the
  chain of tile edges lying on its line with the tile on a given side, the edges lying inside `S` have lengths summing to
  `dist X Y` and pairwise meet in at most a point.  The hypothesis `hNS` ("every chain edge meets `S` in at most a point or lies
  inside it") is exactly "no chain edge contains `X` or `Y` in its relative interior" (printed hypotheses (D)/(E)).
* `part_endpoints`: an exact partition of `[X, Y]` by `n` collinear segments has at most `n + 1` distinct endpoints, containing
  `X` and `Y` (order-free form of "n edges divide the segment at n - 1 interior points").
-/

open Erdos634.Geometry MeasureTheory Set

namespace Erdos634.BeesonFan5

/-! ## Parametrisation of a segment -/

noncomputable def par (X Y p : Plane) : ℝ := (@inner ℝ Plane _ (p - X) (Y - X)) / ‖Y - X‖ ^ 2

theorem par_lineMap {X Y : Plane} (hXY : X ≠ Y) (a : ℝ) : par X Y (X + a • (Y - X)) = a := by
  have hv : ‖Y - X‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hXY.symm)
  unfold par
  rw [add_sub_cancel_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp

theorem seg_param {X Y p : Plane} (hp : p ∈ segment ℝ X Y) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ p = X + a • (Y - X) := by
  rw [segment_eq_image'] at hp
  obtain ⟨a, ⟨h0, h1⟩, rfl⟩ := hp
  exact ⟨a, h0, h1, rfl⟩

theorem eq_lineMap_par {X Y p : Plane} (hXY : X ≠ Y) (hp : p ∈ segment ℝ X Y) :
    p = X + par X Y p • (Y - X) := by
  obtain ⟨a, _, _, rfl⟩ := seg_param hp
  rw [par_lineMap hXY]

theorem par_mem {X Y p : Plane} (hXY : X ≠ Y) (hp : p ∈ segment ℝ X Y) :
    0 ≤ par X Y p ∧ par X Y p ≤ 1 := by
  obtain ⟨a, h0, h1, rfl⟩ := seg_param hp
  rw [par_lineMap hXY]; exact ⟨h0, h1⟩

theorem dist_param {X Y : Plane} (a b : ℝ) :
    dist (X + a • (Y - X)) (X + b • (Y - X)) = |a - b| * ‖Y - X‖ := by
  rw [dist_eq_norm, show X + a • (Y - X) - (X + b • (Y - X)) = (a - b) • (Y - X) by
    rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs]

theorem mem_seg_between {X Y : Plane} {a b θ : ℝ} (h1 : min a b ≤ θ) (h2 : θ ≤ max a b) :
    X + θ • (Y - X) ∈ segment ℝ (X + a • (Y - X)) (X + b • (Y - X)) := by
  have key : ∀ a b : ℝ, a ≤ b → a ≤ θ → θ ≤ b →
      X + θ • (Y - X) ∈ segment ℝ (X + a • (Y - X)) (X + b • (Y - X)) := by
    intro a b hab h1 h2
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have : θ = a := le_antisymm h2 h1
      rw [this]; exact left_mem_segment _ _ _
    · rw [segment_eq_image']
      refine ⟨(θ - a) / (b - a), ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_⟩
      · rw [div_le_one (by linarith)]; linarith
      · have hba : b - a ≠ 0 := by linarith
        simp only
        rw [show X + b • (Y - X) - (X + a • (Y - X)) = (b - a) • (Y - X) by rw [sub_smul]; abel,
          smul_smul, div_mul_cancel₀ _ hba, add_assoc, ← add_smul]
        congr 2; ring
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab] at h1; rw [max_eq_right hab] at h2; exact key a b hab h1 h2
  · rw [min_eq_right hab] at h1; rw [max_eq_left hab] at h2
    rw [segment_symm]; exact key b a hab h1 h2

/-- **Endpoint count of an exact partition of a segment.**  `n` collinear sub-segments `[P i, Q i] ⊆ [X, Y]` of positive length,
pairwise meeting in at most a point, with lengths summing to `dist X Y`, have at most `n + 1` distinct endpoints, among which
`X` and `Y`. -/
theorem part_endpoints {ι : Type*} [DecidableEq ι] {X Y : Plane} (hXY : X ≠ Y) (part : Finset ι) (P Q : ι → Plane)
    (hP : ∀ i ∈ part, P i ∈ segment ℝ X Y) (hQ : ∀ i ∈ part, Q i ∈ segment ℝ X Y)
    (hne : ∀ i ∈ part, P i ≠ Q i)
    (hdisj : ∀ i ∈ part, ∀ j ∈ part, i ≠ j → (segment ℝ (P i) (Q i) ∩ segment ℝ (P j) (Q j)).Subsingleton)
    (hsum : ∑ i ∈ part, dist (P i) (Q i) = dist X Y) :
    ∃ V : Finset Plane, X ∈ V ∧ Y ∈ V ∧ V.card ≤ part.card + 1 ∧ ∀ i ∈ part, P i ∈ V ∧ Q i ∈ V := by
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
  obtain ⟨hc, hz, -⟩ := interval_cover_card l r part.card part 1 rfl zero_le_one hbnd hdisj' hlen
  -- the endpoint set
  refine ⟨part.image P ∪ part.image Q, ?_, ?_, ?_, fun i hi => ⟨?_, ?_⟩⟩
  · rcases Nat.eq_zero_or_pos part.card with h0 | hpos
    · -- no tiles: the sum is 0 = ‖v‖, impossible
      exfalso
      have : part = ∅ := Finset.card_eq_zero.mp h0
      subst this
      simp at hlen
    · obtain ⟨z0, -⟩ := hz hpos
      obtain ⟨i, hi, hi0⟩ := Finset.mem_image.mp z0
      simp only [hl] at hi0
      rcases min_choice (a i) (b i) with h | h
      · rw [h] at hi0
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, ?_⟩)
        rw [hPe i hi, hi0]; simp
      · rw [h] at hi0
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, ?_⟩)
        rw [hQe i hi, hi0]; simp
  · rcases Nat.eq_zero_or_pos part.card with h0 | hpos
    · exfalso
      have : part = ∅ := Finset.card_eq_zero.mp h0
      subst this
      simp at hlen
    · obtain ⟨-, z1⟩ := hz hpos
      obtain ⟨i, hi, hi1⟩ := Finset.mem_image.mp z1
      simp only [hr] at hi1
      rcases max_choice (a i) (b i) with h | h
      · rw [h] at hi1
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, ?_⟩)
        rw [hPe i hi, hi1]; simp [v]
      · rw [h] at hi1
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, ?_⟩)
        rw [hQe i hi, hi1]; simp [v]
  · -- cardinality: `par` is injective on the segment and maps the endpoints into `l, r` values
    have hinj : Set.InjOn (par X Y) (segment ℝ X Y) := by
      intro p hp q hq h
      rw [eq_lineMap_par hXY hp, eq_lineMap_par hXY hq, h]
    have hsub : (part.image P ∪ part.image Q).image (par X Y) ⊆ part.image l ∪ part.image r := by
      intro t ht
      simp only [Finset.mem_image, Finset.mem_union] at ht ⊢
      obtain ⟨p, (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩), rfl⟩ := ht
      · rcases le_total (a i) (b i) with h | h
        · left; exact ⟨i, hi, by simp only [hl]; exact min_eq_left h⟩
        · right; exact ⟨i, hi, by simp only [hr]; exact max_eq_left h⟩
      · rcases le_total (a i) (b i) with h | h
        · right; exact ⟨i, hi, by simp only [hr]; exact max_eq_right h⟩
        · left; exact ⟨i, hi, by simp only [hl]; exact min_eq_right h⟩
    have hcardeq : ((part.image P ∪ part.image Q).image (par X Y)).card = (part.image P ∪ part.image Q).card := by
      refine Finset.card_image_of_injOn ?_
      intro p hp q hq h
      have hp' : p ∈ segment ℝ X Y := by
        rcases Finset.mem_union.mp hp with h' | h'
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h'; exact hP i hi
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h'; exact hQ i hi
      have hq' : q ∈ segment ℝ X Y := by
        rcases Finset.mem_union.mp hq with h' | h'
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h'; exact hP i hi
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h'; exact hQ i hi
      exact hinj hp' hq' h
    have := Finset.card_le_card hsub
    omega
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem P hi)
  · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Q hi)

/-! ## The partition of an interior wall by whole tile edges -/

variable {N : ℕ}

theorem interior_wall_part (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0) {X Y : Plane}
    (hXY : X ≠ Y) (hS : segment ℝ X Y ⊆ {y | f y = c})
    (hint : openSegment ℝ X Y ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ X Y, ∀ i, y ∉ interior (D.tile i).carrier)
    (hNS : ∀ e ∈ D.lineChain f c, ((D.tile e.1).edge e.2 ∩ segment ℝ X Y).Subsingleton ∨
      (D.tile e.1).edge e.2 ⊆ segment ℝ X Y) :
    ∃ part : Finset (Fin N × Fin 3), part ⊆ D.lineChain f c ∧
      (∀ e ∈ part, (D.tile e.1).edge e.2 ⊆ segment ℝ X Y) ∧
      (∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ →
        ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton) ∧
      ∑ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = dist X Y := by
  classical
  have hpart := D.wall_partition f c hf hXY hS hint hwall
  refine ⟨(D.lineChain f c).filter (fun e => (D.tile e.1).edge e.2 ⊆ segment ℝ X Y),
    Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro e he; exact (Finset.mem_filter.mp he).2
  · intro e₁ h₁ e₂ h₂ hne
    have a1 := Finset.mem_filter.mp h₁
    have a2 := Finset.mem_filter.mp h₂
    obtain ⟨-, -, hle₁⟩ := Dissection.mem_lineChain.mp a1.1
    obtain ⟨-, -, hle₂⟩ := Dissection.mem_lineChain.mp a2.1
    exact D.sameside_edges_subsingleton f c hf hne
      ((D.tile e₁.1).carrier_subset_halfplane f c hle₁) ((D.tile e₂.1).carrier_subset_halfplane f c hle₂)
      (D.lineChain_edge_subset a1.1) (D.lineChain_edge_subset a2.1)
  · set μ := (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane) with hμ
    haveI : MeasureTheory.NoAtoms μ := MeasureTheory.Measure.noAtoms_hausdorff Plane (by norm_num)
    have hsplit := Finset.sum_filter_add_sum_filter_not (D.lineChain f c)
      (fun e => (D.tile e.1).edge e.2 ⊆ segment ℝ X Y)
      (fun e => μ ((D.tile e.1).edge e.2 ∩ segment ℝ X Y))
    have hzero : ∑ e ∈ (D.lineChain f c).filter (fun e => ¬ (D.tile e.1).edge e.2 ⊆ segment ℝ X Y),
        μ ((D.tile e.1).edge e.2 ∩ segment ℝ X Y) = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      obtain ⟨hm, hn⟩ := Finset.mem_filter.mp he
      rcases hNS e hm with h | h
      · exact h.measure_zero μ
      · exact absurd h hn
    have hsum1 : ∑ e ∈ (D.lineChain f c).filter (fun e => (D.tile e.1).edge e.2 ⊆ segment ℝ X Y),
        μ ((D.tile e.1).edge e.2 ∩ segment ℝ X Y)
        = ∑ e ∈ (D.lineChain f c).filter (fun e => (D.tile e.1).edge e.2 ⊆ segment ℝ X Y),
          edist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) := by
      refine Finset.sum_congr rfl fun e he => ?_
      rw [Set.inter_eq_left.mpr (Finset.mem_filter.mp he).2]
      exact (D.tile e.1).hausdorff_edge e.2
    have h2 := hsplit.trans hpart
    rw [hzero, add_zero, hsum1, MeasureTheory.hausdorffMeasure_segment] at h2
    have h1 : ENNReal.ofReal (∑ e ∈ (D.lineChain f c).filter
          (fun e => (D.tile e.1).edge e.2 ⊆ segment ℝ X Y),
          dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
        = ENNReal.ofReal (dist X Y) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => dist_nonneg), ← edist_dist]
      rw [← h2]
      exact Finset.sum_congr rfl fun e _ => (edist_dist _ _).symm
    exact (ENNReal.ofReal_eq_ofReal_iff
      (Finset.sum_nonneg fun e _ => dist_nonneg) dist_nonneg).mp h1

end Erdos634.BeesonFan5

#print axioms Erdos634.BeesonFan5.part_endpoints
#print axioms Erdos634.BeesonFan5.interior_wall_part
