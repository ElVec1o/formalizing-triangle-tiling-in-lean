import Erdos634.Draft.BeesonFan5L8

/-!
# VertexFan 5, part 4: "no tile edge along the line contains `X` or `Y` in its interior" implies `hNS`

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 8, hypothesis of fact (D) and fact (E)), Beeson-Rosu, Zhang,
Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

`interior_wall_part` / `interior_wall_gamma_end` take `hNS` (every chain edge meets `S = [X, Y]` in at most a point or lies inside
it).  Here `hNS` is derived from the printed hypothesis: no chain edge has `X` or `Y` in the relative interior of the edge.
-/

open Erdos634.Geometry MeasureTheory Set

namespace Erdos634.BeesonFan5

variable {N : ℕ}

/-- Points of the line `f = c` through `X ≠ Y` are `X + t (Y - X)`. -/
theorem line_param (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) {X Y z : Plane} (hXY : X ≠ Y) (hY : f Y = f X)
    (hz : f z = f X) : ∃ t : ℝ, z = X + t • (Y - X) := by
  have hn : rotVec f ≠ 0 := rotVec_ne_zero hf
  have hu : cross (rotVec f) (Y - X) = 0 := by rw [← rotVec_spec, map_sub, hY]; ring
  have hv : cross (rotVec f) (z - X) = 0 := by rw [← rotVec_spec, map_sub, hz]; ring
  have hc := cross_eq_zero_of_common_ker hn hu hv
  obtain ⟨τ, hτ⟩ := parallel_of_cross_eq_zero (sub_ne_zero.mpr hXY.symm) hc
  exact ⟨τ, by rw [← hτ]; abel⟩

theorem mem_open_between {X Y : Plane} {a b θ : ℝ} (h1 : min a b < θ) (h2 : θ < max a b) :
    X + θ • (Y - X) ∈ openSegment ℝ (X + a • (Y - X)) (X + b • (Y - X)) := by
  have key : ∀ a b : ℝ, a < b → a < θ → θ < b →
      X + θ • (Y - X) ∈ openSegment ℝ (X + a • (Y - X)) (X + b • (Y - X)) := by
    intro a b hab h1 h2
    rw [openSegment_eq_image']
    refine ⟨(θ - a) / (b - a), ⟨div_pos (by linarith) (by linarith), ?_⟩, ?_⟩
    · rw [div_lt_one (by linarith)]; linarith
    · have hba : b - a ≠ 0 := by linarith
      simp only
      rw [show X + b • (Y - X) - (X + a • (Y - X)) = (b - a) • (Y - X) by rw [sub_smul]; abel,
        smul_smul, div_mul_cancel₀ _ hba, add_assoc, ← add_smul]
      congr 2; ring
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab] at h1; rw [max_eq_right hab] at h2
    rcases eq_or_lt_of_le hab with rfl | hlt
    · linarith
    · exact key a b hlt h1 h2
  · rw [min_eq_right hab] at h1; rw [max_eq_left hab] at h2
    rw [openSegment_symm]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · linarith
    · exact key b a hlt h1 h2

theorem seg_between_param {X Y : Plane} {a b : ℝ} {z : Plane}
    (hz : z ∈ segment ℝ (X + a • (Y - X)) (X + b • (Y - X))) :
    ∃ θ, min a b ≤ θ ∧ θ ≤ max a b ∧ z = X + θ • (Y - X) := by
  rw [segment_eq_image'] at hz
  obtain ⟨s, ⟨s0, s1⟩, rfl⟩ := hz
  refine ⟨a + s * (b - a), ?_, ?_, ?_⟩
  · rcases le_total a b with h | h
    · rw [min_eq_left h]; nlinarith
    · rw [min_eq_right h]; nlinarith
  · rcases le_total a b with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith
  · simp only
    rw [show X + b • (Y - X) - (X + a • (Y - X)) = (b - a) • (Y - X) by rw [sub_smul]; abel,
      smul_smul, add_assoc, ← add_smul]

/-- **No straddling edge.**  A segment `[p, q]` on the line of `X ≠ Y` having neither `X` nor `Y` in its relative interior meets
`[X, Y]` in at most a point or lies inside it. -/
theorem no_straddle_of_vertex (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) {X Y p q : Plane} (hXY : X ≠ Y)
    (hpq : p ≠ q) (hX : f X = c) (hY : f Y = c) (hp : f p = c) (hq : f q = c)
    (hXn : X ∉ openSegment ℝ p q) (hYn : Y ∉ openSegment ℝ p q) :
    (segment ℝ p q ∩ segment ℝ X Y).Subsingleton ∨ segment ℝ p q ⊆ segment ℝ X Y := by
  set v : Plane := Y - X with hv
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hXY.symm
  obtain ⟨a, rfl⟩ := line_param f hf hXY (hY.trans hX.symm) (hp.trans hX.symm)
  obtain ⟨b, rfl⟩ := line_param f hf hXY (hY.trans hX.symm) (hq.trans hX.symm)
  have hab : a ≠ b := fun h => hpq (by rw [h])
  have hinj : ∀ θ θ' : ℝ, X + θ • v = X + θ' • v → θ = θ' := by
    intro θ θ' h
    have h1 : θ • v = θ' • v := add_left_cancel h
    exact smul_left_injective ℝ hv0 h1
  have hX0 : X = X + (0 : ℝ) • v := by simp
  have hY1 : Y = X + (1 : ℝ) • v := by simp [hv]
  have hlt : min a b < max a b := by
    rcases lt_or_gt_of_ne hab with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact h
    · rw [min_eq_right h.le, max_eq_left h.le]; exact h
  -- X not in the open segment: not (m < 0 < M)
  have hX' : ¬ (min a b < 0 ∧ 0 < max a b) := fun h => hXn (by
    have := mem_open_between (X := X) (Y := Y) (θ := 0) h.1 h.2
    simpa using this)
  have hY' : ¬ (min a b < 1 ∧ 1 < max a b) := fun h => hYn (by
    have := mem_open_between (X := X) (Y := Y) (θ := 1) h.1 h.2
    simpa using this)
  by_cases hm : 0 ≤ min a b
  · by_cases hM : max a b ≤ 1
    · right
      intro z hz
      obtain ⟨θ, t1, t2, rfl⟩ := seg_between_param hz
      rw [segment_eq_image']
      exact ⟨θ, ⟨hm.trans t1, t2.trans hM⟩, rfl⟩
    · left
      push Not at hM
      have hm1 : 1 ≤ min a b := by
        by_contra h; push Not at h; exact hY' ⟨h, hM⟩
      have hall : ∀ z ∈ segment ℝ (X + a • v) (X + b • v) ∩ segment ℝ X Y, z = Y := by
        rintro z ⟨hz1, hz2⟩
        obtain ⟨θ, t1, t2, rfl⟩ := seg_between_param hz1
        obtain ⟨θ', u0, u1, hθ'⟩ := seg_param hz2
        have := hinj _ _ hθ'
        have h1 : θ = 1 := by linarith
        rw [h1] at *; rw [hY1]
        simp
      intro z1 h1 z2 h2
      rw [hall z1 h1, hall z2 h2]
  · left
    push Not at hm
    have hM0 : max a b ≤ 0 := by
      by_contra h; push Not at h; exact hX' ⟨hm, h⟩
    have hall : ∀ z ∈ segment ℝ (X + a • v) (X + b • v) ∩ segment ℝ X Y, z = X := by
      rintro z ⟨hz1, hz2⟩
      obtain ⟨θ, t1, t2, rfl⟩ := seg_between_param hz1
      obtain ⟨θ', u0, u1, hθ'⟩ := seg_param hz2
      have := hinj _ _ hθ'
      have h1 : θ = 0 := by linarith
      rw [h1]; simp
    intro z1 h1 z2 h2
    rw [hall z1 h1, hall z2 h2]

/-- **`hNS` from the printed hypothesis.**  If no chain edge contains `X` or `Y` in its relative interior (printed hypothesis of
fact (D)), `hNS` holds. -/
theorem hNS_of_vertex (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) {X Y : Plane} (hXY : X ≠ Y)
    (hX : f X = c) (hY : f Y = c)
    (hno : ∀ e ∈ D.lineChain f c, X ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) ∧
      Y ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))) :
    ∀ e ∈ D.lineChain f c, ((D.tile e.1).edge e.2 ∩ segment ℝ X Y).Subsingleton ∨
      (D.tile e.1).edge e.2 ⊆ segment ℝ X Y := by
  intro e he
  obtain ⟨h1, h2, -⟩ := Dissection.mem_lineChain.mp he
  have hpne : (D.tile e.1).pts e.2 ≠ (D.tile e.1).pts (e.2 + 1) := by
    intro h
    have h1 : e.2 = e.2 + 1 := (D.tile e.1).indep.injective h
    have h2 : ∀ m : Fin 3, m ≠ m + 1 := by decide
    exact h2 _ h1
  exact no_straddle_of_vertex f hf c hXY hpne hX hY h1 h2 (hno e he).1 (hno e he).2

end Erdos634.BeesonFan5

#print axioms Erdos634.BeesonFan5.no_straddle_of_vertex
#print axioms Erdos634.BeesonFan5.hNS_of_vertex
