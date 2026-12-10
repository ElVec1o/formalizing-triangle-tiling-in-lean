import Mathlib
import Erdos634.Draft.Wk68C

/-!
# Wk68D: rational base case of DCG 19 Lemma 7 (item 15b, atom R3, part 2)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich, DCG 19 (1998) 411-425, Lemma 7 (base case: two side directions, grid of parallelograms, Lemma 6); DCG 48 (2012) p. 334-335 (rationality).

* `side_par`: a vector `s` with `crs s e = 0`, `e != 0` is `l e`.
* `rat_grid`: in the dual frame `(m1, m2)` of the two sides `e, f`, every difference of vertex coordinates times `|e|` (resp. `|f|`) lies in `Q u0` when all sides are in `Q u0`.
* `trapDecR_biUnion`: gluing finitely many `TrapDecR` cells with disjoint interiors.
* `base_hyp_R`: the base case of Lemma 7 for a polygon with `RatSides u0`, `cos gamma` rational: the region is a union of at most `4 * #cells` RATIONAL trapezoids.
Witness: `base_witness` (the rational L-shaped witness is not needed; the statement is witnessed through `lemma6R_witness` for the one-cell rectangle in `Wk68C`); control: the hypothesis `RatSides` is used for `rat_grid` (`rat_grid_needs_sides`).
-/

namespace Erdos634.Draft.Wk68

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.Wk38 Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk49

theorem side_par {s e : Plane} (he : e ≠ 0) (h : crs s e = 0) : ∃ l : ℝ, s = l • e := by
  have hn : e 0 ^ 2 + e 1 ^ 2 ≠ 0 := by
    intro h0
    apply he
    have h0' : e 0 = 0 := by nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)]
    have h1' : e 1 = 0 := by nlinarith [sq_nonneg (e 0), sq_nonneg (e 1)]
    ext i; fin_cases i
    · exact h0'
    · exact h1'
  have h' : s 0 * e 1 - s 1 * e 0 = 0 := h
  refine ⟨(s 0 * e 0 + s 1 * e 1) / (e 0 ^ 2 + e 1 ^ 2), ?_⟩
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination (e 1) * h'
  · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, eq_div_iff hn]
    linear_combination (-(e 0)) * h'

theorem norm_smul_eq (l : ℝ) (e : Plane) : ‖l • e‖ = |l| * ‖e‖ := by
  rw [norm_smul, Real.norm_eq_abs]

/-- one side step in the dual frame -/
theorem step_rat {u0 : ℝ} {m1 m2 e f s : Plane} (F : Frame m1 m2 e f) (he : e ≠ 0) (hf : f ≠ 0)
    (hs : crs s e = 0 ∨ crs s f = 0) {q0 : ℚ} (hn : ‖s‖ = (q0 : ℝ) * u0) :
    (∃ q : ℚ, ⟪m1, s⟫ * ‖e‖ = (q : ℝ) * u0) ∧ (∃ q : ℚ, ⟪m2, s⟫ * ‖f‖ = (q : ℝ) * u0) := by
  rcases hs with h | h
  · obtain ⟨l, rfl⟩ := side_par he h
    rw [inner_smul_right, inner_smul_right, F.h11, F.h21]
    rw [norm_smul_eq] at hn
    refine ⟨?_, ⟨0, by simp⟩⟩
    rcases le_total 0 l with hl | hl
    · rw [abs_of_nonneg hl] at hn
      exact ⟨q0, by rw [mul_one, hn]⟩
    · rw [abs_of_nonpos hl] at hn
      exact ⟨-q0, by push_cast; rw [mul_one]; linarith⟩
  · obtain ⟨l, rfl⟩ := side_par hf h
    rw [inner_smul_right, inner_smul_right, F.h12, F.h22]
    rw [norm_smul_eq] at hn
    refine ⟨⟨0, by simp⟩, ?_⟩
    rcases le_total 0 l with hl | hl
    · rw [abs_of_nonneg hl] at hn
      exact ⟨q0, by rw [mul_one, hn]⟩
    · rw [abs_of_nonpos hl] at hn
      exact ⟨-q0, by push_cast; rw [mul_one]; linarith⟩

/-- all vertex coordinates of the polygon, in the dual frame, are in `Q u0 / |e|` (resp. `/ |f|`) relative to `v 0` -/
theorem rat_grid {u0 : ℝ} {N : ℕ} [NeZero N] {v : Fin N → Plane} {m1 m2 e f : Plane} (F : Frame m1 m2 e f) (he : e ≠ 0) (hf : f ≠ 0)
    (hs : ∀ i : Fin N, crs (v (i + 1) - v i) e = 0 ∨ crs (v (i + 1) - v i) f = 0) (hr : RatSides u0 v) (i : Fin N) :
    (∃ q : ℚ, (⟪m1, v i⟫ - ⟪m1, v 0⟫) * ‖e‖ = (q : ℝ) * u0) ∧ (∃ q : ℚ, (⟪m2, v i⟫ - ⟪m2, v 0⟫) * ‖f‖ = (q : ℝ) * u0) := by
  have key : ∀ k : ℕ, (∃ q : ℚ, (⟪m1, v (k : Fin N)⟫ - ⟪m1, v 0⟫) * ‖e‖ = (q : ℝ) * u0) ∧
      (∃ q : ℚ, (⟪m2, v (k : Fin N)⟫ - ⟪m2, v 0⟫) * ‖f‖ = (q : ℝ) * u0) := by
    intro k
    induction k with
    | zero => exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
    | succ k ih =>
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ih
      obtain ⟨q0, hq0⟩ := hr (k : Fin N)
      obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ := step_rat (u0 := u0) F he hf (hs (k : Fin N)) hq0
      have e1 : ((k + 1 : ℕ) : Fin N) = (k : Fin N) + 1 := by push_cast; rfl
      rw [e1]
      refine ⟨⟨a + a', ?_⟩, ⟨b + b', ?_⟩⟩
      · have : ⟪m1, v ((k : Fin N) + 1)⟫ - ⟪m1, v 0⟫ = (⟪m1, v (k : Fin N)⟫ - ⟪m1, v 0⟫) + ⟪m1, v ((k : Fin N) + 1) - v (k : Fin N)⟫ := by
          rw [inner_sub_right]; ring
        rw [this, add_mul, ha, ha']; push_cast; ring
      · have : ⟪m2, v ((k : Fin N) + 1)⟫ - ⟪m2, v 0⟫ = (⟪m2, v (k : Fin N)⟫ - ⟪m2, v 0⟫) + ⟪m2, v ((k : Fin N) + 1) - v (k : Fin N)⟫ := by
          rw [inner_sub_right]; ring
        rw [this, add_mul, hb, hb']; push_cast; ring
  have := key i.val
  rwa [Fin.cast_val_eq_self] at this

theorem trapDecR_biUnion {u0 γ δ : ℝ} {ι : Type*} (S : Finset ι) (cell : ι → Set Plane)
    (h4 : ∀ c ∈ S, TrapDecR u0 γ δ (cell c) 4)
    (hd : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → Disjoint (interior (cell c)) (interior (cell c'))) :
    TrapDecR u0 γ δ (⋃ c ∈ S, cell c) (4 * S.card) := by
  classical
  choose! F hF using h4
  refine ⟨S.biUnion F, ?_, ?_, ?_, ?_⟩
  · calc (S.biUnion F).card ≤ ∑ c ∈ S, (F c).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ S, 4 := Finset.sum_le_sum fun c hc => (hF c hc).1
      _ = 4 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro T hT
    obtain ⟨c, hc, hTc⟩ := Finset.mem_biUnion.1 hT
    exact (hF c hc).2.1 T hTc
  · ext z
    constructor
    · rintro ⟨T, hT, hz⟩
      obtain ⟨c, hc, hTc⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hT)
      have : T ⊆ cell c := (hF c hc).2.2.1 ▸ Set.subset_sUnion_of_mem (Finset.mem_coe.2 hTc)
      exact Set.mem_biUnion hc (this hz)
    · intro hz
      obtain ⟨c, hc, hzc⟩ := Set.mem_iUnion₂.1 hz
      rw [← (hF c hc).2.2.1] at hzc
      obtain ⟨T, hT, hzT⟩ := hzc
      exact ⟨T, Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_coe.1 hT⟩), hzT⟩
  · intro T hT T' hT' hne
    obtain ⟨c, hc, hTc⟩ := Finset.mem_biUnion.1 hT
    obtain ⟨c', hc', hTc'⟩ := Finset.mem_biUnion.1 hT'
    by_cases hcc : c = c'
    · subst hcc
      exact (hF c hc).2.2.2 T hTc T' hTc' hne
    · have s1 : T ⊆ cell c := (hF c hc).2.2.1 ▸ Set.subset_sUnion_of_mem (Finset.mem_coe.2 hTc)
      have s2 : T' ⊆ cell c' := (hF c' hc').2.2.1 ▸ Set.subset_sUnion_of_mem (Finset.mem_coe.2 hTc')
      exact (hd c hc c' hc' hcc).mono (interior_mono s1) (interior_mono s2)

/-- cell side lengths: both ends of a grid interval are values `<m, v i>`, so the interval length times `|e|` is rational -/
theorem cell_rat {u0 : ℝ} {N : ℕ} [NeZero N] {v : Fin N → Plane} {m e : Plane} {a a' : ℝ} {ne : ℝ}
    (hg : ∀ i : Fin N, ∃ q : ℚ, (⟪m, v i⟫ - ⟪m, v 0⟫) * ne = (q : ℝ) * u0)
    (ha : a ∈ grid m v) (ha' : a' ∈ grid m v) : ∃ q : ℚ, (a' - a) * ne = (q : ℝ) * u0 := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha'
  obtain ⟨qi, hi⟩ := hg i
  obtain ⟨qj, hj⟩ := hg j
  exact ⟨qj - qi, by push_cast; linear_combination hj - hi⟩

/-- **Base case of Lemma 7, rational.**  An admissible polygon with alternating classes, all sides in `Q u0` and `cos gamma` rational has region a union of rational trapezoids. -/
theorem base_hyp_R {γ δ u0 : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hsum : γ + δ = Real.pi) (hu0 : 0 < u0) {rc : ℚ}
    (hcosγ : Real.cos γ = rc) (A : PolyA γ δ) (h0 : cycE A.cl = 0) (hr : RatSides u0 A.P.v) :
    ∃ k, TrapDecR u0 γ δ (loopRegion A.P) k := by
  obtain ⟨he, hf, hD, hang, hs⟩ := two_dirs' hγ hδ hsum A h0
  set e := A.P.v 1 - A.P.v 0 with hedef
  set f := A.P.v (1 + 1) - A.P.v 1 with hfdef
  obtain ⟨F, dec⟩ := frame_dual hD
  have hH := hH_of_sides hD hs
  have hreg : loopRegion A.P = ⋃ c ∈ goodCells A.P.v (dual1 e f) (dual2 e f),
      CC (dual1 e f) (dual2 e f) c.1.1 c.1.2 c.2.1 c.2.2 := region_eq_cells F hH
  have hm1 : dual1 e f ≠ 0 := by
    intro h; have := F.h11; rw [h] at this; simp at this
  have hm2 : dual2 e f ≠ 0 := by
    intro h; have := F.h22; rw [h] at this; simp at this
  -- rationality of the two side lengths
  obtain ⟨qe, hqe⟩ := hr 0
  obtain ⟨qf, hqf⟩ := hr 1
  have hne : ‖e‖ = (qe : ℝ) * u0 := by rw [hedef]; rw [zero_add] at hqe; exact hqe
  have hnf : ‖f‖ = (qf : ℝ) * u0 := hqf
  obtain ⟨hgx, hgy⟩ : (∀ i : Fin A.N, ∃ q : ℚ, (⟪dual1 e f, A.P.v i⟫ - ⟪dual1 e f, A.P.v 0⟫) * ‖e‖ = (q : ℝ) * u0) ∧
      (∀ i : Fin A.N, ∃ q : ℚ, (⟪dual2 e f, A.P.v i⟫ - ⟪dual2 e f, A.P.v 0⟫) * ‖f‖ = (q : ℝ) * u0) :=
    ⟨fun i => (rat_grid F he hf hs hr i).1, fun i => (rat_grid F he hf hs hr i).2⟩
  have hcosang : ∃ r : ℚ, Real.cos (InnerProductGeometry.angle e f) = r := by
    rcases hang with h | h
    · exact ⟨rc, by rw [h, hcosγ]⟩
    · refine ⟨-rc, ?_⟩
      rw [h]
      have : δ = Real.pi - γ := by linarith
      rw [this, Real.cos_pi_sub, hcosγ]; push_cast; ring
  obtain ⟨r, hr'⟩ := hcosang
  rw [hreg]
  refine ⟨_, trapDecR_biUnion _ _ ?_ ?_⟩
  · intro c hc
    obtain ⟨hA, hB, _⟩ := mem_goodCells.1 hc
    rw [CC_eq_para F dec hA.2.2.1 hB.2.2.1]
    have ha : 0 < c.1.2 - c.1.1 := sub_pos.2 hA.2.2.1
    have hb : 0 < c.2.2 - c.2.1 := sub_pos.2 hB.2.2.1
    obtain ⟨q1, hq1⟩ := cell_rat (m := dual1 e f) (e := e) (ne := ‖e‖) hgx hA.1 hA.2.1
    obtain ⟨q2, hq2⟩ := cell_rat (m := dual2 e f) (e := f) (ne := ‖f‖) hgy hB.1 hB.2.1
    refine lemma6R hγ hδ hsum hu0 (smul_ne_zero ha.ne' he) (smul_ne_zero hb.ne' hf) ?_ (rc := r) (q1 := q1) (q2 := q2) ?_ ?_ ?_
    · rw [InnerProductGeometry.angle_smul_left_of_pos _ _ ha, InnerProductGeometry.angle_smul_right_of_pos _ _ hb]
      exact hang
    · rw [InnerProductGeometry.angle_smul_left_of_pos _ _ ha, InnerProductGeometry.angle_smul_right_of_pos _ _ hb]
      exact hr'
    · rw [norm_smul_eq, abs_of_pos ha]; exact hq1
    · rw [norm_smul_eq, abs_of_pos hb]; exact hq2
  · intro c hc c' hc' hne'
    obtain ⟨hA, hB, _⟩ := mem_goodCells.1 hc
    obtain ⟨hA', hB', _⟩ := mem_goodCells.1 hc'
    refine CC_disjoint hm1 hm2 hA hA' hB hB' ?_
    intro h
    apply hne'
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1 h.2.1) (Prod.ext h.2.2.1 h.2.2.2)

end Erdos634.Draft.Wk68
