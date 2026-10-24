import Erdos634.Draft.BeesonRF23C
import Erdos634.Draft.BeesonRF19C

/-!
# Maximal segments of a `Dissection`, step D: edge directions along a maximal segment, per-segment balance, per-segment decomposition of the interior sum (Beeson 1206.2229 v4, Lemma 25)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemmas 21, 22, 25), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

* `eDir_par`: two tile edges with the same maximal segment have the same unit direction or opposite ones.
* `class_balance`: for a maximal segment `S` and direction `d`, the interior tile edges of `S` with direction `d` and those with direction `-d` have equal total length
  (from `Dissection.opposite_cover_real`: an edge of `S` is covered by edges of the opposite direction, and these all lie in `S`).
* `interior_sum_by_segment`: `sum_{e interior} f(dir e) v_e = sum_S f(d_S) nu_S` with `nu_S = V(S,d_S) - V(S,-d_S)` for odd `f`.
* `lemma25_maxseg`: printed Lemma 25 with the maximal segments: `nu_S . (a,b,c) = 0` for every maximal segment `S`, and the boundary formula with per-segment `nu_S`.
-/

open Set
open scoped Classical

namespace Erdos634.Draft.BeesonRF23

open Erdos634.Geometry Erdos634.Draft.BeesonRF19 MeasureTheory

variable {N : ℕ}

theorem unit_smul (c : ℝ) (z : Plane) : ‖c • z‖⁻¹ • (c • z) = (c / |c|) • (‖z‖⁻¹ • z) := by
  rw [norm_smul, Real.norm_eq_abs, smul_smul, smul_smul, mul_inv]; congr 1; ring

theorem sgn_pm {c : ℝ} (hc : c ≠ 0) : c / |c| = 1 ∨ c / |c| = -1 := by
  rcases lt_or_gt_of_ne hc with h | h
  · right; rw [abs_of_neg h, div_neg, div_self hc]
  · left; rw [abs_of_pos h, div_self hc]

theorem leftDir_par (T : Tri) (k : Fin 3) {X Y : Plane} (hA : T.pts k ∈ segment ℝ X Y)
    (hB : T.pts (k + 1) ∈ segment ℝ X Y) : ∃ c : ℝ, c ≠ 0 ∧ T.leftDir k = c • (Y - X) := by
  obtain ⟨a, ha⟩ := mem_seg_param hA
  obtain ⟨b, hb⟩ := mem_seg_param hB
  have hne := T.leftDir_ne_zero k
  rcases T.leftDir_eq_or k with h | h
  · refine ⟨b - a, fun h0 => hne (by rw [h, hb, ha, lp_sub, h0, zero_smul]), ?_⟩
    rw [h, hb, ha, lp_sub]
  · refine ⟨a - b, fun h0 => hne (by rw [h, hb, ha, lp_sub, neg_eq_zero, smul_eq_zero]; left; linarith), ?_⟩
    rw [h, hb, ha, lp_sub, ← neg_smul]; congr 1; ring

theorem eDir_par {D : Dissection N} {e e' : Fin N × Fin 3} (h : msOf D e' = msOf D e) :
    D.eDir e' = D.eDir e ∨ D.eDir e' = Dir.neg (D.eDir e) := by
  obtain ⟨X, Y, hM, hS⟩ := (msOf_spec D e).1
  have h1 := (msOf_spec D e).2
  have h2 := (msOf_spec D e').2
  rw [h] at h2
  rw [hS] at h1 h2
  have hA : (D.tile e.1).pts e.2 ∈ segment ℝ X Y := h1 (show _ ∈ D.eSet e from left_mem_segment ℝ _ _)
  have hB : (D.tile e.1).pts (e.2 + 1) ∈ segment ℝ X Y := h1 (show _ ∈ D.eSet e from right_mem_segment ℝ _ _)
  have hA' : (D.tile e'.1).pts e'.2 ∈ segment ℝ X Y := h2 (show _ ∈ D.eSet e' from left_mem_segment ℝ _ _)
  have hB' : (D.tile e'.1).pts (e'.2 + 1) ∈ segment ℝ X Y := h2 (show _ ∈ D.eSet e' from right_mem_segment ℝ _ _)
  obtain ⟨c, hc, hcd⟩ := leftDir_par (D.tile e.1) e.2 hA hB
  obtain ⟨c', hc', hcd'⟩ := leftDir_par (D.tile e'.1) e'.2 hA' hB'
  have v1 : (D.eDir e).1 = (c / |c|) • (‖Y - X‖⁻¹ • (Y - X)) := by
    show ‖(D.tile e.1).leftDir e.2‖⁻¹ • (D.tile e.1).leftDir e.2 = _
    rw [hcd, unit_smul]
  have v2 : (D.eDir e').1 = (c' / |c'|) • (‖Y - X‖⁻¹ • (Y - X)) := by
    show ‖(D.tile e'.1).leftDir e'.2‖⁻¹ • (D.tile e'.1).leftDir e'.2 = _
    rw [hcd', unit_smul]
  rcases sgn_pm hc with hs | hs <;> rcases sgn_pm hc' with hs' | hs'
  · left; apply Subtype.ext; rw [v1, v2, hs, hs']
  · right; apply Subtype.ext; show (D.eDir e').1 = -(D.eDir e).1; rw [v1, v2, hs, hs']; simp
  · right; apply Subtype.ext; show (D.eDir e').1 = -(D.eDir e).1; rw [v1, v2, hs, hs']; simp
  · left; apply Subtype.ext; rw [v1, v2, hs, hs']

theorem overlap_zero_of_ne {D : Dissection N} {e e' : Fin N × Fin 3} (h : msOf D e' ≠ msOf D e) : D.overlap e' e = 0 := by
  haveI : NoAtoms (Measure.hausdorffMeasure 1 : Measure Plane) := Measure.noAtoms_hausdorff Plane one_pos
  unfold Dissection.overlap
  rw [(inter_subsingleton_of_ne h).measure_zero, ENNReal.toReal_zero]

/-- The interior tile edges of the maximal segment `S`. -/
noncomputable def IC (D : Dissection N) (S : Set Plane) : Finset (Fin N × Fin 3) :=
  D.intEdges.filter (fun e => msOf D e = S)

/-- ... with direction `d`. -/
noncomputable def ICd (D : Dissection N) (S : Set Plane) (d : Dir) : Finset (Fin N × Fin 3) :=
  (IC D S).filter (fun e => D.eDir e = d)

theorem cover_class (D : Dissection N) (S : Set Plane) (d : Dir) {e : Fin N × Fin 3} (he : e ∈ ICd D S d) :
    ∑ e' ∈ ICd D S (Dir.neg d), D.overlap e' e = D.eLen e := by
  obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
  obtain ⟨heI, heS⟩ := Finset.mem_filter.mp he1
  have hc := D.opposite_cover_real heI
  rw [← hc]
  unfold ICd IC
  rw [Finset.filter_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e' he' => ?_
  rw [he2]
  by_cases h1 : D.eDir e' = Dir.neg d
  · by_cases h2 : msOf D e' = S
    · simp [h1, h2]
    · rw [if_neg (by tauto), if_pos h1, overlap_zero_of_ne (by rw [heS]; exact h2)]
  · simp [h1]

theorem class_balance (D : Dissection N) (S : Set Plane) (d : Dir) :
    ∑ e ∈ ICd D S d, D.eLen e = ∑ e ∈ ICd D S (Dir.neg d), D.eLen e := by
  have h1 : ∑ e ∈ ICd D S d, D.eLen e = ∑ e ∈ ICd D S d, ∑ e' ∈ ICd D S (Dir.neg d), D.overlap e' e :=
    Finset.sum_congr rfl fun e he => (cover_class D S d he).symm
  have h2 : ∑ e' ∈ ICd D S (Dir.neg d), D.eLen e' = ∑ e' ∈ ICd D S (Dir.neg d), ∑ e ∈ ICd D S d, D.overlap e e' := by
    refine Finset.sum_congr rfl fun e' he' => ?_
    have := cover_class D S (Dir.neg d) he'
    rw [Dir.neg_involutive d] at this
    exact this.symm
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun e _ => ?_
  exact D.overlap_comm e' e

/-- Class-count vector of the interior edges of `S` with direction `d`. -/
noncomputable def VS (D : Dissection N) (v : Fin N × Fin 3 → Fin 3 → ℤ) (S : Set Plane) (d : Dir) : Fin 3 → ℤ :=
  ∑ e ∈ ICd D S d, v e

theorem segDir_exists (D : Dissection N) (S : Set Plane) :
    ∃ d : Dir, ∀ e : Fin N × Fin 3, msOf D e = S → D.eDir e = d ∨ D.eDir e = Dir.neg d := by
  by_cases h : ∃ e0 : Fin N × Fin 3, msOf D e0 = S
  · obtain ⟨e0, he0⟩ := h
    exact ⟨D.eDir e0, fun e he => eDir_par (he.trans he0.symm)⟩
  · push Not at h
    obtain ⟨z, hz⟩ := exists_norm_eq Plane (zero_le_one' ℝ)
    exact ⟨⟨z, hz⟩, fun e he => absurd he (h e)⟩

theorem interior_sum_by_segment (D : Dissection N) (f : Dir → ℤ) (hodd : ∀ d, f (Dir.neg d) = - f d)
    (v : Fin N × Fin 3 → Fin 3 → ℤ) :
    ∃ dS : Set Plane → Dir, ∑ e ∈ D.intEdges, f (D.eDir e) • v e
      = ∑ S ∈ Finset.univ.image (msOf D), f (dS S) • (VS D v S (dS S) - VS D v S (Dir.neg (dS S))) := by
  choose dS hdS using segDir_exists D
  refine ⟨dS, ?_⟩
  rw [sum_by_class D D.intEdges]
  refine Finset.sum_congr rfl fun S _ => ?_
  set d := dS S
  have hsplit : IC D S = ICd D S d ∪ ICd D S (Dir.neg d) := by
    ext e
    simp only [ICd, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      rcases hdS S e (Finset.mem_filter.mp he).2 with h | h
      · exact Or.inl ⟨he, h⟩
      · exact Or.inr ⟨he, h⟩
    · rintro (h | h) <;> exact h.1
  have hdisj : Disjoint (ICd D S d) (ICd D S (Dir.neg d)) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact Dir.neg_ne_self d (by
      rw [← (Finset.mem_filter.mp h2).2, (Finset.mem_filter.mp h1).2])
  have hIC : IC D S = D.intEdges.filter (fun e => msOf D e = S) := rfl
  rw [← hIC, hsplit, Finset.sum_union hdisj]
  have e1 : ∑ e ∈ ICd D S d, f (D.eDir e) • v e = f d • VS D v S d := by
    unfold VS; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
  have e2 : ∑ e ∈ ICd D S (Dir.neg d), f (D.eDir e) • v e = f (Dir.neg d) • VS D v S (Dir.neg d) := by
    unfold VS; rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2]
  rw [e1, e2, hodd, neg_smul, smul_sub, sub_eq_add_neg]

/-- Printed Lemma 25 with maximal segments (per-segment `nu_S`). -/
theorem lemma25_maxseg (D : CongruentDissection N) (f : Dir → ℤ) (hodd : ∀ d, f (Dir.neg d) = - f d)
    (m : Fin N → ℤ) (w0 : Fin 3 → ℤ)
    (h : ∀ i, ∑ k : Fin 3, f (D.eDir (i, k)) •
      ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2))
        (dist (D.model.pts 0) (D.model.pts 1)) (i, k) = m i • w0) :
    (∀ (S : Set Plane) (d : Dir), dotv (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2))
        (dist (D.model.pts 0) (D.model.pts 1))
        (VS D.toDissection (ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2))
          (dist (D.model.pts 0) (D.model.pts 1))) S d -
         VS D.toDissection (ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2))
          (dist (D.model.pts 0) (D.model.pts 1))) S (Dir.neg d)) = 0) ∧
    ∃ dS : Set Plane → Dir, (∑ i, m i) • w0 =
      ∑ j : Fin 3, f (D.target.leftUnit j) • (∑ e ∈ D.sideEdges j, ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2))
        (dist (D.model.pts 0) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 1)) e) +
      ∑ S ∈ Finset.univ.image (msOf D.toDissection), f (dS S) •
        (VS D.toDissection (ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2))
          (dist (D.model.pts 0) (D.model.pts 1))) S (dS S) -
         VS D.toDissection (ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2))
          (dist (D.model.pts 0) (D.model.pts 1))) S (Dir.neg (dS S))) := by
  refine ⟨fun S d => ?_, ?_⟩
  · have hd : ∀ d, dotv (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2))
        (dist (D.model.pts 0) (D.model.pts 1))
        (VS D.toDissection (ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2))
          (dist (D.model.pts 0) (D.model.pts 1))) S d) = ∑ e ∈ ICd D.toDissection S d, D.eLen e := by
      intro d
      unfold VS
      rw [dotv_sum]
      exact Finset.sum_congr rfl fun e _ => dotv_ecv (Erdos634.Draft.BeesonFan9.elen_cases D e)
    rw [dotv_sub, hd, hd, class_balance, sub_self]
  · obtain ⟨dS, hdS⟩ := interior_sum_by_segment D.toDissection f hodd
      (ev D.toDissection (dist (D.model.pts 1) (D.model.pts 2)) (dist (D.model.pts 0) (D.model.pts 2))
        (dist (D.model.pts 0) (D.model.pts 1)))
    refine ⟨dS, ?_⟩
    rw [← hdS, ← lemma25_tiles D.toDissection f _ m w0 h]
    exact lemma25_split D.toDissection f _

end Erdos634.Draft.BeesonRF23

#print axioms Erdos634.Draft.BeesonRF23.eDir_par
#print axioms Erdos634.Draft.BeesonRF23.class_balance
#print axioms Erdos634.Draft.BeesonRF23.interior_sum_by_segment
#print axioms Erdos634.Draft.BeesonRF23.lemma25_maxseg
