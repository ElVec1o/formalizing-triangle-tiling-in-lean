import Erdos634.Draft.BeesonFan8Straight

/-!
# SpokeLabels 8, part 4: a point `P` of the side line gives a direction `P - V` on the line of the virtual sector; a tile ray on it touches the virtual sector

NOTE, UNAUDITED.  Credit: Beeson-Rosu (Lemma 31), Beeson, Laczkovich, Zhang, Paliy.  Formalization debt, not progress on the /goal outcomes.

* `Tgt_of_ray`: if `V + t u` is in the target for all small `t > 0` then `toV2 u` is in `F.Tgt`.
* `side_dir_crs_zero`: `V` on the open side `m`, `P` in the target with `coord m P = 0`: `crs (pe ()) (toV2 (P - V)) = 0`.
* `wall_adjacent`: a tile `x` with the ray `toV2 (P - V)` as its second (resp. first) ray has `Par (pe ()) (q x)` (resp. `Par (p x) (qe ())`): it is next to the virtual sector.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem par_self {u : V2} (h : u ≠ 0) : Par u u := ⟨by unfold crs; ring, by have := nsq_pos h; unfold dt; unfold nsq at this; linarith⟩

theorem Tgt_of_ray {D : Dissection N} {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ) (u : Plane)
    (h : ∃ ε > 0, ∀ t : ℝ, 0 < t → t ≤ ε → V + t • u ∈ D.target.carrier) : toV2 u ∈ F.Tgt := by
  obtain ⟨ε, hε, H⟩ := h
  have hR := F.hR
  set t : ℝ := min ε (F.R / (2 * (‖u‖ + 1))) with ht
  have ht0 : 0 < t := lt_min hε (by positivity)
  have ht1 : t ≤ ε := min_le_left _ _
  have ht2 : t ≤ F.R / (2 * (‖u‖ + 1)) := min_le_right _ _
  have hd : dist (V + t • u) V < F.R := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
    have h1 : t * ‖u‖ ≤ F.R / (2 * (‖u‖ + 1)) * ‖u‖ := mul_le_mul_of_nonneg_right ht2 (norm_nonneg _)
    have h2 : F.R / (2 * (‖u‖ + 1)) * ‖u‖ < F.R := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg u]
    linarith
  have hmem := (F.hT _ hd).mp (H t ht0 ht1)
  have e : toV2 (V + t • u - V) = (t * (toV2 u).1, t * (toV2 u).2) := by simp [toV2]
  rw [e] at hmem
  exact F.Tgt_inv ht0 hmem

theorem side_dir_crs_zero {D : Dissection N} {V : Plane} (F : ExtFan D V Unit) (m : Fin 3)
    (h0 : D.target.basis.coord m V = 0) (hpos : ∀ j, j ≠ m → 0 < D.target.basis.coord j V)
    {P : Plane} (hP : P ∈ D.target.carrier) (hPm : D.target.basis.coord m P = 0) :
    crs (F.pe ()) (toV2 (P - V)) = 0 := by
  have hV : V ∈ D.target.carrier := by
    rw [D.target.carrier_eq_nonneg_coord]
    intro j
    by_cases hj : j = m
    · subst hj; exact h0.ge
    · exact (hpos j hj).le
  have hfwd : toV2 (P - V) ∈ F.Tgt := by
    refine Tgt_of_ray F _ ⟨1, one_pos, fun t ht ht1 => ?_⟩
    have : V + t • (P - V) = (1 - t) • V + t • P := by module
    rw [this]
    exact D.target.convex hV hP (by linarith) ht.le (by ring)
  have hbwd : toV2 (-(P - V)) ∈ F.Tgt := by
    have hcont : ∀ j, Continuous (D.target.basis.coord j) := fun j =>
      (D.target.basis.coord j).continuous_of_finiteDimensional
    have hopen : IsOpen {y : Plane | ∀ j, j ≠ m → 0 < D.target.basis.coord j y} := by
      have : {y : Plane | ∀ j, j ≠ m → 0 < D.target.basis.coord j y} =
          ⋂ j : Fin 3, {y : Plane | j ≠ m → 0 < D.target.basis.coord j y} := by ext y; simp
      rw [this]
      refine isOpen_iInter_of_finite fun j => ?_
      by_cases hj : j = m
      · simp [hj]
      · simp only [ne_eq, hj, not_false_eq_true, forall_true_left]
        exact isOpen_lt continuous_const (hcont j)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen V hpos
    refine Tgt_of_ray F _ ⟨r / (‖P - V‖ + 1), by positivity, fun t ht htε => ?_⟩
    have hY : V + t • (-(P - V)) = AffineMap.lineMap V P (-t) := by
      rw [AffineMap.lineMap_apply]; simp; module
    have hdist : dist (V + t • (-(P - V))) V < r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg, Real.norm_of_nonneg ht.le]
      have h1 : t * ‖P - V‖ ≤ r / (‖P - V‖ + 1) * ‖P - V‖ := mul_le_mul_of_nonneg_right htε (norm_nonneg _)
      have h2 : r / (‖P - V‖ + 1) * ‖P - V‖ < r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg (P - V)]
      linarith
    have hS := hball (Metric.mem_ball.mpr hdist)
    rw [D.target.carrier_eq_nonneg_coord]
    intro j
    by_cases hj : j = m
    · subst hj
      rw [hY, AffineMap.apply_lineMap, h0, hPm]; simp
    · exact (hS j hj).le
  have a : ¬ 0 < crs (F.pe ()) (toV2 (P - V)) := fun h => Tgt_halfplane F m h0 hpos h hfwd
  have b : ¬ 0 < crs (F.pe ()) (toV2 (-(P - V))) := fun h => Tgt_halfplane F m h0 hpos h hbwd
  have e : crs (F.pe ()) (toV2 (-(P - V))) = - crs (F.pe ()) (toV2 (P - V)) := by
    simp [crs, toV2]; ring
  rw [e] at b
  linarith [not_lt.mp a, not_lt.mp b]

/-- **Wall adjacency.**  A tile `x` of a side fan having the ray `toV2 (P - V)` (`P` on the side line, `P != V`, `P` in the target) as its second ray
is next to the virtual sector: `Par (pe ()) (q x)`; as its first ray: `Par (p x) (qe ())`. -/
theorem wall_adjacent {D : Dissection N} {V : Plane} (F : ExtFan D V Unit) (m : Fin 3)
    (h0 : D.target.basis.coord m V = 0) (hpos : ∀ j, j ≠ m → 0 < D.target.basis.coord j V)
    {P : Plane} (hP : P ∈ D.target.carrier) (hPm : D.target.basis.coord m P = 0) (hPV : P ≠ V) (x : AtV D V) :
    (toV2 (P - V) = F.q x → Par (F.pe ()) (F.q x)) ∧ (toV2 (P - V) = F.p x → Par (F.p x) (F.qe ())) := by
  have hcr := side_dir_crs_zero F m h0 hpos hP hPm
  have hd0 : toV2 (P - V) ≠ 0 := toV2_ne_zero (sub_ne_zero.mpr hPV)
  -- the neighbours across the ray are virtual
  constructor
  · intro hq
    obtain ⟨n, -, hn⟩ := F.hsurj (Sum.inl x)
    have hP' := F.hP n
    rw [hn] at hP'
    simp only [Sum.elim_inl] at hP'
    rcases ho : F.e (n + 1) with y | j
    · rw [ho] at hP'
      simp only [Sum.elim_inl] at hP'
      have hq' : F.q x = toV2 (P - V) := hq.symm
      exact (no_pair_across F m h0 hpos x y hcr hd0 (by rw [← hq']; exact par_self (F.hok x).ne_q)
        (by rw [← hq']; exact hP')).elim
    · rw [ho] at hP'
      simpa using hP'
  · intro hp
    obtain ⟨n, -, hn⟩ := F.hsurj (Sum.inl x)
    have hcard : 0 < Fintype.card (AtV D V ⊕ Unit) := Fintype.card_pos_iff.mpr ⟨Sum.inl x⟩
    have hP' := F.hP (n + Fintype.card (AtV D V ⊕ Unit) - 1)
    rw [show n + Fintype.card (AtV D V ⊕ Unit) - 1 + 1 = n + Fintype.card (AtV D V ⊕ Unit) by omega, F.hper, hn] at hP'
    simp only [Sum.elim_inl] at hP'
    rcases ho : F.e (n + Fintype.card (AtV D V ⊕ Unit) - 1) with y | j
    · rw [ho] at hP'
      simp only [Sum.elim_inl] at hP'
      have hp' : F.p x = toV2 (P - V) := hp.symm
      exact (no_pair_across F m h0 hpos y x hcr hd0 (by rw [← hp']; exact hP'.symm)
        (by rw [← hp']; exact par_self (F.hok x).ne_p)).elim
    · rw [ho] at hP'
      simpa using hP'

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.wall_adjacent
