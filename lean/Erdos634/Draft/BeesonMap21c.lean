import Erdos634.Draft.BeesonMap21b

/-!
# Beeson map, batch 21c: I-L10.2 (centres versus stars: `S + 1 = C`)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7, Lemmas 10.1 and 10.2), Roșu, Zhang, Laczkovich, Paliy, Herdt.
Formalization debt, not progress on the /goal outcomes.

Printed Lemma 10.2: tile `(alpha, beta, gamma)`, `gamma = 2 alpha`, `alpha` not a rational multiple of `pi`.  `C` = number of
centres, `S` = number of stars, double interior stars counted twice; then `S + 1 = C`.

Here the vertex-figure classification of printed Sect. 10.1 is DERIVED from the angle sums (`l10_1_boundary` in 21b and
`l10_1_interior` below, the latter being the interior counterpart: angle sum `2 pi` forces `n1 = 2` and
`(n0,n2) in {(6,0),(4,1),(2,2),(0,3)}`).  Types of non-corner vertices (multiplicities `(n0,n1,n2)` of angles `alpha, beta, gamma`):
normal boundary `(1,1,1)`, star `(3,1,0)`, normal interior `(2,2,2)`, centre `(0,2,3)`, single interior star `(4,2,1)`,
double interior star `(6,2,0)`.  As the printed proof shows (and the printed statement leaves implicit), "stars" are counted
as: boundary stars + single interior stars + 2 x double interior stars (each single interior star is balanced by one centre,
each double by two).  Inputs: the three corners `A,B,C` carry `3` alpha angles and `1` beta angle in total (`A, C`: alpha;
`B`: `alpha + beta`), and the three angle counts over all vertices equal the number `N` of tiles.  NOT included: the bridge
from a real dissection to the multiplicity function `m` (that is `Geometry.vertex_multiplicities` plus the incidence count);
there is no restriction other than the angle-sum hypothesis.
-/

open scoped Classical

namespace Erdos634.BeesonMap21c

/-- Interior vertices: angle sum `2 pi`. -/
theorem l10_1_interior {α : ℝ} (hα : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) (n0 n1 n2 : ℕ)
    (h : (n0 : ℝ) * α + n1 * (Real.pi - 3 * α) + n2 * (2 * α) = 2 * Real.pi) :
    n1 = 2 ∧ n0 + 2 * n2 = 6 := by
  have hpi := Real.pi_pos
  have key : ((n0 : ℝ) + 2 * n2 - 3 * n1) * α = (2 - (n1 : ℝ)) * Real.pi := by linarith
  have hn1 : n1 = 2 := by
    by_contra hne
    have hd : ((n0 : ℝ) + 2 * n2 - 3 * n1) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at key
      have : (2 - (n1 : ℝ)) = 0 := by
        rcases mul_eq_zero.mp key.symm with h1 | h1
        · exact h1
        · exact absurd h1 hpi.ne'
      apply hne
      have : (n1 : ℝ) = 2 := by linarith
      exact_mod_cast this
    apply hα
    refine ⟨((2 - (n1 : ℚ)) / ((n0 : ℚ) + 2 * n2 - 3 * n1)), ?_⟩
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hd]
    linarith
  subst hn1
  push_cast at h key
  refine ⟨rfl, ?_⟩
  by_contra hne
  have hd : ((n0 : ℝ) + 2 * n2 - 3 * 2) ≠ 0 := by
    intro h0
    apply hne
    have : (n0 : ℝ) + 2 * n2 = 6 := by linarith
    exact_mod_cast this
  have : α * ((n0 : ℝ) + 2 * n2 - 3 * 2) = 0 := by linarith
  rcases mul_eq_zero.mp this with h1 | h1
  · exact hα ⟨0, by simp [h1]⟩
  · exact hd h1

/-- The angle sum of a vertex with `n0, n1, n2` angles `alpha, beta, gamma`. -/
noncomputable def angsum (α : ℝ) (n : ℕ × ℕ × ℕ) : ℝ :=
  (n.1 : ℝ) * α + n.2.1 * (Real.pi - 3 * α) + n.2.2 * (2 * α)

/-- **Lemma 10.2 (Beeson).**  `C = S + 1`, `S` = (boundary stars) + (single interior stars) + 2 (double interior stars). -/
theorem l10_2_count {V : Type*} [Fintype V] {α : ℝ} (hα : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi)
    (m : V → ℕ × ℕ × ℕ) (hv : ∀ v, angsum α (m v) = Real.pi ∨ angsum α (m v) = 2 * Real.pi) (N : ℕ)
    (hA : ∑ v, (m v).1 + 3 = N) (hB : ∑ v, (m v).2.1 + 1 = N) (hG : ∑ v, (m v).2.2 = N) :
    (Finset.univ.filter fun v => m v = (0, 2, 3)).card =
      (Finset.univ.filter fun v => m v = (3, 1, 0)).card + (Finset.univ.filter fun v => m v = (4, 2, 1)).card +
        2 * (Finset.univ.filter fun v => m v = (6, 2, 0)).card + 1 := by
  have hpt : ∀ v, ((m v).1 : ℤ) - (m v).2.2 =
      3 * ((if m v = (3, 1, 0) then 1 else 0) + (if m v = (4, 2, 1) then 1 else 0) + 2 * (if m v = (6, 2, 0) then 1 else 0)
        - (if m v = (0, 2, 3) then 1 else 0)) := by
    intro v
    have hvv := hv v
    generalize m v = n at hvv ⊢
    obtain ⟨n0, n1, n2⟩ := n
    unfold angsum at hvv
    simp only at hvv
    rcases hvv with hh | hh
    · obtain ⟨h1, h2⟩ := Erdos634.Draft.LaczFormal.RG.l10_1_boundary hα n0 n1 n2 hh
      subst h1
      rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    · obtain ⟨h1, h2⟩ := l10_1_interior hα n0 n1 n2 hh
      subst h1
      have h3 : n2 ≤ 3 := by omega
      interval_cases n2
      · obtain rfl : n0 = 6 := by omega
        simp
      · obtain rfl : n0 = 4 := by omega
        simp
      · obtain rfl : n0 = 2 := by omega
        simp
      · obtain rfl : n0 = 0 := by omega
        simp
  have hA' : (∑ v, ((m v).1 : ℤ)) = (N : ℤ) - 3 := by
    have : ((∑ v, (m v).1 : ℕ) : ℤ) = (N : ℤ) - 3 := by omega
    simpa using this
  have hG' : (∑ v, ((m v).2.2 : ℤ)) = (N : ℤ) := by exact_mod_cast hG
  have hsum : ∑ v, (((m v).1 : ℤ) - (m v).2.2) = -3 := by
    rw [Finset.sum_sub_distrib, hA', hG']; ring
  rw [Finset.sum_congr rfl (fun v _ => hpt v)] at hsum
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_boole] at hsum
  omega

/-- Non-vacuity of `l10_2_count`'s hypotheses (printed Example: one centre, no stars, corners counted as a star): `alpha = 1`,
`V` = one vertex of type centre `(0,2,3)` (angle sum `2 pi`), `N = 3`; the conclusion reads `1 = 0 + 0 + 0 + 1`. -/
theorem l10_2_count_hyps_sat :
    ∃ (α : ℝ) (_ : ¬ ∃ q : ℚ, α = (q : ℝ) * Real.pi) (m : Fin 1 → ℕ × ℕ × ℕ) (N : ℕ),
      (∀ v, angsum α (m v) = Real.pi ∨ angsum α (m v) = 2 * Real.pi) ∧
      ∑ v, (m v).1 + 3 = N ∧ ∑ v, (m v).2.1 + 1 = N ∧ ∑ v, (m v).2.2 = N ∧ m 0 = (0, 2, 3) := by
  have hirr : ¬ ∃ q : ℚ, (1 : ℝ) = (q : ℝ) * Real.pi := by
    rintro ⟨q, hq⟩
    have hq0 : (q : ℝ) ≠ 0 := by rintro h; rw [h] at hq; norm_num at hq
    have : Real.pi = ((q⁻¹ : ℚ) : ℝ) := by push_cast; field_simp; linarith
    exact irrational_pi ⟨q⁻¹, this.symm⟩
  refine ⟨1, hirr, fun _ => (0, 2, 3), 3, ?_, by simp, by simp, by simp, rfl⟩
  intro v
  right
  simp only [angsum]
  push_cast
  ring

end Erdos634.BeesonMap21c

#print axioms Erdos634.BeesonMap21c.l10_2_count
#print axioms Erdos634.BeesonMap21c.l10_1_interior
