import Erdos634.Draft.LaczPathParityC24

/-!
# Path parity (K), chunk C25: jump of the rank at an event, and local constancy of the rank off events (NOTE, UNAUDITED)
Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.  Extracted from the proof of C9 (`rk_parity_const`), without the evenness hypothesis:
`rk_jump`: across `e`, `rk` changes by the number of tiles below `i` with an endpoint at `e`, mod 2.
-/

open Filter Topology Set

namespace Erdos634.Draft.LaczPathParityC

open scoped Classical

variable {ι : Type*} [Fintype ι]

theorem rk_jump (l r : ι → ℝ) (hlr : ∀ j, l j < r j) (lt : ι → ι → Prop) (i : ι) (e : ℝ) :
    ∃ δ > 0, ∀ s1 s2 : ℝ, e - δ < s1 → s1 < e → e < s2 → s2 < e + δ →
      (rk l r lt i s2 : ZMod 2) = (rk l r lt i s1 : ZMod 2) +
        (((Finset.univ.filter (fun j => lt j i ∧ (l j = e ∨ r j = e))).card : ℕ) : ZMod 2) := by
  have hnb : ∀ j, ∀ᶠ u in 𝓝 e, (u ∈ Ioo (l j) (r j) ↔
      (e ∈ Ioo (l j) (r j) ∨ (e = l j ∧ e < u) ∨ (e = r j ∧ u < e))) := by
    intro j
    by_cases hA : e ∈ Ioo (l j) (r j)
    · filter_upwards [Ioo_mem_nhds hA.1 hA.2] with u hu using ⟨fun _ => Or.inl hA, fun _ => hu⟩
    · by_cases h1 : e = l j
      · have hr := hlr j
        filter_upwards [Iio_mem_nhds (show e < r j by rw [h1]; exact hr)] with u hu
        constructor
        · intro h; right; left; exact ⟨h1, by rw [h1]; exact h.1⟩
        · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
          · exact absurd h hA
          · exact ⟨by rw [← h1]; exact h, hu⟩
          · exact absurd (h1.symm.trans h) (ne_of_lt hr)
      · by_cases h2 : e = r j
        · have hl := hlr j
          filter_upwards [Ioi_mem_nhds (show l j < e by rw [h2]; exact hl)] with u hu
          constructor
          · intro h; right; right; exact ⟨h2, by rw [h2]; exact h.2⟩
          · rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
            · exact absurd h hA
            · exact absurd (h.symm.trans h2) (ne_of_lt hl)
            · exact ⟨hu, by rw [← h2]; exact h⟩
        · have hcl : e ∉ Icc (l j) (r j) := fun h =>
            hA ⟨lt_of_le_of_ne h.1 (Ne.symm h1), lt_of_le_of_ne h.2 h2⟩
          filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hcl] with u hu
          constructor
          · intro h; exact absurd (Ioo_subset_Icc_self h) hu
          · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
            · exact absurd h hA
            · exact absurd h h1
            · exact absurd h h2
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((eventually_all).2 hnb)
  refine ⟨ε, hε, fun s1 s2 h1 h2 h3 h4 => ?_⟩
  have p1 := hball (y := s1) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have p2 := hball (y := s2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have hcard : ∀ u, (rk l r lt i u : ZMod 2) = ∑ j, if (lt j i ∧ u ∈ Ioo (l j) (r j)) then (1 : ZMod 2) else 0 := by
    intro u; unfold rk; rw [Finset.card_filter]; push_cast; rfl
  have hev' : (((Finset.univ.filter (fun j => lt j i ∧ (l j = e ∨ r j = e))).card : ℕ) : ZMod 2) =
      ∑ j, if (lt j i ∧ (l j = e ∨ r j = e)) then (1 : ZMod 2) else 0 := by
    rw [Finset.card_filter]; push_cast; rfl
  have key : ∀ j, (if (lt j i ∧ s2 ∈ Ioo (l j) (r j)) then (1 : ZMod 2) else 0) =
      (if (lt j i ∧ s1 ∈ Ioo (l j) (r j)) then (1 : ZMod 2) else 0) +
      (if (lt j i ∧ (l j = e ∨ r j = e)) then (1 : ZMod 2) else 0) := by
    intro j
    have a1 := (p1 j); have a2 := (p2 j)
    have hlj := hlr j
    by_cases hl : lt j i
    · by_cases hA : e ∈ Ioo (l j) (r j)
      · have : s1 ∈ Ioo (l j) (r j) := a1.2 (Or.inl hA)
        have : s2 ∈ Ioo (l j) (r j) := a2.2 (Or.inl hA)
        have hne : ¬ (l j = e ∨ r j = e) := fun h => by
          rcases h with h | h <;> [exact absurd hA.1 (by rw [h]; exact lt_irrefl _); exact absurd hA.2 (by rw [h]; exact lt_irrefl _)]
        rw [if_pos ⟨hl, ‹s2 ∈ _›⟩, if_pos ⟨hl, ‹s1 ∈ _›⟩, if_neg (fun h => hne h.2)]; simp
      · by_cases hle : e = l j
        · have n1 : s1 ∉ Ioo (l j) (r j) := fun h => by
            rcases a1.1 h with h' | ⟨_, h'⟩ | ⟨h', _⟩
            · exact hA h'
            · linarith
            · linarith
          have n2 : s2 ∈ Ioo (l j) (r j) := a2.2 (Or.inr (Or.inl ⟨hle, h3⟩))
          rw [if_pos ⟨hl, n2⟩, if_neg (fun h => n1 h.2), if_pos ⟨hl, Or.inl hle.symm⟩]; simp
        · by_cases hre : e = r j
          · have n1 : s1 ∈ Ioo (l j) (r j) := a1.2 (Or.inr (Or.inr ⟨hre, h2⟩))
            have n2 : s2 ∉ Ioo (l j) (r j) := fun h => by
              rcases a2.1 h with h' | ⟨h', _⟩ | ⟨_, h'⟩
              · exact hA h'
              · exact hle h'
              · linarith
            rw [if_neg (fun h => n2 h.2), if_pos ⟨hl, n1⟩, if_pos ⟨hl, Or.inr hre.symm⟩]; decide
          · have n1 : s1 ∉ Ioo (l j) (r j) := fun h => by
              rcases a1.1 h with h' | ⟨h', _⟩ | ⟨h', _⟩
              · exact hA h'
              · exact hle h'
              · exact hre h'
            have n2 : s2 ∉ Ioo (l j) (r j) := fun h => by
              rcases a2.1 h with h' | ⟨h', _⟩ | ⟨h', _⟩
              · exact hA h'
              · exact hle h'
              · exact hre h'
            have hne : ¬ (l j = e ∨ r j = e) := fun h => by
              rcases h with h | h
              · exact hle h.symm
              · exact hre h.symm
            rw [if_neg (fun h => n2 h.2), if_neg (fun h => n1 h.2), if_neg (fun h => hne h.2)]; simp
    · simp only [hl, false_and, if_false, add_zero]
  show (rk l r lt i s2 : ZMod 2) = (rk l r lt i s1 : ZMod 2) + (((Finset.univ.filter (fun j => lt j i ∧ (l j = e ∨ r j = e))).card : ℕ) : ZMod 2)
  rw [hcard s1, hcard s2]
  simp_rw [key]
  rw [Finset.sum_add_distrib, ← hev']

theorem rk_local (l r : ι → ℝ) (lt : ι → ι → Prop) (i : ι) (s : ℝ) (hs : ∀ j, s ≠ l j ∧ s ≠ r j) :
    ∀ᶠ u in 𝓝 s, (rk l r lt i u : ZMod 2) = (rk l r lt i s : ZMod 2) := by
  have hind : ∀ j, ∀ᶠ u in 𝓝 s, (u ∈ Ioo (l j) (r j) ↔ s ∈ Ioo (l j) (r j)) := by
    intro j
    by_cases hs' : s ∈ Ioo (l j) (r j)
    · filter_upwards [Ioo_mem_nhds hs'.1 hs'.2] with u hu using ⟨fun _ => hs', fun _ => hu⟩
    · have hcl : s ∉ Icc (l j) (r j) := fun h => hs' ⟨lt_of_le_of_ne h.1 (Ne.symm (hs j).1), lt_of_le_of_ne h.2 (hs j).2⟩
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hcl] with u hu
      exact ⟨fun h => absurd (Ioo_subset_Icc_self h) hu, fun h => absurd h hs'⟩
  filter_upwards [(eventually_all).2 hind] with u hu
  have hfe : Finset.univ.filter (fun j => lt j i ∧ u ∈ Ioo (l j) (r j)) =
      Finset.univ.filter (fun j => lt j i ∧ s ∈ Ioo (l j) (r j)) :=
    Finset.filter_congr (fun j _ => and_congr_right (fun _ => hu j))
  unfold rk; rw [hfe]

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.rk_jump
