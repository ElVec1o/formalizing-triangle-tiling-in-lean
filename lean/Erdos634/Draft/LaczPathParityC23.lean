import Erdos634.Draft.LaczPathParityC22

/-!
# Path parity (K), chunk C23: existence of the straddling tile; `|MidAt| = [Up] + [Down]`; `|AtV| = |ExtAt| + |MidAt|` (NOTE, UNAUDITED)
Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.
-/

open scoped Classical
open Filter Topology

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry

theorem exists_straddler_up {N : ℕ} (D : Dissection N) (hd : ∀ i, DistinctX (D.tile i)) {V : Plane}
    (hV : V ∈ D.target.carrier) (hu : Up D V) : ∃ j ∈ MidAt D V, ∃ Q ∈ (D.tile j).carrier, Q 0 = V 0 ∧ V 1 < Q 1 := by
  obtain ⟨Q, hQ, hQ0, hQ1⟩ := hu
  by_contra H
  push_neg at H
  let p : ℝ → Plane := fun s => V + s • (Q - V)
  have hp : Continuous p := by fun_prop
  have hp0 : p 0 = V := by simp [p]
  -- no tile contains V together with an up point
  have key : ∀ j, V ∈ (D.tile j).carrier → ∀ s : ℝ, 0 < s → p s ∉ (D.tile j).carrier := by
    intro j hjV s hs hps
    have hc0 : p s 0 = V 0 := by simp [p, hQ0]
    have hc1 : V 1 < p s 1 := by simp only [p, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; nlinarith
    -- then j is a straddler
    have hmid : j ∈ MidAt D V := by
      simp only [MidAt, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hjV, ?_⟩
      have h1 := carrier_x_mem _ hjV
      refine ⟨lt_of_le_of_ne h1.1 ?_, lt_of_le_of_ne h1.2 ?_⟩
      · intro e
        have := extreme_lo (hd j) hjV hps (by rw [← e]) (by rw [hc0, ← e])
        rw [← this] at hc1; exact lt_irrefl _ hc1
      · intro e
        have := extreme_hi (hd j) hjV hps (by rw [e]) (by rw [hc0, e])
        rw [← this] at hc1; exact lt_irrefl _ hc1
    exact absurd hc1 (not_lt.2 (H j hmid (p s) hps hc0))
  have hev : ∀ j, ∀ᶠ s in 𝓝[>] (0 : ℝ), p s ∉ (D.tile j).carrier := by
    intro j
    by_cases hjV : V ∈ (D.tile j).carrier
    · filter_upwards [self_mem_nhdsWithin] with s hs using key j hjV s hs
    · have hop : IsOpen ((D.tile j).carrier)ᶜ := (D.tile j).isCompact.isClosed.isOpen_compl
      have : ∀ᶠ s in 𝓝 (0 : ℝ), p s ∈ ((D.tile j).carrier)ᶜ := hp.continuousAt.eventually (hop.mem_nhds (by rw [hp0]; exact hjV))
      exact (this.filter_mono nhdsWithin_le_nhds)
  have hall := (eventually_all.2 hev)
  obtain ⟨s, hs1, hs2⟩ := (hall.and (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
  have hpt : p s ∈ D.target.carrier := by
    have := D.target.convex hV hQ (a := 1 - s) (b := s) (by linarith [hs2.2]) hs2.1.le (by ring)
    convert this using 1
    simp [p]; module
  rw [← D.covers] at hpt
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hpt
  exact hs1 j hj

theorem exists_straddler_down {N : ℕ} (D : Dissection N) (hd : ∀ i, DistinctX (D.tile i)) {V : Plane}
    (hV : V ∈ D.target.carrier) (hu : Down D V) : ∃ j ∈ MidAt D V, ∃ Q ∈ (D.tile j).carrier, Q 0 = V 0 ∧ Q 1 < V 1 := by
  obtain ⟨Q, hQ, hQ0, hQ1⟩ := hu
  by_contra H
  push_neg at H
  let p : ℝ → Plane := fun s => V + s • (Q - V)
  have hp : Continuous p := by fun_prop
  have hp0 : p 0 = V := by simp [p]
  have key : ∀ j, V ∈ (D.tile j).carrier → ∀ s : ℝ, 0 < s → p s ∉ (D.tile j).carrier := by
    intro j hjV s hs hps
    have hc0 : p s 0 = V 0 := by simp [p, hQ0]
    have hc1 : p s 1 < V 1 := by simp only [p, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; nlinarith
    have hmid : j ∈ MidAt D V := by
      simp only [MidAt, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hjV, ?_⟩
      have h1 := carrier_x_mem _ hjV
      refine ⟨lt_of_le_of_ne h1.1 ?_, lt_of_le_of_ne h1.2 ?_⟩
      · intro e
        have := extreme_lo (hd j) hjV hps (by rw [← e]) (by rw [hc0, ← e])
        rw [← this] at hc1; exact lt_irrefl _ hc1
      · intro e
        have := extreme_hi (hd j) hjV hps (by rw [e]) (by rw [hc0, e])
        rw [← this] at hc1; exact lt_irrefl _ hc1
    exact absurd hc1 (not_lt.2 (H j hmid (p s) hps hc0))
  have hev : ∀ j, ∀ᶠ s in 𝓝[>] (0 : ℝ), p s ∉ (D.tile j).carrier := by
    intro j
    by_cases hjV : V ∈ (D.tile j).carrier
    · filter_upwards [self_mem_nhdsWithin] with s hs using key j hjV s hs
    · have hop : IsOpen ((D.tile j).carrier)ᶜ := (D.tile j).isCompact.isClosed.isOpen_compl
      have : ∀ᶠ s in 𝓝 (0 : ℝ), p s ∈ ((D.tile j).carrier)ᶜ := hp.continuousAt.eventually (hop.mem_nhds (by rw [hp0]; exact hjV))
      exact (this.filter_mono nhdsWithin_le_nhds)
  have hall := (eventually_all.2 hev)
  obtain ⟨s, hs1, hs2⟩ := (hall.and (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
  have hpt : p s ∈ D.target.carrier := by
    have := D.target.convex hV hQ (a := 1 - s) (b := s) (by linarith [hs2.2]) hs2.1.le (by ring)
    convert this using 1
    simp [p]; module
  rw [← D.covers] at hpt
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hpt
  exact hs1 j hj

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.exists_straddler_up
