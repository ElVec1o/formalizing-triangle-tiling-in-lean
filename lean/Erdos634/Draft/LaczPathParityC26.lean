import Erdos634.Draft.LaczPathParityC25

/-!
# Path parity (K), chunk C26: the correction function `fval` and its jumps (NOTE, UNAUDITED)
Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.  Formalization debt, not progress on /goal.
`BV D`: bottom-type tiling vertices (target points above, none below, on the vertical line).  `cost V = |AtV| + 1 (mod 2)`.
`fval D t = sum of cost V over V in BV with V.0 < t`.  Local constancy off the corner abscissas and the jump at each abscissa.
-/

open scoped Classical
open Filter Topology Set

namespace Erdos634.Draft.LaczPathParityC

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

noncomputable def BV {N : ℕ} (D : Dissection N) : Finset Plane := (cornerPts D).filter (fun V => Up D V ∧ ¬ Down D V)

noncomputable def cost {N : ℕ} (D : Dissection N) (V : Plane) : ZMod 2 := (Fintype.card (AtV D V) : ZMod 2) + 1

noncomputable def fval {N : ℕ} (D : Dissection N) (t : ℝ) : ZMod 2 := ∑ V ∈ BV D, if V 0 < t then cost D V else 0

theorem fval_local {N : ℕ} (D : Dissection N) (t : ℝ) (ht : ∀ V ∈ cornerPts D, t ≠ V 0) :
    ∀ᶠ u in 𝓝 t, fval D u = fval D t := by
  have : ∀ V ∈ BV D, ∀ᶠ u in 𝓝 t, (V 0 < u ↔ V 0 < t) := by
    intro V hV
    have hne : t ≠ V 0 := ht V (Finset.mem_filter.1 hV).1
    rcases lt_or_gt_of_ne hne with h | h
    · filter_upwards [Iio_mem_nhds h] with u hu
      exact ⟨fun h' => absurd h' (not_lt.2 hu.le), fun h' => absurd h' (not_lt.2 h.le)⟩
    · filter_upwards [Ioi_mem_nhds h] with u hu
      exact ⟨fun _ => h, fun _ => hu⟩
  filter_upwards [(Filter.eventually_all_finset (BV D)).2 this] with u hu
  unfold fval
  exact Finset.sum_congr rfl (fun V hV => by rw [if_congr (hu V hV) rfl rfl])

theorem fval_jump {N : ℕ} (D : Dissection N) (e : ℝ) :
    ∃ δ > 0, ∀ s1 s2 : ℝ, e - δ < s1 → s1 < e → e < s2 → s2 < e + δ →
      fval D s2 = fval D s1 + ∑ V ∈ (BV D).filter (fun V => V 0 = e), cost D V := by
  have h1 : ∀ V ∈ BV D, ∀ᶠ u in 𝓝 e, (V 0 ≠ e → (V 0 < u ↔ V 0 < e)) := by
    intro V hV
    by_cases hne : V 0 = e
    · exact Filter.Eventually.of_forall (fun u h => absurd hne h)
    · rcases lt_or_gt_of_ne (Ne.symm hne) with h | h
      · filter_upwards [Iio_mem_nhds h] with u hu _
        exact ⟨fun h' => absurd h' (not_lt.2 hu.le), fun h' => absurd h' (not_lt.2 h.le)⟩
      · filter_upwards [Ioi_mem_nhds h] with u hu _
        exact ⟨fun _ => h, fun _ => hu⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((Filter.eventually_all_finset (BV D)).2 h1)
  refine ⟨ε, hε, fun s1 s2 a b c d => ?_⟩
  have p1 := hball (y := s1) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have p2 := hball (y := s2) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  unfold fval
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun V hV => ?_)
  by_cases hVe : V 0 = e
  · rw [if_pos hVe, if_pos (by linarith : V 0 < s2), if_neg (by linarith : ¬ V 0 < s1)]; ring
  · rw [if_neg hVe, add_zero, if_congr ((p2 V hV) hVe) rfl rfl, if_congr ((p1 V hV) hVe) rfl rfl]

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.fval_jump
