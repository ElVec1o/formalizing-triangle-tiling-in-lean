import Erdos634.Draft.LaczPathParityC7

/-!
# Path parity (K), chunk C8: a Z/2 function that is locally constant off finitely many events and does not jump at them is constant
(NOTE, UNAUDITED).  Credit: Beeson (Lemma 12), Laczkovich, Beeson-Zhang.  Real analysis only; this is the sweep skeleton for (S).
-/

open Filter Topology Set

namespace Erdos634.Draft.LaczPathParityC

theorem parity_const_of_events {f : ℝ → ZMod 2} {a b : ℝ} (E : Finset ℝ)
    (hloc : ∀ t ∈ Ioo a b, t ∉ E → ∀ᶠ s in 𝓝 t, f s = f t)
    (hev : ∀ e ∈ E, e ∈ Ioo a b → ∃ δ > 0, ∀ s s', e - δ < s → s < e → e < s' → s' < e + δ → f s = f s')
    {t t' : ℝ} (ht : t ∈ Ioo a b) (ht' : t' ∈ Ioo a b) (hnt : t ∉ E) (hnt' : t' ∉ E) : f t = f t' := by
  classical
  -- value at an event: the left value
  have hL : ∀ e : ℝ, ∃ c : ZMod 2, e ∈ E → e ∈ Ioo a b → ∃ δ > 0, ∀ s, e - δ < s → s < e + δ → s ≠ e → (s ∉ E) → f s = c := by
    intro e
    by_cases h : e ∈ E ∧ e ∈ Ioo a b
    · obtain ⟨δ, hδ, hs⟩ := hev e h.1 h.2
      -- shrink so that no other event is in the neighbourhood
      have hclosed : IsClosed ((E.erase e : Finset ℝ) : Set ℝ) := (E.erase e).finite_toSet.isClosed
      have hnot : e ∉ ((E.erase e : Finset ℝ) : Set ℝ) := by simp
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl e hnot
      refine ⟨f (e - min δ r / 2), fun _ _ => ⟨min δ r, lt_min hδ hr, fun s h1 h2 hse hsE => ?_⟩⟩
      have hm : 0 < min δ r := lt_min hδ hr
      have hmδ : min δ r ≤ δ := min_le_left _ _
      have hmr : min δ r ≤ r := min_le_right _ _
      have hpos : (e - min δ r / 2) < e := by linarith
      have hp1 : e - δ < e - min δ r / 2 := by linarith
      have hq : e < e + min δ r / 2 := by linarith
      have hq1 : e + min δ r / 2 < e + δ := by linarith
      rcases lt_or_gt_of_ne hse with hlt | hgt
      · rw [hs s (e + min δ r / 2) (by linarith) hlt hq hq1, ← hs _ _ hp1 hpos hq hq1]
      · rw [← hs _ s hp1 hpos hgt (by linarith)]
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose c hc using hL
  let g : ℝ → ZMod 2 := fun s => if s ∈ E then c s else f s
  have hEc : IsClosed (E : Set ℝ) := E.finite_toSet.isClosed
  have hg : ContinuousOn g (Ioo a b) := by
    intro t0 ht0
    refine ContinuousAt.continuousWithinAt ?_
    suffices h : ∀ᶠ s in 𝓝 t0, g s = g t0 from continuousAt_const.congr (h.mono fun s hs => hs.symm)
    by_cases h0 : t0 ∈ E
    · obtain ⟨δ, hδ, hcδ⟩ := hc t0 h0 ht0
      have hE' : ∀ᶠ s in 𝓝 t0, s ∉ ((E.erase t0 : Finset ℝ) : Set ℝ) :=
        (((E.erase t0).finite_toSet.isClosed).isOpen_compl.mem_nhds (by simp))
      have hn : ∀ᶠ s in 𝓝 t0, t0 - δ < s ∧ s < t0 + δ :=
        (Ioo_mem_nhds (by linarith) (by linarith))
      filter_upwards [hE', hn] with s hs1 hs2
      by_cases hs0 : s = t0
      · rw [hs0]
      · have hsE : s ∉ E := by
          intro hsE; exact hs1 (by simp [hs0, hsE])
        have : g s = f s := by simp [g, hsE]
        rw [this]; simp only [g, h0, if_true]
        exact hcδ s hs2.1 hs2.2 hs0 hsE
    · have h1 : ∀ᶠ s in 𝓝 t0, s ∉ (E : Set ℝ) := hEc.isOpen_compl.mem_nhds h0
      filter_upwards [h1, hloc t0 ht0 h0] with s hs hf
      simp only [g, Finset.mem_coe] at *
      simp [hs, h0, hf]
  have := (isPreconnected_Ioo (a := a) (b := b)).constant hg ht ht'
  simpa [g, hnt, hnt'] using this

end Erdos634.Draft.LaczPathParityC

#print axioms Erdos634.Draft.LaczPathParityC.parity_const_of_events
