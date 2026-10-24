import Erdos634.Draft.BeesonL82E

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP M3c: a chain edge in `[Q, R]` ending at a straddled `R` is impossible (`supp_end_contra`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 (i): "R is not a vertex of a tile on the other side"), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.
-/

open Erdos634.Geometry Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL81 Erdos634.BeesonFan5 Erdos634.Draft.BeesonL77

namespace Erdos634.Draft.BeesonL82

variable {N : ℕ}

theorem supp_end_contra (D : Dissection N) {g : Plane →ₗ[ℝ] ℝ} {g0 : ℝ} (hg : g ≠ 0) {Q Y : Plane} (hv : Y - Q ≠ 0)
    (hgQ : g Q = g0) (hgY : g Y = g0) {ρ : ℝ} (hρ : 0 < ρ) {st : Fin N × Fin 3} (hst : st ∈ D.lineChain g g0)
    (hstr : Q + ρ • (Y - Q) ∈ openSegment ℝ ((D.tile st.1).pts st.2) ((D.tile st.1).pts (st.2 + 1)))
    {i : Fin N} {m : Fin 3} (hmem : (i, m + 1) ∈ D.lineChain g g0)
    (hS : Supp D Q (Q + ρ • (Y - Q)) i m) (hnz : crX Q (Q + ρ • (Y - Q)) ((D.tile i).pts m) ≠ 0)
    {k : Fin 3} (hk : (D.tile i).pts k = Q + ρ • (Y - Q)) : False := by
  obtain ⟨hA, hB⟩ := hS
  have hne : ∀ a b : Fin 3, a ≠ b → (D.tile i).pts a ≠ (D.tile i).pts b := fun a b h h' =>
    h ((D.tile i).indep.injective h')
  have hk3 : ∀ k m : Fin 3, k = m ∨ k = m + 1 ∨ k = m + 2 := by decide
  have hn1 : ∀ m : Fin 3, m + 1 ≠ m + 2 := by decide
  have hv' : (-1 : ℝ) • (Y - Q) ≠ 0 := smul_ne_zero (by norm_num) hv
  obtain ⟨a, b, ha, hb⟩ := pt_on_ray hv hg hgQ hgY hst (x := ρ) (k := -1) (by norm_num)
  have hback : ∀ p, p ∈ segment ℝ Q (Q + ρ • (Y - Q)) → p ≠ Q + ρ • (Y - Q) →
      ∃ s : ℝ, 0 < s ∧ p = Q + ρ • (Y - Q) + s • ((-1 : ℝ) • (Y - Q)) := by
    intro p hp hpR
    obtain ⟨θ, hθ0, hθ1, rfl⟩ := seg_param hp
    refine ⟨(1 - θ) * ρ, ?_, ?_⟩
    · rcases hθ1.lt_or_eq with h | h
      · have : 0 < 1 - θ := by linarith
        positivity
      · exfalso; apply hpR; rw [h, one_smul]; abel
    · rw [add_sub_cancel_left]; module
  rcases hk3 k m with rfl | rfl | rfl
  · apply hnz; rw [hk, crX_eq]; simp
  · obtain ⟨s, hs, hsE⟩ := hback _ hB (fun h => hne _ _ (hn1 m).symm (h.trans hk.symm))
    exact no_straddle_ray D g g0 hg hv' hmem hst hs (Or.inl ⟨hk, by show (D.tile i).pts (m + 1 + 1) = _; rw [fin3_c]; exact hsE⟩) ha hb hstr
  · obtain ⟨s, hs, hsE⟩ := hback _ hA (fun h => hne _ _ (hn1 m) (h.trans hk.symm))
    exact no_straddle_ray D g g0 hg hv' hmem hst hs (Or.inr ⟨by show (D.tile i).pts (m + 1 + 1) = _; rw [fin3_c]; exact hk, hsE⟩) ha hb hstr

end Erdos634.Draft.BeesonL82

#print axioms Erdos634.Draft.BeesonL82.supp_end_contra
