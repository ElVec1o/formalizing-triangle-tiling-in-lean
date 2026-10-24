import Erdos634.Draft.BeesonL82D

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP M3b: sub-walls `[Q, R]` are internal; the only `Supp` edge at `Q` is the ray edge; no `Supp` far edge ends at a straddled `R`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 (i)), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.
-/

open Erdos634.Geometry Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL81 Erdos634.BeesonFan5 Erdos634.Draft.BeesonL77

namespace Erdos634.Draft.BeesonL82

variable {N : ℕ}

theorem R_mem_seg (Q Y : Plane) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) : Q + ρ • (Y - Q) ∈ segment ℝ Q Y :=
  ⟨1 - ρ, ρ, by linarith, h0, by ring, by module⟩

theorem edge_sub_ray (D : Dissection N) {X v : Plane} {ρ s : ℝ} (hρ : 0 < ρ) (hs : 0 < s) (hsρ : s ≤ ρ) {e : Fin N × Fin 3}
    (a : ((D.tile e.1).pts e.2 = X ∧ (D.tile e.1).pts (e.2 + 1) = X + s • v) ∨
         ((D.tile e.1).pts (e.2 + 1) = X ∧ (D.tile e.1).pts e.2 = X + s • v)) :
    (D.tile e.1).edge e.2 ⊆ segment ℝ X (X + ρ • v) := by
  have hX : X ∈ segment ℝ X (X + ρ • v) := left_mem_segment _ _ _
  have hP : X + s • v ∈ segment ℝ X (X + ρ • v) := pt_on_seg hρ hs.le hsρ
  show segment ℝ _ _ ⊆ _
  rcases a with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact (convex_segment _ _).segment_subset hX hP
  · rw [h1, h2]; exact (convex_segment _ _).segment_subset hP hX

theorem internal_sub (D : Dissection N) {Q Y : Plane} (hW : InternalSeg D Q Y) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hRv : IsVert D (Q + ρ • (Y - Q))) : InternalSeg D Q (Q + ρ • (Y - Q)) := by
  unfold InternalSeg at hW ⊢
  obtain ⟨hQY, hQv, -, hfr, hopen⟩ := hW
  have hv : Y - Q ≠ 0 := sub_ne_zero.mpr hQY.symm
  have hRne : Q + ρ • (Y - Q) ≠ Q := by
    intro h
    have : ρ • (Y - Q) = 0 := add_eq_left.mp h
    rcases smul_eq_zero.mp this with h' | h'
    · exact hρ.ne' h'
    · exact hv h'
  have hRm := R_mem_seg Q Y hρ.le hρ1
  have h1 : Q ≠ Q + ρ • (Y - Q) := hRne.symm
  have h2 : openSegment ℝ Q (Q + ρ • (Y - Q)) ⊆ interior D.target.carrier :=
    Set.Subset.trans (openSegment_sub_of_mem hRm hRne) hopen
  have hsub : segment ℝ Q (Q + ρ • (Y - Q)) ⊆ segment ℝ Q Y :=
    (convex_segment Q Y).segment_subset (left_mem_segment _ _ _) hRm
  have h3 : ∀ P ∈ segment ℝ Q (Q + ρ • (Y - Q)), ∃ i, P ∈ frontier (D.tile i).carrier := fun P hP => hfr P (hsub hP)
  exact ⟨h1, hQv, hRv, h3, h2⟩

theorem supp_start_eq (D : Dissection N) {g : Plane →ₗ[ℝ] ℝ} {g0 : ℝ} (hg : g ≠ 0) {Q Y : Plane} (hv : Y - Q ≠ 0) {ρ : ℝ}
    (hρ : 0 < ρ) {e0 : Fin N × Fin 3} (he0 : e0 ∈ D.lineChain g g0) {s0 : ℝ} (hs0 : 0 < s0)
    (a0 : ((D.tile e0.1).pts e0.2 = Q ∧ (D.tile e0.1).pts (e0.2 + 1) = Q + s0 • (Y - Q)) ∨
           ((D.tile e0.1).pts (e0.2 + 1) = Q ∧ (D.tile e0.1).pts e0.2 = Q + s0 • (Y - Q)))
    {i : Fin N} {m : Fin 3} (hmem : (i, m + 1) ∈ D.lineChain g g0)
    (hS : Supp D Q (Q + ρ • (Y - Q)) i m) (hnz : crX Q (Q + ρ • (Y - Q)) ((D.tile i).pts m) ≠ 0)
    {k : Fin 3} (hk : (D.tile i).pts k = Q) : (i, m + 1) = e0 := by
  obtain ⟨hA, hB⟩ := hS
  have hne : ∀ a b : Fin 3, a ≠ b → (D.tile i).pts a ≠ (D.tile i).pts b := fun a b h h' =>
    h ((D.tile i).indep.injective h')
  have hk3 : ∀ k m : Fin 3, k = m ∨ k = m + 1 ∨ k = m + 2 := by decide
  have hpar : ∀ p, p ∈ segment ℝ Q (Q + ρ • (Y - Q)) → p ≠ Q → ∃ s : ℝ, 0 < s ∧ p = Q + s • (Y - Q) := by
    intro p hp hpQ
    obtain ⟨θ, hθ0, hθ1, rfl⟩ := seg_param hp
    refine ⟨θ * ρ, ?_, ?_⟩
    · rcases hθ0.lt_or_eq with h | h
      · positivity
      · exfalso; apply hpQ; rw [← h]; simp
    · rw [add_sub_cancel_left, smul_smul]
  have hn1 : ∀ m : Fin 3, m + 1 ≠ m + 2 := by decide
  rcases hk3 k m with rfl | rfl | rfl
  · exfalso; apply hnz; rw [hk]; rw [crX_eq]; simp
  · obtain ⟨s, hs, hsE⟩ := hpar _ hB (fun h => hne _ _ (hn1 m).symm (h.trans hk.symm))
    refine chain_edges_eq_of_ray D g g0 hg hv hmem he0 hs hs0 (Or.inl ⟨?_, ?_⟩) a0
    · exact hk
    · show (D.tile i).pts (m + 1 + 1) = _
      rw [fin3_c]; exact hsE
  · obtain ⟨s, hs, hsE⟩ := hpar _ hA (fun h => hne _ _ (hn1 m) (h.trans hk.symm))
    refine chain_edges_eq_of_ray D g g0 hg hv hmem he0 hs hs0 (Or.inr ⟨?_, ?_⟩) a0
    · show (D.tile i).pts (m + 1 + 1) = _
      rw [fin3_c]; exact hk
    · exact hsE

end Erdos634.Draft.BeesonL82

#print axioms Erdos634.Draft.BeesonL82.internal_sub
#print axioms Erdos634.Draft.BeesonL82.edge_sub_ray
#print axioms Erdos634.Draft.BeesonL82.supp_start_eq
