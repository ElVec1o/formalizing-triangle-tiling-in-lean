import Erdos634.Draft.BeesonL83A

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75: `link_of_wall` (assembly of M1, M2, M3 on a given wall)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 (i)), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.
`LinkCPrint` version: no e0-longer alternative (the hypothesis `hnc` is used for printed clause (ii)).
-/

open Erdos634.Geometry Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL81 Erdos634.BeesonFan5 Erdos634.Draft.BeesonL77
  Erdos634.EdgeWordConversion Erdos634.Draft.BeesonFan9 Erdos634.Draft.BeesonL82

namespace Erdos634.Draft.BeesonL83

variable {N : ℕ}

theorem rayEdge_scale (D : Dissection N) {Q Y : Plane} {ρ : ℝ} (hρ : 0 < ρ) {i : Fin N} {m : Fin 3} :
    RayEdge D Q (Q + ρ • (Y - Q)) i m ↔ RayEdge D Q Y i m := by
  have cv : ∀ x : ℝ, Q + x • (Q + ρ • (Y - Q) - Q) = Q + (x * ρ) • (Y - Q) := by
    intro x; rw [add_sub_cancel_left, smul_smul]
  have cv' : ∀ x : ℝ, Q + x • (Y - Q) = Q + (x / ρ) • (Q + ρ • (Y - Q) - Q) := by
    intro x; rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hρ.ne']
  unfold RayEdge
  constructor
  · rintro (⟨h, t, ht, h2⟩ | ⟨h, t, ht, h2⟩)
    · exact Or.inl ⟨h, t * ρ, mul_pos ht hρ, by rw [h2, cv]⟩
    · exact Or.inr ⟨h, t * ρ, mul_pos ht hρ, by rw [h2, cv]⟩
  · rintro (⟨h, t, ht, h2⟩ | ⟨h, t, ht, h2⟩)
    · exact Or.inl ⟨h, t / ρ, div_pos ht hρ, by rw [h2, cv']⟩
    · exact Or.inr ⟨h, t / ρ, div_pos ht hρ, by rw [h2, cv']⟩

theorem link_of_wall_print (D : CongruentDissection N) (hno : NoRelation D) {Q Y : Plane}
    (hW : InternalSeg D.toDissection Q Y) (g : Plane →ₗ[ℝ] ℝ) (g0 eps : ℝ) (hg : g ≠ 0)
    (hgf : ∀ y, g y = g0 + eps * cross (Y - Q) (y - Q)) (heps : eps = 1 ∨ eps = -1)
    {ec : Fin N × Fin 3} (hec : ec ∈ D.toDissection.lineChain g g0) {sc : ℝ} (hsc : 0 < sc)
    (aec : ((D.tile ec.1).pts ec.2 = Q ∧ (D.tile ec.1).pts (ec.2 + 1) = Q + sc • (Y - Q)) ∨
           ((D.tile ec.1).pts (ec.2 + 1) = Q ∧ (D.tile ec.1).pts ec.2 = Q + sc • (Y - Q)))
    (hcc : elen D ec = sideLen D 2)
    {e0 : Fin N × Fin 3} (he0 : e0 ∈ D.toDissection.lineChain (-g) (-g0)) {s0 : ℝ} (hs0 : 0 < s0)
    (a0 : ((D.tile e0.1).pts e0.2 = Q ∧ (D.tile e0.1).pts (e0.2 + 1) = Q + s0 • (Y - Q)) ∨
           ((D.tile e0.1).pts (e0.2 + 1) = Q ∧ (D.tile e0.1).pts e0.2 = Q + s0 • (Y - Q)))
    (hnc : elen D e0 ≠ sideLen D 2)
    (hYn : ∀ e ∈ D.toDissection.lineChain g g0, Y ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
    (hYf : ∀ e ∈ D.toDissection.lineChain (-g) (-g0), Y ∉ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
    (hLM : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → LeftMax D.toDissection Q (Q + ρ • (Y - Q))) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ LinkCPrint D.toDissection (sideLen D 2) Q (Q + ρ • (Y - Q)) := by
  classical
  have hQY : Q ≠ Y := hW.1
  have hv : Y - Q ≠ 0 := sub_ne_zero.mpr hQY.symm
  obtain ⟨-, -, -, -, hint, hwall⟩ := wall_hyps_of_internal D.toDissection hW
  obtain ⟨ρ, hρ, hρ1, hrun, ⟨eb, hebm, hebsub, hebnc, t, ht, hebend⟩, hnear, hfarQ, ⟨st, hst, hstR⟩⟩ :=
    run_core D hno hQY g g0 eps hg hgf hint hwall hec hsc aec hcc he0 hs0 a0 hnc hYn hYf
  refine ⟨ρ, hρ, hρ1, ?_⟩
  have hRv : IsVert D.toDissection (Q + ρ • (Y - Q)) := by
    rcases hebend with ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨eb.1, eb.2, h⟩
    · exact ⟨eb.1, eb.2 + 1, h⟩
  have hInt := internal_sub D.toDissection hW hρ hρ1 hRv
  have hRm := R_mem_seg Q Y hρ.le hρ1
  have hRne : Q + ρ • (Y - Q) ≠ Q := by
    intro h
    have : ρ • (Y - Q) = 0 := add_eq_left.mp h
    rcases smul_eq_zero.mp this with h' | h'
    · exact hρ.ne' h'
    · exact hv h'
  have hsubR : segment ℝ Q (Q + ρ • (Y - Q)) ⊆ segment ℝ Q Y :=
    (convex_segment Q Y).segment_subset (left_mem_segment _ _ _) hRm
  have hgQ : g Q = g0 := wall_line Q Y g g0 eps hgf Q (left_mem_segment _ _ _)
  have hgY : g Y = g0 := wall_line Q Y g g0 eps hgf Y (right_mem_segment _ _ _)
  have hg' : -g ≠ 0 := neg_ne_zero.mpr hg
  have hgf' := hgf_neg g g0 eps hgf
  have heps' : -eps = 1 ∨ -eps = -1 := by rcases heps with rfl | rfl <;> norm_num
  have hdn := decide_neg_eq eps heps
  have hS : segment ℝ Q Y ⊆ {y | g y = g0} := fun y hy => wall_line Q Y g g0 eps hgf y hy
  have hline : ∀ y ∈ segment ℝ Q (Q + ρ • (Y - Q)), g y = g0 := fun y hy => wall_line Q Y g g0 eps hgf y (hsubR hy)
  have hlineF : ∀ y ∈ segment ℝ Q (Q + ρ • (Y - Q)), (-g) y = -g0 := fun y hy => by simp [hline y hy]
  -- far-side wrappers
  have farSupp : ∀ e ∈ D.toDissection.lineChain (-g) (-g0), (D.tile e.1).edge e.2 ⊆ segment ℝ Q (Q + ρ • (Y - Q)) →
      Supp D.toDissection Q (Q + ρ • (Y - Q)) e.1 (e.2 + 2) ∧
        OnSide D.toDissection (!decide (eps = -1)) Q (Q + ρ • (Y - Q)) e.1 (e.2 + 2) := by
    intro e he hsub
    have := chain_onSide D.toDissection hρ (-g) (-g0) (-eps) hg' hgf' heps' he hsub
    rw [hdn] at this; exact this
  have farSign : ∀ e ∈ D.toDissection.lineChain (-g) (-g0),
      OnSide D.toDissection (!decide (eps = -1)) Q (Q + ρ • (Y - Q)) e.1 (e.2 + 2) := by
    intro e he
    have := chain_sign D.toDissection hρ (-g) (-g0) (-eps) hg' hgf' heps' he
    rw [hdn] at this; exact this
  have farBack : ∀ i m, Supp D.toDissection Q (Q + ρ • (Y - Q)) i m →
      OnSide D.toDissection (!decide (eps = -1)) Q (Q + ρ • (Y - Q)) i m →
      (i, m + 1) ∈ D.toDissection.lineChain (-g) (-g0) ∧ (D.tile i).edge (m + 1) ⊆ segment ℝ Q (Q + ρ • (Y - Q)) := by
    intro i m hS' hO
    rw [← hdn] at hO
    exact onSide_chain D.toDissection hρ (-g) (-g0) (-eps) hgf' heps' hlineF hS' hO
  have farNZ : ∀ i m, OnSide D.toDissection (!decide (eps = -1)) Q (Q + ρ • (Y - Q)) i m →
      crX Q (Q + ρ • (Y - Q)) ((D.tile i).pts m) ≠ 0 := by
    intro i m hO h0
    rw [← hdn] at hO
    have hs := sign_of_onSide D.toDissection hρ (-eps) heps' hO
    rw [crX_scale] at h0
    have : cross (Y - Q) ((D.tile i).pts m - Q) = 0 := (mul_eq_zero.mp h0).resolve_left hρ.ne'
    rw [this, mul_zero] at hs
    exact lt_irrefl _ hs
  have hsc' : sc ≤ ρ := by
    by_contra hlt
    push Not at hlt
    apply (hnear ec hec).2
    rcases aec with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ray_mem_open hρ hlt
    · rw [h1, h2]; exact ray_mem_open' hρ hlt
  have hecsub := edge_sub_ray D.toDissection hρ hsc hsc' aec
  -- the near partition of [Q, R]
  obtain ⟨hS1, hint1, hwall1⟩ := wall_restrict D.toDissection g g0 hRm hRne hS hint hwall
  have hpart : ∃ e1 ∈ D.toDissection.lineChain g g0, (D.tile e1.1).edge e1.2 ⊆ segment ℝ Q (Q + ρ • (Y - Q)) ∧
      ((D.tile e1.1).pts e1.2 = Q + ρ • (Y - Q) ∨ (D.tile e1.1).pts (e1.2 + 1) = Q + ρ • (Y - Q)) := by
    rcases side_part_one_sided D.toDissection g g0 hg hRne.symm hS1 hint1 hwall1 with hstr | ⟨part, hpc, hpin, hpdis, hpsum, -⟩
    · exfalso
      obtain ⟨e, he, h | h⟩ := hstr
      · exact (hnear e he).1 h
      · exact (hnear e he).2 h
    · have hne : ∀ e ∈ part, (D.tile e.1).pts e.2 ≠ (D.tile e.1).pts (e.2 + 1) := fun e _ h =>
        (by decide : ∀ m : Fin 3, m ≠ m + 1) e.2 ((D.tile e.1).indep.injective h)
      obtain ⟨e1, he1, hend⟩ := first_piece (X := Q + ρ • (Y - Q)) (Y := Q) hRne part
        (fun e => (D.tile e.1).pts e.2) (fun e => (D.tile e.1).pts (e.2 + 1))
        (fun e he => by rw [segment_symm]; exact hpin e he (left_mem_segment _ _ _))
        (fun e he => by rw [segment_symm]; exact hpin e he (right_mem_segment _ _ _)) hne hpdis
        (hpsum.trans (dist_comm _ _))
      exact ⟨e1, hpc he1, hpin e1 he1, hend⟩
  have hdecide : OnSide D.toDissection (decide (eps = -1)) = OnSide D.toDissection (decide (eps = -1)) := rfl
  unfold LinkCPrint
  refine ⟨hInt, hLM ρ hρ hρ1, decide (eps = -1), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (i) start
    obtain ⟨hs1, ho1⟩ := chain_onSide D.toDissection hρ g g0 eps hg hgf heps hec hecsub
    refine ⟨ec.1, ec.2 + 2, hs1, ho1, ?_⟩
    rw [fin3_a, fin3_b]
    rcases aec with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · -- (i) end
    obtain ⟨e1, he1, hsub1, hend⟩ := hpart
    obtain ⟨hs1, ho1⟩ := chain_onSide D.toDissection hρ g g0 eps hg hgf heps he1 hsub1
    refine ⟨e1.1, e1.2 + 2, hs1, ho1, ?_⟩
    rw [fin3_a, fin3_b]
    exact hend
  · -- (i) all c
    intro i m hS' hO
    obtain ⟨hmem, hsub⟩ := onSide_chain D.toDissection hρ g g0 eps hgf heps hline hS' hO
    exact (celen D (sideLen D 2) i m).mpr (hrun _ hmem hsub)
  · -- (ii) a far tile with an edge along the ray at Q
    have hsg := chain_sign D.toDissection hρ (-g) (-g0) (-eps) hg' hgf' heps' he0
    rw [hdn] at hsg
    refine ⟨e0.1, e0.2 + 2, hsg, ?_⟩
    have cvr : ∀ x : ℝ, Q + x • (Y - Q) = Q + (x / ρ) • (Q + ρ • (Y - Q) - Q) := by
      intro x; rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hρ.ne']
    unfold RayEdge
    rw [fin3_a, fin3_b]
    rcases a0 with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact Or.inl ⟨h, s0 / ρ, div_pos hs0 hρ, by rw [h', cvr]⟩
    · exact Or.inr ⟨h, s0 / ρ, div_pos hs0 hρ, by rw [h', cvr]⟩
  · -- (ii) none is c
    intro i m hO hR hc
    have hR' := (rayEdge_scale D.toDissection hρ).mp hR
    have hmem := far_ray_chain D.toDissection hρ g g0 eps hgf heps hO hR'
    have heq : (i, m + 1) = e0 := by
      rcases hR' with ⟨h1, t, ht, h2⟩ | ⟨h1, t, ht, h2⟩
      · refine chain_edges_eq_of_ray D.toDissection (-g) (-g0) hg' hv hmem he0 ht hs0 (Or.inl ⟨h1, ?_⟩) a0
        show (D.tile i).pts (m + 1 + 1) = _
        rw [fin3_c]; exact h2
      · refine chain_edges_eq_of_ray D.toDissection (-g) (-g0) hg' hv hmem he0 ht hs0 (Or.inr ⟨?_, h2⟩) a0
        show (D.tile i).pts (m + 1 + 1) = _
        rw [fin3_c]; exact h1
    rw [celen, heq] at hc
    exact hnc hc
  · -- (iii)
    refine ⟨eb.1, eb.2 + 2, chain_sign D.toDissection hρ g g0 eps hg hgf heps hebm, ?_, ?_⟩
    · rw [celen, fin3_a]; exact hebnc
    · have hcv : ∀ x : ℝ, Q + ρ • (Y - Q) + x • (Y - Q) = Q + ρ • (Y - Q) + (x / ρ) • (Q + ρ • (Y - Q) - Q) := by
        intro x
        rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hρ.ne']
      rw [fin3_a, fin3_b]
      rcases hebend with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, t / ρ, div_pos ht hρ, by rw [h2, hcv]⟩
      · exact Or.inr ⟨h1, t / ρ, div_pos ht hρ, by rw [h2, hcv]⟩
  · -- (iv)
    intro i m hS' hO hvR
    obtain ⟨hmem, -⟩ := farBack i m hS' hO
    obtain ⟨k, hk⟩ := hvR
    exact supp_end_contra D.toDissection hg' hv (by simp [hgQ]) (by simp [hgY]) hρ hst hstR hmem hS' (farNZ i m hO) hk
  · -- PivStrong
    unfold PivStrong
    obtain ⟨h1, h2, -⟩ := Dissection.mem_lineChain.mp hst
    have z1 : cross (Y - Q) ((D.tile st.1).pts st.2 - Q) = 0 := cross_zero_of_val hgf heps (by simpa using h1)
    have z2 : cross (Y - Q) ((D.tile st.1).pts (st.2 + 1) - Q) = 0 := cross_zero_of_val hgf heps (by simpa using h2)
    refine ⟨st.1, st.2 + 2, farSign st hst, ?_, ?_, ?_⟩
    · rw [fin3_a, crX_scale, z1, mul_zero]
    · rw [fin3_b, crX_scale, z2, mul_zero]
    · rw [fin3_a, fin3_b]; exact hstR

end Erdos634.Draft.BeesonL83

#print axioms Erdos634.Draft.BeesonL83.link_of_wall_print
