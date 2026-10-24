import Erdos634.Draft.BeesonL83D

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP O1c: `link_of_rays` (assembly)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Def. 6.1, Lemma 7.2 (i)), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Two tile edges from an interior vertex `Q` along one direction `d` (near side a `c` edge, far side not), `NoRelation`, left-maximality along the line: `∃ R, LinkCPrint Q R`.
-/

open Erdos634.Geometry Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL81 Erdos634.BeesonFan5 Erdos634.Draft.BeesonL77
  Erdos634.EdgeWordConversion Erdos634.Draft.BeesonFan9 Erdos634.Draft.BeesonL82

namespace Erdos634.Draft.BeesonL83

variable {N : ℕ}

theorem link_of_rays (D : CongruentDissection N) (hno : NoRelation D) {Q d : Plane} (hd : d ≠ 0)
    (hQ : Q ∈ interior D.target.carrier) (eps : ℝ) (heps : eps = 1 ∨ eps = -1)
    {iN : Fin N} {mN : Fin 3} {sN : ℝ} (hsN : 0 < sN)
    (aN : ((D.tile iN).pts mN = Q ∧ (D.tile iN).pts (mN + 1) = Q + sN • d) ∨
          ((D.tile iN).pts (mN + 1) = Q ∧ (D.tile iN).pts mN = Q + sN • d))
    (tN : eps * cross d ((D.tile iN).pts (mN + 2) - Q) < 0) (hcN : elen D (iN, mN) = sideLen D 2)
    {iF : Fin N} {mF : Fin 3} {sF : ℝ} (hsF : 0 < sF)
    (aF : ((D.tile iF).pts mF = Q ∧ (D.tile iF).pts (mF + 1) = Q + sF • d) ∨
          ((D.tile iF).pts (mF + 1) = Q ∧ (D.tile iF).pts mF = Q + sF • d))
    (tF : (-eps) * cross d ((D.tile iF).pts (mF + 2) - Q) < 0) (hnF : elen D (iF, mF) ≠ sideLen D 2)
    (hLM : ∀ x : ℝ, 0 < x → LeftMax D.toDissection Q (Q + x • d)) :
    ∃ R, LinkCPrint D.toDissection (sideLen D 2) Q R := by
  obtain ⟨t, hts, hW, hno'⟩ := maximal_wall D.toDissection hd hQ hsN aN
  have ht : 0 < t := lt_of_lt_of_le hsN hts
  set Y : Plane := Q + t • d with hY
  have hYd : Y - Q = t • d := by rw [hY]; abel
  have hv : Y - Q ≠ 0 := by rw [hYd]; exact smul_ne_zero ht.ne' hd
  -- the far edge lies inside the wall
  have hsFt : sF ≤ t := by
    by_contra hlt
    push Not at hlt
    rcases aF with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine hno' iF mF 0 sF (by rw [h1]; simp) h2 ?_
      rw [h1, h2]; exact ray_mem_open ht hlt
    · refine hno' iF mF sF 0 h2 (by rw [h1]; simp) ?_
      rw [h1, h2]; exact ray_mem_open' ht hlt
  -- the functional
  set g : Plane →ₗ[ℝ] ℝ := eps • crossL (Y - Q) with hgdef
  set g0 : ℝ := eps * cross (Y - Q) Q with hg0
  have hgf : ∀ y, g y = g0 + eps * cross (Y - Q) (y - Q) := by
    intro y
    rw [cross_sub_eq]
    simp only [hgdef, hg0, LinearMap.smul_apply, crossL_apply, smul_eq_mul]; ring
  have heps0 : eps ≠ 0 := by rcases heps with rfl | rfl <;> norm_num
  have hg : g ≠ 0 := by
    intro h
    rcases smul_eq_zero.mp h with h' | h'
    · exact heps0 h'
    · exact crossL_ne_zero hv h'
  have hg' : -g ≠ 0 := neg_ne_zero.mpr hg
  have hgf' := hgf_neg g g0 eps hgf
  have heps' : -eps = 1 ∨ -eps = -1 := by rcases heps with rfl | rfl <;> norm_num
  have hec := ray_chain D.toDissection ht hYd hgf aN tN
  have he0 := ray_chain D.toDissection ht hYd hgf' aF tF
  have cv : ∀ s : ℝ, Q + s • d = Q + (s / t) • (Y - Q) := by
    intro s; rw [hYd, smul_smul, div_mul_cancel₀ _ ht.ne']
  have conv : ∀ {i : Fin N} {m : Fin 3} {s : ℝ},
      (((D.tile i).pts m = Q ∧ (D.tile i).pts (m + 1) = Q + s • d) ∨
        ((D.tile i).pts (m + 1) = Q ∧ (D.tile i).pts m = Q + s • d)) →
      (((D.tile i).pts m = Q ∧ (D.tile i).pts (m + 1) = Q + (s / t) • (Y - Q)) ∨
        ((D.tile i).pts (m + 1) = Q ∧ (D.tile i).pts m = Q + (s / t) • (Y - Q))) := by
    intro i m s h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by rw [h2, cv]⟩
    · exact Or.inr ⟨h1, by rw [h2, cv]⟩
  have hLM' : ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → LeftMax D.toDissection Q (Q + ρ • (Y - Q)) := by
    intro ρ hρ _
    have : Q + ρ • (Y - Q) = Q + (ρ * t) • d := by rw [hYd, smul_smul]
    rw [this]; exact hLM _ (mul_pos hρ ht)
  obtain ⟨ρ, -, -, hL⟩ := link_of_wall_print D hno hW g g0 eps hg hgf heps hec (div_pos hsN ht) (conv aN) hcN
    he0 (div_pos hsF ht) (conv aF) hnF
    (fun e he => no_straddle_chain D.toDissection hd ht hYd hno' hgf heps he)
    (fun e he => no_straddle_chain D.toDissection hd ht hYd hno' hgf' heps' he) hLM'
  exact ⟨_, hL⟩

end Erdos634.Draft.BeesonL83

#print axioms Erdos634.Draft.BeesonL83.link_of_rays
