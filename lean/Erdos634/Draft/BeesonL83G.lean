import Erdos634.Draft.BeesonL83F

/-!
# Beeson 1206.1974 v7, Lemma 7.5 (i) / BM-L75, STEP O1e: `link_of_mismatch_print` (the mismatch ray gives a `LinkCPrint`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Def. 6.1, Lemma 7.2 (i)), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Statement (a variant of `BeesonL80.LinkOfMismatch'` (BeesonL80A, not in this file's import closure), NOT replacing it): at an INTERIOR vertex `Q` of the target, with a fan `F`, adjacent sectors `y` (ending at the ray) and `z` (starting at the ray) of tiles that have a VERTEX at `Q`,
`Par (F.p z) (F.q y)`, and exactly one of the two ray edges of length `c = sideLen D 2`, `NoRelation D`, and the ray left-maximal (`hLM`), there is `R` with `LinkCPrint Q R`.
Extra hypotheses compared with `BeesonL80.LinkOfMismatch'` (BeesonL80A): `Q` interior, `y`, `z` have a vertex at `Q` (not a straight sector), `hLM`.  See `NOTES.md` for why each is needed.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonL82 Erdos634.EdgeWordConversion Erdos634.Draft.BeesonFan9
  Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL77

namespace Erdos634.Draft.BeesonL83

variable {N : ℕ}

theorem elen_of_form (D : CongruentDissection N) {i : Fin N} {m : Fin 3} {Q d : Plane} {s : ℝ} (hs : 0 ≤ s)
    (a : ((D.tile i).pts m = Q ∧ (D.tile i).pts (m + 1) = Q + s • d) ∨
         ((D.tile i).pts (m + 1) = Q ∧ (D.tile i).pts m = Q + s • d)) : elen D (i, m) = s * ‖d‖ := by
  unfold elen
  rcases a with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · show dist ((D.tile i).pts m) ((D.tile i).pts (m + 1)) = _
    rw [h1, h2, dist_eq_norm]
    simp [norm_smul, abs_of_nonneg hs]
  · show dist ((D.tile i).pts m) ((D.tile i).pts (m + 1)) = _
    rw [h1, h2, dist_eq_norm]
    simp [norm_smul, abs_of_nonneg hs]

theorem link_of_mismatch_print (D : CongruentDissection N) (hno : NoRelation D) {Q : Plane}
    (hQ : Q ∈ interior D.target.carrier) (F : ExtFan D.toDissection Q Empty) (y z : AtV D.toDissection Q)
    (hvy : ∃ k, (D.tile y.1).pts k = Q) (hvz : ∃ k, (D.tile z.1).pts k = Q)
    (hpar : Par (F.p z) (F.q y))
    (hx : (nsq (F.q y) = sideLen D 2 ^ 2 ∧ nsq (F.p z) ≠ sideLen D 2 ^ 2) ∨
          (nsq (F.q y) ≠ sideLen D 2 ^ 2 ∧ nsq (F.p z) = sideLen D 2 ^ 2))
    (hLM : ∀ d : Plane, toV2 d = F.q y → ∀ x : ℝ, 0 < x → LeftMax D.toDissection Q (Q + x • d)) :
    ∃ R, LinkCPrint D.toDissection (sideLen D 2) Q R := by
  obtain ⟨dy, my, hdy, aY, tY⟩ := q_edge (D.tile y.1) (F.hspec y) hvy (F.hok y)
  obtain ⟨wz, mz, hwz, aZ, tZ⟩ := p_edge (D.tile z.1) (F.hspec z) hvz (F.hok z)
  have hdy0 : dy ≠ 0 := by
    rintro rfl
    simp [cross] at tY
  rw [← hwz, ← hdy] at hpar
  obtain ⟨hcr, hdt⟩ := hpar
  rw [crs_toV2] at hcr
  have hv1 : cross dy (wz - 0) = 0 := by rw [sub_zero, cross_swap, hcr]; ring
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, wz = τ • dy := ⟨_, by simpa using Erdos634.Draft.BeesonL77.pt_eq hdy0 hv1⟩
  have hτpos : 0 < τ := by
    by_contra hneg
    push Not at hneg
    have : dt (toV2 wz) (toV2 dy) = τ * (dy 0 ^ 2 + dy 1 ^ 2) := by
      rw [hτ]; simp only [dt, toV2, PiLp.smul_apply, smul_eq_mul]; ring
    rw [this] at hdt
    nlinarith [sq_nonneg (dy 0), sq_nonneg (dy 1)]
  have aZ' : ((D.tile z.1).pts mz = Q ∧ (D.tile z.1).pts (mz + 1) = Q + τ • dy) ∨
      ((D.tile z.1).pts (mz + 1) = Q ∧ (D.tile z.1).pts mz = Q + τ • dy) := by
    rw [hτ] at aZ
    simpa [one_smul] using aZ
  have tZ' : 0 < cross dy ((D.tile z.1).pts (mz + 2) - Q) := by
    rw [hτ, cross_smul_left] at tZ
    exact pos_of_mul_pos_right tZ hτpos.le
  have hc0 : 0 ≤ sideLen D 2 := dist_nonneg
  have hy_len : elen D (y.1, my) = ‖dy‖ := by rw [elen_of_form D zero_le_one aY, one_mul]
  have hz_len : elen D (z.1, mz) = τ * ‖dy‖ := elen_of_form D hτpos.le aZ'
  have nq : nsq (F.q y) = ‖dy‖ ^ 2 := by rw [← hdy, nsq_toV2]
  have np : nsq (F.p z) = (τ * ‖dy‖) ^ 2 := by
    rw [← hwz, nsq_toV2, hτ, norm_smul, Real.norm_eq_abs, abs_of_pos hτpos]
  have hLM' : ∀ x : ℝ, 0 < x → LeftMax D.toDissection Q (Q + x • dy) := hLM dy hdy
  have hy_eq : ∀ {c : ℝ}, 0 ≤ c → (nsq (F.q y) = c ^ 2 ↔ elen D (y.1, my) = c) := by
    intro c hc
    rw [nq, hy_len]
    exact ⟨fun h => (sq_eq_sq₀ (norm_nonneg _) hc).mp h, fun h => by rw [h]⟩
  have hz_eq : ∀ {c : ℝ}, 0 ≤ c → (nsq (F.p z) = c ^ 2 ↔ elen D (z.1, mz) = c) := by
    intro c hc
    rw [np, hz_len]
    exact ⟨fun h => (sq_eq_sq₀ (mul_nonneg hτpos.le (norm_nonneg _)) hc).mp h, fun h => by rw [h]⟩
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine link_of_rays D hno hdy0 hQ 1 (Or.inl rfl) (iN := y.1) (mN := my) (sN := 1) one_pos
      (by simpa using aY) (by simpa using tY) ((hy_eq hc0).mp h1)
      (iF := z.1) (mF := mz) (sF := τ) hτpos aZ' ?_ (fun h => h2 ((hz_eq hc0).mpr h)) hLM'
    linarith
  · refine link_of_rays D hno hdy0 hQ (-1) (Or.inr rfl) (iN := z.1) (mN := mz) (sN := τ) hτpos aZ' ?_
      ((hz_eq hc0).mp h2) (iF := y.1) (mF := my) (sF := 1) one_pos (by simpa using aY) ?_
      (fun h => h1 ((hy_eq hc0).mpr h)) hLM'
    · nlinarith
    · nlinarith

end Erdos634.Draft.BeesonL83

#print axioms Erdos634.Draft.BeesonL83.link_of_mismatch_print
