import Erdos634.Draft.BeesonL85K
import Erdos634.Draft.BeesonL83G

/-!
# Beeson 1206.1974 v7, Cor. 7.3, BM-L75, STEP R4d(g): link_of_mismatch_print for a fan with virtual (exterior) sectors, i.e. at a BOUNDARY vertex

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2, Corollary 7.3), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Copy of `link_of_mismatch_print_b` (BeesonL85K), now for `ExtFan D Q kappa` with ANY fan type (interior: `Empty`; boundary: `Unit`, the exterior sector).  Copy of `link_of_mismatch_print` (BeesonL83) in which the hypothesis `Q in interior D.target.carrier` is replaced by `hseg`: every segment from `Q` in the direction used, ending in the target, has its open part inside the interior of the target.
(In the original the interior hypothesis is used ONLY through `int_seg_of_vertex`.)  `hseg` holds for interior `Q` (convexity) and for a boundary vertex `Q` when the direction points strictly into the target.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonL82 Erdos634.EdgeWordConversion Erdos634.Draft.BeesonFan9
  Erdos634.Draft.BeesonL71 Erdos634.Draft.BeesonL77 Erdos634.Draft.BeesonL83

namespace Erdos634.Draft.BeesonL85

variable {N : ℕ}

theorem link_of_mismatch_print_g (D : CongruentDissection N) (hno : NoRelation D) {Q : Plane} {κ : Type} [Fintype κ]
    (F : ExtFan D.toDissection Q κ) (y z : AtV D.toDissection Q)
    (hvy : ∃ k, (D.tile y.1).pts k = Q) (hvz : ∃ k, (D.tile z.1).pts k = Q)
    (hpar : Par (F.p z) (F.q y))
    (hx : (nsq (F.q y) = sideLen D 2 ^ 2 ∧ nsq (F.p z) ≠ sideLen D 2 ^ 2) ∨
          (nsq (F.q y) ≠ sideLen D 2 ^ 2 ∧ nsq (F.p z) = sideLen D 2 ^ 2))
    (hseg : ∀ d : Plane, d ≠ 0 → toV2 d = F.q y → ∀ t : ℝ, 0 < t → Q + t • d ∈ D.target.carrier → openSegment ℝ Q (Q + t • d) ⊆ interior D.target.carrier)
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
  · refine link_of_rays_b D hno hdy0 (hseg dy hdy0 hdy) 1 (Or.inl rfl) (iN := y.1) (mN := my) (sN := 1) one_pos
      (by simpa using aY) (by simpa using tY) ((hy_eq hc0).mp h1)
      (iF := z.1) (mF := mz) (sF := τ) hτpos aZ' ?_ (fun h => h2 ((hz_eq hc0).mpr h)) hLM'
    linarith
  · refine link_of_rays_b D hno hdy0 (hseg dy hdy0 hdy) (-1) (Or.inr rfl) (iN := z.1) (mN := mz) (sN := τ) hτpos aZ' ?_
      ((hz_eq hc0).mp h2) (iF := y.1) (mF := my) (sF := 1) one_pos (by simpa using aY) ?_
      (fun h => h1 ((hy_eq hc0).mpr h)) hLM'
    · nlinarith
    · nlinarith

end Erdos634.Draft.BeesonL85

#print axioms Erdos634.Draft.BeesonL85.link_of_mismatch_print_g
