import Mathlib
import Erdos634.Draft.BeesonZ61B

/-!
# Beeson-Zhang (arXiv 2604.01314v1), Lemma 3.5 equation (1) `C - S = 2 S2 + 1` on a real `CongruentDissection`

NOTE, UNAUDITED.  Credit: Beeson-Zhang (arXiv 2604.01314v1, proof of Lemma 3.5, Tables 2 and 3), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Printed: "There is no gamma angle at any vertex of ABC, since if there were, the other angles would have to be alpha and beta, making ABC similar to the
tile ... So A, B, and C together contribute three each of alpha and beta. ... Since the total number of alpha is N, the total number of beta is N, and the
total number of gamma is N, we get zero for the grand total."

`balance_real` discharges ALL hypotheses `hα hβ hγ` of `BeesonZ22.balance` on a real dissection:
* totals `= N`: `sum_p nk p k = N` (each tile has exactly one corner of each kind; `Finset.card_eq_sum_card_fiberwise`);
* non-corner vertices carry a Table 2 type (`BeesonZ61B.vertex_type`);
* corners contribute `(3, 3, 0)`: the corner counts satisfy `X_alpha alpha + X_beta beta + X_gamma gamma = pi` (`corner_sum`, target angle sum) and
  `X_gamma = 0` by hypothesis `hγ0` ("no tile has its gamma corner at a vertex of the big triangle"), so `classify` gives `(3,3,0)`.
Hypothesis `hγ0` is the printed claim "there is no gamma angle at any vertex of ABC".  The printed justification ("the other angles would have to be alpha and
beta") is not literally forced by the angle sum alone (a corner `gamma + alpha` is arithmetically possible); we therefore keep `hγ0` as a hypothesis and give
`hγ0_of_acute`, which discharges it when every target angle is `< gamma` (e.g. the 143-tiling of `(39,49,55)`).  Recorded in PRINTED_ISSUES.md.
-/

namespace Erdos634.Draft.BeesonZ61

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonFan Erdos634.Draft.BeesonZ22

variable {N : ℕ}

theorem balance_real (D : CongruentDissection N) (ρ : Equiv.Perm (Fin 3))
    (hγ : mA D (ρ 2) = 2 * Real.pi / 3) (hirr : ∀ r : ℚ, mA D (ρ 0) ≠ (r : ℝ) * Real.pi)
    (hγ0 : ∀ i j, (D.tile i).pts j ∈ Set.range D.target.pts →
      (D.tile i).localAngle ((D.tile i).pts j) ≠ mA D (ρ 2)) :
    ∃ cnt : VT → ℕ, (3 + ∑ t, cnt t * t.a = N) ∧ (3 + ∑ t, cnt t * t.b = N) ∧ (∑ t, cnt t * t.g = N) ∧
      (cnt .center : ℤ) - (cnt .star + cnt .gstar) = 2 * cnt .dstar + 1 := by
  classical
  set V : Finset Plane := Finset.univ.image (fun x : Fin N × Fin 3 => (D.tile x.1).pts x.2) with hV
  set K : Finset Plane := Finset.univ.image D.target.pts with hK
  set U := V ∪ K with hU
  have hcpV : ∀ i k, cp D i k ∈ V := fun i k => Finset.mem_image.mpr ⟨(i, sig D i k), Finset.mem_univ _, rfl⟩
  have hnk0 : ∀ p, p ∉ V → ∀ k, nk D p k = 0 := by
    intro p hp k; unfold nk
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h; exact hp (h ▸ hcpV i k)
  have htot : ∀ k, ∑ p ∈ V, nk D p k = N := by
    intro k
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin N))) (t := V)
      (f := fun i => cp D i k) (fun i _ => hcpV i k)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hKinj : Function.Injective D.target.pts := D.target.indep.injective
  have hKsum : ∀ k, ∑ p ∈ K, nk D p k = ∑ c : Fin 3, nk D (D.target.pts c) k :=
    fun k => Finset.sum_image (fun a _ b _ h => hKinj h)
  have hUV : ∀ k, ∑ p ∈ U, nk D p k = N := by
    intro k
    exact (Finset.sum_subset Finset.subset_union_left (fun p _ hp => hnk0 p hp k)).symm.trans (htot k)
  have hsplit : ∀ k, ∑ p ∈ U \ K, nk D p k + ∑ c : Fin 3, nk D (D.target.pts c) k = N := by
    intro k; rw [← hKsum k, Finset.sum_sdiff Finset.subset_union_right]; exact hUV k
  -- corner totals
  have hX2 : ∑ c : Fin 3, nk D (D.target.pts c) (ρ 2) = 0 := by
    apply Finset.sum_eq_zero; intro c _
    by_contra hne
    unfold nk at hne
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    have hi' : cp D i (ρ 2) = D.target.pts c := (Finset.mem_filter.mp hi).2
    exact hγ0 i (sig D i (ρ 2)) ⟨c, hi'.symm⟩ (sig_angle D i (ρ 2))
  have hang : ∑ c : Fin 3, ∑ k : Fin 3, (nk D (D.target.pts c) k : ℝ) * mA D k = Real.pi := by
    rw [Finset.sum_congr rfl fun c _ => corner_sum D c]
    show ∑ c : Fin 3, D.target.angleAt c = _
    rw [Fin.sum_univ_three]; exact D.target.angleAt_sum
  have hang2 : ∑ k : Fin 3, ((∑ c : Fin 3, nk D (D.target.pts c) k : ℕ) : ℝ) * mA D k = Real.pi := by
    rw [← hang, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; rw [Finset.sum_mul]
  have hre : ∑ k : Fin 3, ((∑ c : Fin 3, nk D (D.target.pts c) k : ℕ) : ℝ) * mA D k =
      ((∑ c : Fin 3, nk D (D.target.pts c) (ρ 0) : ℕ) : ℝ) * mA D (ρ 0) +
      ((∑ c : Fin 3, nk D (D.target.pts c) (ρ 1) : ℕ) : ℝ) * mA D (ρ 1) +
      ((∑ c : Fin 3, nk D (D.target.pts c) (ρ 2) : ℕ) : ℝ) * mA D (ρ 2) :=
    (Equiv.sum_comp ρ (fun k => ((∑ c : Fin 3, nk D (D.target.pts c) k : ℕ) : ℝ) * mA D k)).symm.trans
      (Fin.sum_univ_three _)
  have hsum3 : mA D (ρ 0) + mA D (ρ 1) + mA D (ρ 2) = Real.pi := by
    have h1 : ∑ k, mA D (ρ k) = ∑ k, mA D k := Equiv.sum_comp ρ (fun k => mA D k)
    have h2 : ∑ k, mA D (ρ k) = mA D (ρ 0) + mA D (ρ 1) + mA D (ρ 2) := Fin.sum_univ_three _
    linarith [mA_sum D]
  have hcl := classify (mA D (ρ 0)) (mA D (ρ 1)) (mA D (ρ 2)) hsum3 hγ hirr
    (∑ c : Fin 3, nk D (D.target.pts c) (ρ 0)) (∑ c : Fin 3, nk D (D.target.pts c) (ρ 1))
    (∑ c : Fin 3, nk D (D.target.pts c) (ρ 2)) 1 (Or.inl rfl) (by rw [← hre]; simpa using hang2)
  have hX0 : ∑ c : Fin 3, nk D (D.target.pts c) (ρ 0) = 3 := by omega
  have hX1 : ∑ c : Fin 3, nk D (D.target.pts c) (ρ 1) = 3 := by omega
  -- non-corner vertices
  have hnc : ∀ p ∈ U \ K, ∃ t : VT, nk D p (ρ 0) = t.a ∧ nk D p (ρ 1) = t.b ∧ nk D p (ρ 2) = t.g := by
    intro p hp
    rw [Finset.mem_sdiff] at hp
    obtain ⟨hpU, hpK⟩ := hp
    have hpV : p ∈ V := by
      rcases Finset.mem_union.mp hpU with h | h
      · exact h
      · exact absurd h hpK
    obtain ⟨⟨i, j⟩, -, hij⟩ := Finset.mem_image.mp hpV
    simp only at hij
    have hpnv : p ∉ Set.range D.target.pts := fun ⟨c, hc⟩ =>
      hpK (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, hc⟩)
    have hcar : p ∈ D.target.carrier := by
      rw [← D.covers]
      exact Set.mem_iUnion.mpr ⟨i, hij ▸ subset_convexHull ℝ _ (Set.mem_range_self j)⟩
    by_cases hint : p ∈ interior D.target.carrier
    · refine vertex_type D ρ hγ hirr p 2 (Or.inr rfl) ?_ ⟨i, j, hij⟩
      rw [D.sum_localAngle_eq, D.target.localAngle_interior hint]; norm_num
    · have hfr : p ∈ frontier D.target.carrier := ⟨subset_closure hcar, hint⟩
      refine vertex_type D ρ hγ hirr p 1 (Or.inl rfl) ?_ ⟨i, j, hij⟩
      rw [D.sum_localAngle_eq, D.target.localAngle_frontier hfr hpnv]; norm_num
  haveI : Nonempty VT := ⟨.simple⟩
  choose! typ htyp using hnc
  have hfib : ∀ (F : VT → ℕ) (G : Plane → ℕ), (∀ p ∈ U \ K, G p = F (typ p)) →
      ∑ p ∈ U \ K, G p = ∑ t, ((U \ K).filter fun p => typ p = t).card * F t := by
    intro F G hG
    rw [← Finset.sum_fiberwise (s := U \ K) (g := typ) (f := G)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => F t) (fun p hp => by
      rw [hG p (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2]), Finset.sum_const, smul_eq_mul]
  have e0 := hfib VT.a (fun p => nk D p (ρ 0)) (fun p hp => (htyp p hp).1)
  have e1 := hfib VT.b (fun p => nk D p (ρ 1)) (fun p hp => (htyp p hp).2.1)
  have e2 := hfib VT.g (fun p => nk D p (ρ 2)) (fun p hp => (htyp p hp).2.2)
  beta_reduce at e0 e1 e2
  have s0 := hsplit (ρ 0)
  have s1 := hsplit (ρ 1)
  have s2 := hsplit (ρ 2)
  rw [hX2] at s2
  have hα : 3 + ∑ t, ((U \ K).filter fun p => typ p = t).card * t.a = N := by omega
  have hβ : 3 + ∑ t, ((U \ K).filter fun p => typ p = t).card * t.b = N := by omega
  have hγ' : ∑ t, ((U \ K).filter fun p => typ p = t).card * t.g = N := by omega
  exact ⟨fun t => ((U \ K).filter fun p => typ p = t).card, hα, hβ, hγ', balance N _ hα hβ hγ'⟩

/-- The hypothesis `hγ0` holds when every target angle is smaller than `gamma`. -/
theorem hγ0_of_acute (D : CongruentDissection N) (ρ : Equiv.Perm (Fin 3))
    (hlt : ∀ c, tA D c < mA D (ρ 2)) :
    ∀ i j, (D.tile i).pts j ∈ Set.range D.target.pts →
      (D.tile i).localAngle ((D.tile i).pts j) ≠ mA D (ρ 2) := by
  rintro i j ⟨c, hc⟩ heq
  have h1 : (D.tile i).localAngle (D.target.pts c) = mA D (ρ 2) := by rw [hc]; exact heq
  have hle : (D.tile i).localAngle (D.target.pts c) ≤ ∑ i, (D.tile i).localAngle (D.target.pts c) :=
    Finset.single_le_sum (f := fun i => (D.tile i).localAngle (D.target.pts c))
      (fun j _ => (D.tile j).localAngle_nonneg _) (Finset.mem_univ i)
  rw [D.sum_localAngle_eq, D.target.localAngle_vertex, h1] at hle
  exact absurd (hlt c) (not_lt.mpr hle)

#print axioms balance_real

end Erdos634.Draft.BeesonZ61
