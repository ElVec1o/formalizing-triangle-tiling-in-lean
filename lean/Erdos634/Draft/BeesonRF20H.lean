import Erdos634.Draft.BeesonRF20G

/-!
# Beeson 1206.2229 v4, Lemma 16: cyclic enumeration of a fan, side lengths at a vertex (chunk H)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 16), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Infrastructure for the hatchet/mace analysis:
* `e_mod`, `e_inl`, `e_distinct`: the cyclic order `F.e` of the sectors of a fan at an interior vertex is periodic mod the number `C` of sectors; any `C` consecutive positions carry distinct sectors.
* `card_atV_eq`: the number of sectors is the sum of the numbers of sectors of the three classes.
* `sd D k`: the model side opposite vertex `k`; `vertex_spokes`: a tile with its angle `mA D g` at `V` has, as the squared lengths of its two spokes `p, q`, the squares of `sd (g+1)`, `sd (g+2)` in some order
  (the two sides at the vertex `g`).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.BeesonL71 Erdos634.EdgeWordConversion
  Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan

namespace Erdos634.Draft.BeesonRF20

variable {N : ℕ}

theorem e_mod {D : Dissection N} {Q : Plane} (F : ExtFan D Q Empty) (m : ℕ) :
    F.e m = F.e (m % Fintype.card (AtV D Q ⊕ Empty)) := by
  set C := Fintype.card (AtV D Q ⊕ Empty) with hC
  have hperk : ∀ k n, F.e (n + k * C) = F.e n := by
    intro k; induction k with
    | zero => intro n; simp
    | succ k ih => intro n; rw [Nat.succ_mul, ← add_assoc, F.hper, ih]
  have : m = m % C + (m / C) * C := by rw [mul_comm]; exact (Nat.mod_add_div m C).symm
  conv_lhs => rw [this]
  exact hperk _ _

theorem e_inl {D : Dissection N} {Q : Plane} (F : ExtFan D Q Empty) (m : ℕ) : ∃ s : AtV D Q, F.e m = Sum.inl s := by
  rcases h : F.e m with s | e
  · exact ⟨s, rfl⟩
  · exact e.elim

theorem e_distinct {D : Dissection N} {Q : Plane} (F : ExtFan D Q Empty) (t i j : ℕ)
    (hi : i < Fintype.card (AtV D Q ⊕ Empty)) (hj : j < Fintype.card (AtV D Q ⊕ Empty))
    (h : F.e (t + i) = F.e (t + j)) : i = j := by
  have hC : 0 < Fintype.card (AtV D Q ⊕ Empty) := by omega
  rw [e_mod F (t + i), e_mod F (t + j)] at h
  have := F.hinj (Set.mem_Iio.mpr (Nat.mod_lt _ hC)) (Set.mem_Iio.mpr (Nat.mod_lt _ hC)) h
  have hm : (t + i) ≡ (t + j) [MOD Fintype.card (AtV D Q ⊕ Empty)] := this
  exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' t hm) hi hj

theorem card_sum_empty {D : Dissection N} {Q : Plane} :
    Fintype.card (AtV D Q ⊕ Empty) = Fintype.card (AtV D Q) := by simp

theorem card_atV_eq {α : Type*} [Fintype α] (g : α → Fin 3) (kA kB kG : Fin 3)
    (hall : ∀ k : Fin 3, k = kA ∨ k = kB ∨ k = kG) (n1 : kA ≠ kB) (n2 : kA ≠ kG) (n3 : kB ≠ kG) :
    Fintype.card α = (Finset.univ.filter (fun s => g s = kA)).card + (Finset.univ.filter (fun s => g s = kB)).card +
      (Finset.univ.filter (fun s => g s = kG)).card := by
  classical
  have h1 : ∀ s, (1 : ℕ) = (if g s = kA then 1 else 0) + (if g s = kB then 1 else 0) + (if g s = kG then 1 else 0) := by
    intro s
    rcases hall (g s) with h | h | h <;> simp [h, n1, n2, n3, n1.symm, n2.symm, n3.symm]
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    Fintype.card, Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl (fun s _ => h1 s)

/-- The model side opposite vertex `k`. -/
noncomputable def sd (D : CongruentDissection N) (k : Fin 3) : ℝ := dist (D.model.pts (k + 1)) (D.model.pts (k + 2))

theorem vertex_spokes (D : CongruentDissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D.toDissection V κ)
    (x : AtV D.toDissection V) (hv : ∃ k, (D.tile x.1).pts k = V)
    (hinj : ∀ i j : Fin 3, mA D i = mA D j → i = j) (g : Fin 3) (hang : (D.tile x.1).localAngle V = mA D g) :
    (nsq (F.p x) = sd D (g + 2) ^ 2 ∧ nsq (F.q x) = sd D (g + 1) ^ 2) ∨
    (nsq (F.p x) = sd D (g + 1) ^ 2 ∧ nsq (F.q x) = sd D (g + 2) ^ 2) := by
  obtain ⟨k, mp, mq, hk, hmp, hmq, hpq, -, -, hnp, hnq⟩ := tile_sector_edges F x hv
  obtain ⟨m, hmang, hve⟩ := vertex_edges_gen D x.1 k
  have hangm : mA D m = mA D g := by rw [← hmang, hk, hang]
  have hmg : m = g := hinj _ _ hangm
  subst hmg
  have e1 : dist ((D.tile x.1).pts (k + 1)) V = dist ((D.tile x.1).pts k) ((D.tile x.1).pts (k + 1)) := by
    rw [dist_comm]; exact congrArg (fun P => dist P _) hk.symm
  have e2 : dist ((D.tile x.1).pts (k + 2)) V = dist ((D.tile x.1).pts k) ((D.tile x.1).pts (k + 2)) := by
    rw [dist_comm]; exact congrArg (fun P => dist P _) hk.symm
  have hmq' : (mp = k + 1 ∧ mq = k + 2) ∨ (mp = k + 2 ∧ mq = k + 1) := fin3_pair _ _ _ hmp hmq hpq
  have f1 : ∀ j : Fin 3, j + 1 + 1 = j + 2 := by decide
  have f2 : ∀ j : Fin 3, j + 1 + 2 = j := by decide
  have f3 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have f4 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  have s1 : dist (D.model.pts m) (D.model.pts (m + 1)) = sd D (m + 2) := by
    unfold sd; rw [f3, f4]
  have s2 : dist (D.model.pts m) (D.model.pts (m + 2)) = sd D (m + 1) := by
    unfold sd; rw [f1, f2, dist_comm]
  rw [hnp, hnq]
  rcases hmq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [e1, e2] <;> rcases hve with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1, h2] <;> rw [s1, s2] <;> first | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩

end Erdos634.Draft.BeesonRF20

#print axioms Erdos634.Draft.BeesonRF20.e_distinct
#print axioms Erdos634.Draft.BeesonRF20.card_atV_eq
#print axioms Erdos634.Draft.BeesonRF20.vertex_spokes
