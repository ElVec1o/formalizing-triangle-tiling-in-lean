import Erdos634.Draft.BeesonRF20H

/-!
# Beeson 1206.2229 v4, Lemma 16: the hatchet and mace cores (chunk I)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 16, hatchet and mace), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Abstract fan-level cores.  Setting: a fan `F` at an interior vertex with a class function `g` (with `g = kA` for `alpha`, `kB` for `beta`, `kG` for `gamma`), spoke-length facts per class
(`a2, b2, c2` the squared sides `a, b, c`), NO mismatch of `a`-status on any ray (`hnm`), and two adjacent sectors `u` (position `t`), `v` (position `t+1`) of class `kG` whose common ray carries
two `b` edges (the terminal tiles of the reverse arrow).  Then:
* `hatchet_core` (counts `(0,1,3)`): the other two sectors `w1, w2` (positions `t+2, t+3`) are one `beta` and one `gamma` sector, and on their common ray a `c` edge lies against a `b` edge.
* `mace_core` (counts `(2,2,2)`): the other four sectors have classes `(beta, alpha, alpha, beta)` in this order.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan Erdos634.Draft.BeesonL72

namespace Erdos634.Draft.BeesonRF20

variable {N : ℕ}

theorem status_eq {D : Dissection N} {Q : Plane} (F : ExtFan D Q Empty) (a2 : ℝ)
    (hnm : ∀ y z : AtV D Q, Par (F.p z) (F.q y) →
      ¬ ((nsq (F.q y) = a2 ∧ nsq (F.p z) ≠ a2) ∨ (nsq (F.q y) ≠ a2 ∧ nsq (F.p z) = a2)))
    (m : ℕ) (y z : AtV D Q) (hy : F.e m = Sum.inl y) (hz : F.e (m + 1) = Sum.inl z) :
    (nsq (F.q y) = a2 ↔ nsq (F.p z) = a2) := by
  have hP := F.hP m
  rw [hz, hy] at hP
  simp only [Sum.elim_inl] at hP
  have := hnm y z hP
  constructor <;> intro h <;> by_contra h' <;> apply this
  · exact Or.inl ⟨h, h'⟩
  · exact Or.inr ⟨h', h⟩

theorem next_eq {D : Dissection N} {Q : Plane} (F : ExtFan D Q Empty) (t : ℕ) (u v : AtV D Q) {d : V2}
    (hu : F.e t = Sum.inl u) (hqu : Par (F.q u) d) (hpv : Par (F.p v) d) : F.e (t + 1) = Sum.inl v := by
  obtain ⟨w, hw⟩ := e_inl F (t + 1)
  have hP := F.hP t
  rw [hw, hu] at hP
  simp only [Sum.elim_inl] at hP
  by_cases hwv : w = v
  · rw [hw, hwv]
  · exact (fan_same_start D F hwv (hP.trans (hqu.trans hpv.symm))).elim

theorem hatchet_core {D : Dissection N} {Q : Plane} (F : ExtFan D Q Empty) (g : AtV D Q → Fin 3) (kA kB kG : Fin 3)
    (hall : ∀ k : Fin 3, k = kA ∨ k = kB ∨ k = kG) (n1 : kA ≠ kB) (n2 : kA ≠ kG) (n3 : kB ≠ kG)
    (a2 b2 c2 : ℝ) (hab : a2 ≠ b2) (hac : a2 ≠ c2)
    (hlenB : ∀ s, g s = kB → (nsq (F.p s) = a2 ∧ nsq (F.q s) = c2) ∨ (nsq (F.p s) = c2 ∧ nsq (F.q s) = a2))
    (hlenG : ∀ s, g s = kG → (nsq (F.p s) = a2 ∧ nsq (F.q s) = b2) ∨ (nsq (F.p s) = b2 ∧ nsq (F.q s) = a2))
    (hnm : ∀ y z : AtV D Q, Par (F.p z) (F.q y) →
      ¬ ((nsq (F.q y) = a2 ∧ nsq (F.p z) ≠ a2) ∨ (nsq (F.q y) ≠ a2 ∧ nsq (F.p z) = a2)))
    (hA0 : (Finset.univ.filter (fun s => g s = kA)).card = 0) (hB1 : (Finset.univ.filter (fun s => g s = kB)).card = 1)
    (hG3 : (Finset.univ.filter (fun s => g s = kG)).card = 3)
    (u v : AtV D Q) (hgu : g u = kG) (hgv : g v = kG) (hqu : nsq (F.q u) = b2) (hpv : nsq (F.p v) = b2)
    (t : ℕ) (hu : F.e t = Sum.inl u) (hv : F.e (t + 1) = Sum.inl v) :
    ∃ m : ℕ, ∃ y z : AtV D Q, F.e m = Sum.inl y ∧ F.e (m + 1) = Sum.inl z ∧
      ((g y = kB ∧ g z = kG) ∨ (g y = kG ∧ g z = kB)) ∧
      ((nsq (F.q y) = b2 ∧ nsq (F.p z) = c2) ∨ (nsq (F.q y) = c2 ∧ nsq (F.p z) = b2)) := by
  classical
  have hC : Fintype.card (AtV D Q ⊕ Empty) = 4 := by
    rw [card_sum_empty, card_atV_eq g kA kB kG hall n1 n2 n3, hA0, hB1, hG3]
  obtain ⟨w1, hw1⟩ := e_inl F (t + 2)
  obtain ⟨w2, hw2⟩ := e_inl F (t + 3)
  have e4 : F.e (t + 3 + 1) = Sum.inl u := by
    have := F.hper t
    rw [hC, hu] at this
    exact this
  have hne : ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → ∀ a b : AtV D Q, F.e (t + i) = Sum.inl a → F.e (t + j) = Sum.inl b → a ≠ b :=
    fun i j hi hj hij a b ha hb hab' =>
      hij (e_distinct F t i j (by rw [hC]; exact hi) (by rw [hC]; exact hj) (by rw [ha, hb, hab']))
  have hu' : F.e (t + 0) = Sum.inl u := hu
  have hv' : F.e (t + 1) = Sum.inl v := hv
  have huv := hne 0 1 (by norm_num) (by norm_num) (by norm_num) u v hu' hv'
  have huw1 := hne 0 2 (by norm_num) (by norm_num) (by norm_num) u w1 hu' hw1
  have huw2 := hne 0 3 (by norm_num) (by norm_num) (by norm_num) u w2 hu' hw2
  have hvw1 := hne 1 2 (by norm_num) (by norm_num) (by norm_num) v w1 hv' hw1
  have hvw2 := hne 1 3 (by norm_num) (by norm_num) (by norm_num) v w2 hv' hw2
  have hw12 := hne 2 3 (by norm_num) (by norm_num) (by norm_num) w1 w2 hw1 hw2
  -- lengths at u and v
  have hqv : nsq (F.q v) = a2 := by
    rcases hlenG v hgv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (h1.symm.trans hpv) hab
    · exact h2
  have hpu : nsq (F.p u) = a2 := by
    rcases hlenG u hgu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1
    · exact absurd (h2.symm.trans hqu) hab
  -- no mismatch on the rays v|w1 and w2|u
  have hpw1 : nsq (F.p w1) = a2 := (status_eq F a2 hnm (t + 1) v w1 hv' hw1).mp hqv
  have hqw2 : nsq (F.q w2) = a2 := (status_eq F a2 hnm (t + 3) w2 u hw2 e4).mpr hpu
  -- classes of w1, w2
  have hnA : ∀ s, g s ≠ kA := by
    intro s hs
    have h0 := Finset.card_eq_zero.mp hA0
    have : s ∈ Finset.univ.filter (fun s => g s = kA) := by simp [hs]
    rw [h0] at this
    simp at this
  have hB1' : ∀ s s', g s = kB → g s' = kB → s = s' := by
    intro s s' h h'
    have := Finset.card_le_one.mp (le_of_eq hB1) s (by simp [h]) s' (by simp [h'])
    exact this
  have hcls : ∀ s, g s = kB ∨ g s = kG := fun s => by
    rcases hall (g s) with h | h | h
    · exact absurd h (hnA s)
    · exact Or.inl h
    · exact Or.inr h
  have hnot : ¬ (g w1 = kG ∧ g w2 = kG) := by
    rintro ⟨h1, h2⟩
    have hsub : ({u, v, w1, w2} : Finset (AtV D Q)) ⊆ Finset.univ.filter (fun s => g s = kG) := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hs with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({u, v, w1, w2} : Finset (AtV D Q)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, huw1, huw2]),
        Finset.card_insert_of_notMem (by simp [hvw1, hvw2]), Finset.card_pair hw12]
    have := Finset.card_le_card hsub
    omega
  have hnot2 : ¬ (g w1 = kB ∧ g w2 = kB) := fun ⟨h1, h2⟩ => hw12 (hB1' _ _ h1 h2)
  refine ⟨t + 2, w1, w2, hw1, hw2, ?_, ?_⟩
  · rcases hcls w1 with h1 | h1 <;> rcases hcls w2 with h2 | h2
    · exact absurd ⟨h1, h2⟩ hnot2
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd ⟨h1, h2⟩ hnot
  · rcases hcls w1 with h1 | h1 <;> rcases hcls w2 with h2 | h2
    · exact absurd ⟨h1, h2⟩ hnot2
    · -- w1 beta, w2 gamma
      have q1 : nsq (F.q w1) = c2 := by
        rcases hlenB w1 h1 with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd (hpw1.symm.trans h) hac
      have p2 : nsq (F.p w2) = b2 := by
        rcases hlenG w2 h2 with ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd (hqw2.symm.trans h) hab
        · exact h
      exact Or.inr ⟨q1, p2⟩
    · -- w1 gamma, w2 beta
      have q1 : nsq (F.q w1) = b2 := by
        rcases hlenG w1 h1 with ⟨_, h⟩ | ⟨h, _⟩
        · exact h
        · exact absurd (hpw1.symm.trans h) hab
      have p2 : nsq (F.p w2) = c2 := by
        rcases hlenB w2 h2 with ⟨h, h'⟩ | ⟨h, _⟩
        · exact absurd (hqw2.symm.trans h') hac
        · exact h
      exact Or.inl ⟨q1, p2⟩
    · exact absurd ⟨h1, h2⟩ hnot

end Erdos634.Draft.BeesonRF20

#print axioms Erdos634.Draft.BeesonRF20.status_eq
#print axioms Erdos634.Draft.BeesonRF20.next_eq
#print axioms Erdos634.Draft.BeesonRF20.hatchet_core
