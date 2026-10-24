import Erdos634.Draft.BeesonRF20I

/-!
# Beeson 1206.2229 v4, Lemma 16: the mace core, spoke lengths per class, sides differ from `a` (chunk J)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 16), Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

* `mace_core` (counts `(2,2,2)`): in a fan with no `a`-status mismatch and two adjacent `gamma` sectors `u, v` with `b` edges on their common ray, the other four sectors (positions `t+2 .. t+5`) have classes
  `(beta, alpha, alpha, beta)`.  (The angles `gamma + beta + alpha = pi` then put a spoke on the extension of the arrow beyond `Q`: the arrow continues; that last step is not formalized.)
* `class_lengths`: the squared spoke lengths of a vertex sector of class `kA, kB, kG` are the squares of the two sides at that vertex.
* `sd_ne`: the sides `b, c` differ from `a`.
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.BeesonFan Erdos634.Draft.BeesonL72 Erdos634.Draft.BeesonL71

namespace Erdos634.Draft.BeesonRF20

variable {N : ℕ}

theorem card_three {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

theorem sd_ne (D : CongruentDissection N) (kA : Fin 3) (hinj : ∀ i j : Fin 3, mA D i = mA D j → i = j) :
    sd D (kA + 1) ≠ sd D kA ∧ sd D (kA + 2) ≠ sd D kA := by
  obtain ⟨h1, h2⟩ := sides_ne D kA hinj
  have f1 : ∀ j : Fin 3, j + 1 + 1 = j + 2 := by decide
  have f2 : ∀ j : Fin 3, j + 1 + 2 = j := by decide
  have f3 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have f4 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  constructor
  · unfold sd
    rw [f1, f2, dist_comm]
    exact h2
  · unfold sd
    rw [f3, f4]
    exact h1

theorem class_lengths (D : CongruentDissection N) (kA kB kG : Fin 3)
    (hperm : (kB = kA + 1 ∧ kG = kA + 2) ∨ (kB = kA + 2 ∧ kG = kA + 1))
    (hinj : ∀ i j : Fin 3, mA D i = mA D j → i = j) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D.toDissection V κ)
    (x : AtV D.toDissection V) (hv : ∃ k, (D.tile x.1).pts k = V) (g : Fin 3) (hang : (D.tile x.1).localAngle V = mA D g) :
    (g = kA → (nsq (F.p x) = sd D kB ^ 2 ∧ nsq (F.q x) = sd D kG ^ 2) ∨ (nsq (F.p x) = sd D kG ^ 2 ∧ nsq (F.q x) = sd D kB ^ 2)) ∧
    (g = kB → (nsq (F.p x) = sd D kA ^ 2 ∧ nsq (F.q x) = sd D kG ^ 2) ∨ (nsq (F.p x) = sd D kG ^ 2 ∧ nsq (F.q x) = sd D kA ^ 2)) ∧
    (g = kG → (nsq (F.p x) = sd D kA ^ 2 ∧ nsq (F.q x) = sd D kB ^ 2) ∨ (nsq (F.p x) = sd D kB ^ 2 ∧ nsq (F.q x) = sd D kA ^ 2)) := by
  have hs := vertex_spokes D F x hv hinj g hang
  have f1 : ∀ j : Fin 3, j + 1 + 1 = j + 2 := by decide
  have f2 : ∀ j : Fin 3, j + 1 + 2 = j := by decide
  have f3 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have f4 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  rcases hperm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;>
    (try simp only [f1, f2, f3, f4] at hs) <;> tauto

theorem mace_core {D : Dissection N} {Q : Plane} (F : ExtFan D Q Empty) (g : AtV D Q → Fin 3) (kA kB kG : Fin 3)
    (hall : ∀ k : Fin 3, k = kA ∨ k = kB ∨ k = kG) (n1 : kA ≠ kB) (n2 : kA ≠ kG) (n3 : kB ≠ kG)
    (a2 b2 c2 : ℝ) (hab : a2 ≠ b2) (hac : a2 ≠ c2)
    (hlenA : ∀ s, g s = kA → (nsq (F.p s) = b2 ∧ nsq (F.q s) = c2) ∨ (nsq (F.p s) = c2 ∧ nsq (F.q s) = b2))
    (hlenG : ∀ s, g s = kG → (nsq (F.p s) = a2 ∧ nsq (F.q s) = b2) ∨ (nsq (F.p s) = b2 ∧ nsq (F.q s) = a2))
    (hnm : ∀ y z : AtV D Q, Par (F.p z) (F.q y) →
      ¬ ((nsq (F.q y) = a2 ∧ nsq (F.p z) ≠ a2) ∨ (nsq (F.q y) ≠ a2 ∧ nsq (F.p z) = a2)))
    (hA2 : (Finset.univ.filter (fun s => g s = kA)).card = 2) (hB2 : (Finset.univ.filter (fun s => g s = kB)).card = 2)
    (hG2 : (Finset.univ.filter (fun s => g s = kG)).card = 2)
    (u v : AtV D Q) (hgu : g u = kG) (hgv : g v = kG) (hqu : nsq (F.q u) = b2) (hpv : nsq (F.p v) = b2)
    (t : ℕ) (hu : F.e t = Sum.inl u) (hv : F.e (t + 1) = Sum.inl v) :
    ∃ w1 w2 w3 w4 : AtV D Q, F.e (t + 2) = Sum.inl w1 ∧ F.e (t + 3) = Sum.inl w2 ∧ F.e (t + 4) = Sum.inl w3 ∧
      F.e (t + 5) = Sum.inl w4 ∧ g w1 = kB ∧ g w2 = kA ∧ g w3 = kA ∧ g w4 = kB := by
  classical
  have hC : Fintype.card (AtV D Q ⊕ Empty) = 6 := by
    rw [card_sum_empty, card_atV_eq g kA kB kG hall n1 n2 n3, hA2, hB2, hG2]
  obtain ⟨w1, hw1⟩ := e_inl F (t + 2)
  obtain ⟨w2, hw2⟩ := e_inl F (t + 3)
  obtain ⟨w3, hw3⟩ := e_inl F (t + 4)
  obtain ⟨w4, hw4⟩ := e_inl F (t + 5)
  have e6 : F.e (t + 5 + 1) = Sum.inl u := by
    have := F.hper t
    rw [hC, hu] at this
    exact this
  have hne : ∀ i j : ℕ, i < 6 → j < 6 → i ≠ j → ∀ a b : AtV D Q, F.e (t + i) = Sum.inl a → F.e (t + j) = Sum.inl b → a ≠ b :=
    fun i j hi hj hij a b ha hb hab' =>
      hij (e_distinct F t i j (by rw [hC]; exact hi) (by rw [hC]; exact hj) (by rw [ha, hb, hab']))
  have hu' : F.e (t + 0) = Sum.inl u := hu
  have hv' : F.e (t + 1) = Sum.inl v := hv
  have huv := hne 0 1 (by norm_num) (by norm_num) (by norm_num) u v hu' hv'
  have huw1 := hne 0 2 (by norm_num) (by norm_num) (by norm_num) u w1 hu' hw1
  have huw2 := hne 0 3 (by norm_num) (by norm_num) (by norm_num) u w2 hu' hw2
  have huw3 := hne 0 4 (by norm_num) (by norm_num) (by norm_num) u w3 hu' hw3
  have huw4 := hne 0 5 (by norm_num) (by norm_num) (by norm_num) u w4 hu' hw4
  have hvw1 := hne 1 2 (by norm_num) (by norm_num) (by norm_num) v w1 hv' hw1
  have hvw2 := hne 1 3 (by norm_num) (by norm_num) (by norm_num) v w2 hv' hw2
  have hvw3 := hne 1 4 (by norm_num) (by norm_num) (by norm_num) v w3 hv' hw3
  have hvw4 := hne 1 5 (by norm_num) (by norm_num) (by norm_num) v w4 hv' hw4
  have h12 := hne 2 3 (by norm_num) (by norm_num) (by norm_num) w1 w2 hw1 hw2
  have h13 := hne 2 4 (by norm_num) (by norm_num) (by norm_num) w1 w3 hw1 hw3
  have h14 := hne 2 5 (by norm_num) (by norm_num) (by norm_num) w1 w4 hw1 hw4
  have h23 := hne 3 4 (by norm_num) (by norm_num) (by norm_num) w2 w3 hw2 hw3
  have h24 := hne 3 5 (by norm_num) (by norm_num) (by norm_num) w2 w4 hw2 hw4
  have h34 := hne 4 5 (by norm_num) (by norm_num) (by norm_num) w3 w4 hw3 hw4
  have hqv : nsq (F.q v) = a2 := by
    rcases hlenG v hgv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact absurd (h1.symm.trans hpv) hab
    · exact h2
  have hpu : nsq (F.p u) = a2 := by
    rcases hlenG u hgu with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1
    · exact absurd (h2.symm.trans hqu) hab
  have hpw1 : nsq (F.p w1) = a2 := (status_eq F a2 hnm (t + 1) v w1 hv' hw1).mp hqv
  have hqw4 : nsq (F.q w4) = a2 := (status_eq F a2 hnm (t + 5) w4 u hw4 e6).mpr hpu
  -- no further gamma sector
  have hnG : ∀ w, w ≠ u → w ≠ v → g w ≠ kG := by
    intro w hwu hwv hw
    have hsub : ({u, v, w} : Finset (AtV D Q)) ⊆ Finset.univ.filter (fun s => g s = kG) := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hs with rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [card_three huv (Ne.symm hwu) (Ne.symm hwv)] at this
    omega
  have hAB : ∀ w, w ≠ u → w ≠ v → g w = kA ∨ g w = kB := fun w hwu hwv => by
    rcases hall (g w) with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h (hnG w hwu hwv)
  -- w1 and w4 are beta
  have hw1B : g w1 = kB := by
    rcases hAB w1 huw1.symm hvw1.symm with h | h
    · exfalso
      rcases hlenA w1 h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab (hpw1.symm.trans h1)
      · exact hac (hpw1.symm.trans h1)
    · exact h
  have hw4B : g w4 = kB := by
    rcases hAB w4 huw4.symm hvw4.symm with h | h
    · exfalso
      rcases hlenA w4 h with ⟨_, h1⟩ | ⟨_, h1⟩
      · exact hac (hqw4.symm.trans h1)
      · exact hab (hqw4.symm.trans h1)
    · exact h
  -- w2 and w3 are not beta (only two beta sectors), hence alpha
  have hnB : ∀ w, w ≠ w1 → w ≠ w4 → g w ≠ kB := by
    intro w hw1' hw4' hw
    have hsub : ({w1, w4, w} : Finset (AtV D Q)) ⊆ Finset.univ.filter (fun s => g s = kB) := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hs with rfl | rfl | rfl <;> assumption
    have := Finset.card_le_card hsub
    rw [card_three h14 (Ne.symm hw1') (Ne.symm hw4')] at this
    omega
  have hw2A : g w2 = kA := by
    rcases hAB w2 huw2.symm hvw2.symm with h | h
    · exact h
    · exact absurd h (hnB w2 h12.symm h24)
  have hw3A : g w3 = kA := by
    rcases hAB w3 huw3.symm hvw3.symm with h | h
    · exact h
    · exact absurd h (hnB w3 h13.symm h34)
  exact ⟨w1, w2, w3, w4, hw1, hw2, hw3, hw4, hw1B, hw2A, hw3A, hw4B⟩

end Erdos634.Draft.BeesonRF20

#print axioms Erdos634.Draft.BeesonRF20.sd_ne
#print axioms Erdos634.Draft.BeesonRF20.class_lengths
#print axioms Erdos634.Draft.BeesonRF20.mace_core
