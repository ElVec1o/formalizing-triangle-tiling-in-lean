import Mathlib.Tactic

/-!
# VertexFan 5, part 1: the endpoint count of an exact interval partition

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 8: the "pigeon-hole argument"), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Pure real arithmetic.  `n` closed intervals `[l i, r i] ⊆ [0, s]` with pairwise disjoint interiors and total length `s`
have at most `n + 1` distinct endpoints, and `0` and `s` are among them.  This is the order-free form of "the edges of `n` tiles divide
the segment at `n - 1` interior points", used when the tiles along an interior segment are only known as an exact partition
(`WallChain.wall_partition`) and not as an ordered list.
-/

namespace Erdos634.BeesonFan5

open Finset

theorem interval_total_le {ι : Type*} [DecidableEq ι] (l r : ι → ℝ) :
    ∀ (n : ℕ) (part : Finset ι) (s : ℝ), part.card = n → 0 ≤ s →
    (∀ i ∈ part, 0 ≤ l i ∧ l i < r i ∧ r i ≤ s) →
    (∀ i ∈ part, ∀ j ∈ part, i ≠ j → r i ≤ l j ∨ r j ≤ l i) →
    ∑ i ∈ part, (r i - l i) ≤ s := by
  intro n
  induction n with
  | zero =>
    intro part s hc hs _ _
    have : part = ∅ := Finset.card_eq_zero.mp hc
    subst this
    simpa using hs
  | succ n ih =>
    intro part s hc hs hb hd
    have hne : part.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image part r hne
    have hsub : ∀ j ∈ part.erase i0, r j ≤ l i0 := by
      intro j hj
      have hji : j ≠ i0 := Finset.ne_of_mem_erase hj
      have hjp := Finset.mem_of_mem_erase hj
      rcases hd j hjp i0 hi0 hji with h | h
      · exact h
      · have h1 := (hb j hjp).2.1
        have h2 := hmax j hjp
        linarith
    have hl0 := (hb i0 hi0).1
    have h1 := ih (part.erase i0) (l i0) (by rw [Finset.card_erase_of_mem hi0]; omega) hl0
      (fun j hj => ⟨(hb j (Finset.mem_of_mem_erase hj)).1, (hb j (Finset.mem_of_mem_erase hj)).2.1, hsub j hj⟩)
      (fun i hi j hj hij => hd i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij)
    rw [← Finset.add_sum_erase part _ hi0]
    have := (hb i0 hi0).2.2
    linarith

theorem interval_cover_card {ι : Type*} [DecidableEq ι] (l r : ι → ℝ) :
    ∀ (n : ℕ) (part : Finset ι) (s : ℝ), part.card = n → 0 ≤ s →
    (∀ i ∈ part, 0 ≤ l i ∧ l i < r i ∧ r i ≤ s) →
    (∀ i ∈ part, ∀ j ∈ part, i ≠ j → r i ≤ l j ∨ r j ≤ l i) →
    ∑ i ∈ part, (r i - l i) = s →
    (part.image l ∪ part.image r).card ≤ n + 1 ∧ (0 < n → 0 ∈ part.image l ∧ s ∈ part.image r) ∧
      (n = 0 → s = 0) := by
  intro n
  induction n with
  | zero =>
    intro part s hc hs _ _ hsum
    have : part = ∅ := Finset.card_eq_zero.mp hc
    subst this
    simp at hsum
    refine ⟨by simp, by omega, fun _ => hsum.symm⟩
  | succ n ih =>
    intro part s hc hs hb hd hsum
    have hne : part.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i0, hi0, hmax⟩ := Finset.exists_max_image part r hne
    have hsub : ∀ j ∈ part.erase i0, r j ≤ l i0 := by
      intro j hj
      have hji : j ≠ i0 := Finset.ne_of_mem_erase hj
      have hjp := Finset.mem_of_mem_erase hj
      rcases hd j hjp i0 hi0 hji with h | h
      · exact h
      · have h1 := (hb j hjp).2.1
        have h2 := hmax j hjp
        linarith
    have hl0 := (hb i0 hi0).1
    have hb' : ∀ j ∈ part.erase i0, 0 ≤ l j ∧ l j < r j ∧ r j ≤ l i0 :=
      fun j hj => ⟨(hb j (Finset.mem_of_mem_erase hj)).1, (hb j (Finset.mem_of_mem_erase hj)).2.1, hsub j hj⟩
    have hd' : ∀ i ∈ part.erase i0, ∀ j ∈ part.erase i0, i ≠ j → r i ≤ l j ∨ r j ≤ l i :=
      fun i hi j hj hij => hd i (Finset.mem_of_mem_erase hi) j (Finset.mem_of_mem_erase hj) hij
    have hcard' : (part.erase i0).card = n := by rw [Finset.card_erase_of_mem hi0]; omega
    have hle := interval_total_le l r n (part.erase i0) (l i0) hcard' hl0 hb' hd'
    have hsplit : ∑ i ∈ part.erase i0, (r i - l i) + (r i0 - l i0) = s := by
      rw [← hsum, ← Finset.add_sum_erase part _ hi0]; ring
    have hr0 := (hb i0 hi0).2.2
    have hsr : s = r i0 := by linarith
    have hsl : ∑ i ∈ part.erase i0, (r i - l i) = l i0 := by linarith
    obtain ⟨c', z', zz'⟩ := ih (part.erase i0) (l i0) hcard' hl0 hb' hd' hsl
    have hpart : part = insert i0 (part.erase i0) := (Finset.insert_erase hi0).symm
    have hE : part.image l ∪ part.image r ⊆
        insert (r i0) (insert (l i0) ((part.erase i0).image l ∪ (part.erase i0).image r)) := by
      intro x hx
      rw [hpart] at hx
      simp only [Finset.image_insert, Finset.mem_union, Finset.mem_insert] at hx ⊢
      tauto
    refine ⟨?_, fun _ => ⟨?_, ?_⟩, fun h => by omega⟩
    · rcases Nat.eq_zero_or_pos n with h0 | hpos
      · have hl00 : l i0 = 0 := zz' h0
        have hE0 : (part.erase i0).image l ∪ (part.erase i0).image r = ∅ := by
          have : part.erase i0 = ∅ := Finset.card_eq_zero.mp (by rw [hcard']; exact h0)
          rw [this]; simp
        have := Finset.card_le_card hE
        rw [hE0] at this
        have h2 : (insert (r i0) (insert (l i0) (∅ : Finset ℝ))).card ≤ 2 := by
          refine (Finset.card_insert_le _ _).trans ?_
          have := Finset.card_insert_le (l i0) (∅ : Finset ℝ)
          simp at this ⊢
        omega
      · obtain ⟨_, hr'⟩ := z' hpos
        have hlE : l i0 ∈ (part.erase i0).image l ∪ (part.erase i0).image r :=
          Finset.mem_union_right _ hr'
        have : insert (l i0) ((part.erase i0).image l ∪ (part.erase i0).image r)
            = (part.erase i0).image l ∪ (part.erase i0).image r := Finset.insert_eq_of_mem hlE
        have h3 := Finset.card_le_card hE
        rw [this] at h3
        have h4 := (Finset.card_insert_le (r i0) ((part.erase i0).image l ∪ (part.erase i0).image r))
        omega
    · rcases Nat.eq_zero_or_pos n with h0 | hpos
      · have hl00 : l i0 = 0 := zz' h0
        rw [← hl00]; exact Finset.mem_image_of_mem l hi0
      · obtain ⟨hz, _⟩ := z' hpos
        exact Finset.image_subset_image (Finset.erase_subset i0 part) hz
    · rw [hsr]; exact Finset.mem_image_of_mem r hi0

end Erdos634.BeesonFan5

#print axioms Erdos634.BeesonFan5.interval_cover_card
