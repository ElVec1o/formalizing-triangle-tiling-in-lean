import Erdos634.Draft.BeesonFan5Interval

/-!
# Interior segment walk, chunk A: an exact interval partition is a chain (successor / predecessor adjacency)

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.2229 v4, Lemma 8: tiles on each side of an interior segment, west/east adjacency),
Beeson-Rosu, Zhang, Laczkovich, Paliy.  Formalization debt, not progress on the /goal outcomes.

Pure real arithmetic.  If `n` closed intervals `[l i, r i] ⊆ [0, s]` have pairwise disjoint interiors and total length `s`, then
every interval whose right end is `< s` is followed by one starting exactly at that end (`seg_succ`), and every interval whose left
end is `> 0` is preceded by one ending exactly there (`seg_pred`).  With `BeesonFan5.interior_wall_part` (exact partition of an
interior wall by whole tile edges) this is the order-free form of the printed "west/east adjacency on the segment".
-/

namespace Erdos634.BeesonSegWalk

open Finset Erdos634.BeesonFan5

theorem seg_succ {ι : Type*} [DecidableEq ι] (l r : ι → ℝ) (part : Finset ι) (s : ℝ) (hs : 0 ≤ s)
    (hb : ∀ i ∈ part, 0 ≤ l i ∧ l i < r i ∧ r i ≤ s)
    (hd : ∀ i ∈ part, ∀ j ∈ part, i ≠ j → r i ≤ l j ∨ r j ≤ l i)
    (hsum : ∑ i ∈ part, (r i - l i) = s) :
    ∀ i ∈ part, r i < s → ∃ j ∈ part, l j = r i := by
  intro i hi his
  set a := r i with ha
  set A := part.filter (fun j => r j ≤ a) with hA
  set B := part.filter (fun j => ¬ r j ≤ a) with hB
  have hiA : i ∈ A := Finset.mem_filter.mpr ⟨hi, le_refl _⟩
  have hBge : ∀ j ∈ B, a ≤ l j := by
    intro j hj
    obtain ⟨hjp, hjn⟩ := Finset.mem_filter.mp hj
    have hji : j ≠ i := by rintro rfl; exact hjn (le_refl _)
    rcases hd i hi j hjp (Ne.symm hji) with h | h
    · exact h
    · exfalso; apply hjn; have := (hb i hi).2.1; linarith
  have hA1 : ∑ j ∈ A, (r j - l j) ≤ a :=
    interval_total_le l r _ A a rfl (by linarith [(hb i hi).1, (hb i hi).2.1])
      (fun j hj => let h := Finset.mem_filter.mp hj; ⟨(hb j h.1).1, (hb j h.1).2.1, h.2⟩)
      (fun j hj k hk hjk => hd j (Finset.mem_filter.mp hj).1 k (Finset.mem_filter.mp hk).1 hjk)
  have hB1 : ∑ j ∈ B, ((r j - a) - (l j - a)) ≤ s - a :=
    interval_total_le (fun j => l j - a) (fun j => r j - a) _ B (s - a) rfl (by linarith)
      (fun j hj => let h := Finset.mem_filter.mp hj; ⟨by linarith [hBge j hj], by linarith [(hb j h.1).2.1],
        by linarith [(hb j h.1).2.2]⟩)
      (fun j hj k hk hjk => by
        rcases hd j (Finset.mem_filter.mp hj).1 k (Finset.mem_filter.mp hk).1 hjk with h | h
        · left; linarith
        · right; linarith)
  have hsplit := Finset.sum_filter_add_sum_filter_not part (fun j => r j ≤ a) (fun j => r j - l j)
  have hBeq : ∑ j ∈ B, ((r j - a) - (l j - a)) = ∑ j ∈ B, (r j - l j) :=
    Finset.sum_congr rfl fun j _ => by ring
  have hBs : ∑ j ∈ B, ((r j - a) - (l j - a)) = s - a := by
    rw [hBeq]; rw [hsum] at hsplit; simp only [hA, hB] at *; linarith
  have hBne : 0 < B.card := by
    rcases Nat.eq_zero_or_pos B.card with h0 | h0
    · exfalso
      have : B = ∅ := Finset.card_eq_zero.mp h0
      rw [this] at hBs; simp at hBs; linarith
    · exact h0
  obtain ⟨-, hz, -⟩ := interval_cover_card (fun j => l j - a) (fun j => r j - a) B.card B (s - a) rfl (by linarith)
    (fun j hj => let h := Finset.mem_filter.mp hj; ⟨by linarith [hBge j hj], by linarith [(hb j h.1).2.1],
        by linarith [(hb j h.1).2.2]⟩)
    (fun j hj k hk hjk => by
        rcases hd j (Finset.mem_filter.mp hj).1 k (Finset.mem_filter.mp hk).1 hjk with h | h
        · left; linarith
        · right; linarith) hBs
  obtain ⟨j, hj, hjl⟩ := Finset.mem_image.mp (hz hBne).1
  exact ⟨j, (Finset.mem_filter.mp hj).1, by first | linarith | (simp only at hjl; linarith)⟩

theorem seg_pred {ι : Type*} [DecidableEq ι] (l r : ι → ℝ) (part : Finset ι) (s : ℝ) (hs : 0 ≤ s)
    (hb : ∀ i ∈ part, 0 ≤ l i ∧ l i < r i ∧ r i ≤ s)
    (hd : ∀ i ∈ part, ∀ j ∈ part, i ≠ j → r i ≤ l j ∨ r j ≤ l i)
    (hsum : ∑ i ∈ part, (r i - l i) = s) :
    ∀ i ∈ part, 0 < l i → ∃ j ∈ part, r j = l i := by
  intro i hi hli
  obtain ⟨j, hj, hjl⟩ := seg_succ (fun k => s - r k) (fun k => s - l k) part s hs
    (fun k hk => ⟨by linarith [(hb k hk).2.2], by linarith [(hb k hk).2.1], by linarith [(hb k hk).1]⟩)
    (fun k hk m hm hkm => by
      rcases hd k hk m hm hkm with h | h
      · right; linarith
      · left; linarith)
    (by rw [← hsum]; exact Finset.sum_congr rfl fun k _ => by ring) i hi (by linarith)
  exact ⟨j, hj, by first | linarith | (simp only at hjl; linarith)⟩

end Erdos634.BeesonSegWalk

#print axioms Erdos634.BeesonSegWalk.seg_succ
#print axioms Erdos634.BeesonSegWalk.seg_pred
