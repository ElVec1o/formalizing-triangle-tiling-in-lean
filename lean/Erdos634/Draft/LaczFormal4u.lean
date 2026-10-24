-- Draft/LaczFormal4u.lean -- Laczkovich, DCG 19 (1998), Lemma 9 (first half): a pair of rows with D != 0 in a minimal system.
--   `exists_detpair`.  See `LaczFormal4t`.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Lemmas 9, 10), Beeson, Beeson-Zhang.
import Erdos634.Draft.LaczFormal4t

open scoped BigOperators Classical

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 6400000

/-- `(w, c)` is the coefficient vector and value of a row of the system (corner or interior). -/
def RowOf {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (S : MSys n a v) (w : Fin 3 → ℕ) (c : ℝ) : Prop :=
  (∃ i, w = S.cc i ∧ (c = a i ∨ c = a i - 1) ∧ ∑ l, (w l : ℝ) * v l = c) ∨
  (∃ t ∈ S.rows, w = t.c ∧ c = t.b ∧ (t.b = 1 ∨ t.b = 2) ∧ ∑ l, (w l : ℝ) * v l = c)

theorem exists_detpair {n : ℕ} {a : Fin n → ℝ} {v : Fin 3 → ℝ} (hv : ∀ l, 0 < v l) (hs : v 0 + v 1 + v 2 = 1)
    (haC : ∀ i, 0 < a i ∧ a i < 2 ∧ a i ≠ 1) (hsumA : ∑ i, a i < n) (S : MSys n a v) (hmin : S.IsMin) :
    ∃ (w w' : Fin 3 → ℕ) (c c' : ℝ), RowOf S w c ∧ RowOf S w' c' ∧ (∀ l, w l ≤ S.N) ∧ (∀ l, w' l ≤ S.N) ∧
      (w 0 = 0 ∨ w 1 = 0 ∨ w 2 = 0) ∧ (w' 0 = 0 ∨ w' 1 = 0 ∨ w' 2 = 0) ∧
      Erdos634.Draft.LaczFormal.detD (w 0) (w 1) (w 2) (w' 0) (w' 1) (w' 2) ≠ 0 := by
  set L : List Row := S.rows.toList with hL
  have hLmem : ∀ k : Fin L.length, L.get k ∈ S.rows := fun k => Multiset.mem_toList.1 (List.get_mem L k)
  have hsumL : ∀ f : Row → ℕ, ∑ k : Fin L.length, f (L.get k) = (S.rows.map f).sum := by
    intro f
    rw [sum_list_get]
    conv_rhs => rw [← Multiset.coe_toList S.rows]
    simp [hL]
  let rowvec : Fin n ⊕ Fin L.length → Fin 3 → ℕ := Sum.elim (fun i => S.cc i) (fun k => (L.get k).c)
  let rowval : Fin n ⊕ Fin L.length → ℝ := Sum.elim (fun i => ∑ l, (S.cc i l : ℝ) * v l) (fun k => ((L.get k).b : ℝ))
  let aι : Fin n ⊕ Fin L.length → ℝ := Sum.elim a (fun _ => 0)
  let C : Finset (Fin n ⊕ Fin L.length) := Finset.univ.image Sum.inl
  have hCmem : ∀ k, k ∈ C ↔ ∃ i, k = Sum.inl i := by
    intro k
    simp [C, eq_comm]
  have hrowsum : ∀ k, ∑ l, (rowvec k l : ℝ) * v l = rowval k := by
    intro k
    rcases k with i | k
    · rfl
    · exact (S.hrows _ (hLmem k)).1
  have hcolι : ∀ l, ∑ k, rowvec k l = S.N := by
    intro l
    rw [Fintype.sum_sum_type]
    simp only [rowvec, Sum.elim_inl, Sum.elim_inr]
    rw [hsumL (fun t => t.c l)]
    exact S.col_eq l
  have hGood : Erdos634.Draft.LaczFormal32.Good C aι (v 0) (v 1) (v 2) (fun k => rowvec k 0) (fun k => rowvec k 1) (fun k => rowvec k 2) rowval := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      have := hrowsum k
      rw [Fin.sum_univ_three] at this
      exact this
    · intro k hk
      obtain ⟨i, rfl⟩ := (hCmem k).1 hk
      exact S.hc i
    · intro k hk
      rcases k with i | k
      · exact absurd ((hCmem _).2 ⟨i, rfl⟩) hk
      · rcases (S.hrows _ (hLmem k)).2 with h | h
        · right; left; show ((L.get k).b : ℝ) = 1; rw [h]; norm_num
        · right; right; show ((L.get k).b : ℝ) = 2; rw [h]; norm_num
    · rw [hcolι 0, hcolι 1]
    · rw [hcolι 1, hcolι 2]
    · have := S.hiv 0 1 (by decide)
      rcases this with ⟨i, hi⟩ | ⟨t, ht, hne⟩
      · exact ⟨Sum.inl i, hi⟩
      · obtain ⟨k, hk⟩ := List.mem_iff_get.1 (Multiset.mem_toList.2 ht)
        exact ⟨Sum.inr k, by show (L.get k).c 0 ≠ (L.get k).c 1; rw [hk]; exact hne⟩
    · have := S.hiv 0 2 (by decide)
      rcases this with ⟨i, hi⟩ | ⟨t, ht, hne⟩
      · exact ⟨Sum.inl i, hi⟩
      · obtain ⟨k, hk⟩ := List.mem_iff_get.1 (Multiset.mem_toList.2 ht)
        exact ⟨Sum.inr k, by show (L.get k).c 0 ≠ (L.get k).c 2; rw [hk]; exact hne⟩
    · have := S.hiv 1 2 (by decide)
      rcases this with ⟨i, hi⟩ | ⟨t, ht, hne⟩
      · exact ⟨Sum.inl i, hi⟩
      · obtain ⟨k, hk⟩ := List.mem_iff_get.1 (Multiset.mem_toList.2 ht)
        exact ⟨Sum.inr k, by show (L.get k).c 1 ≠ (L.get k).c 2; rw [hk]; exact hne⟩
  have hCinj : Function.Injective (Sum.inl : Fin n → Fin n ⊕ Fin L.length) := Sum.inl_injective
  have hsumAι : ∑ k ∈ C, aι k < C.card := by
    have e1 : ∑ k ∈ C, aι k = ∑ i, a i := by
      simp only [C]
      rw [Finset.sum_image (fun x _ y _ h => hCinj h)]
      simp [aι]
    have e2 : C.card = n := by
      simp only [C]
      rw [Finset.card_image_of_injective _ hCinj]
      simp
    rw [e1, e2]
    exact hsumA
  have hhaC : ∀ k ∈ C, 0 < aι k ∧ aι k < 2 ∧ aι k ≠ 1 := by
    intro k hk
    obtain ⟨i, rfl⟩ := (hCmem k).1 hk
    exact haC i
  have hhmin : ∀ k, rowvec k 0 = 0 ∨ rowvec k 1 = 0 ∨ rowvec k 2 = 0 := by
    intro k
    rcases k with i | k
    · exact min_zero_corner hv hs haC S hmin i
    · exact min_zero hv hs S hmin _ (hLmem k)
  obtain ⟨i, j, hD⟩ := Erdos634.Draft.LaczFormal32.lemma10_min (hv 0) (hv 1) (hv 2) hs hhaC hsumAι hGood hhmin
  have hrow : ∀ k, RowOf S (rowvec k) (rowval k) := by
    intro k
    rcases k with i | k
    · left
      refine ⟨i, rfl, S.hc i, ?_⟩
      exact hrowsum (Sum.inl i)
    · right
      obtain ⟨hb1, hb2⟩ := S.hrows _ (hLmem k)
      exact ⟨L.get k, hLmem k, rfl, rfl, hb2, hrowsum (Sum.inr k)⟩
  have hbd : ∀ k l, rowvec k l ≤ S.N := fun k l => by
    rw [← hcolι l]
    exact Finset.single_le_sum (f := fun k => rowvec k l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  exact ⟨rowvec i, rowvec j, rowval i, rowval j, hrow i, hrow j, hbd i, hbd j, hhmin i, hhmin j, by simpa using hD⟩

end Erdos634.Draft.LaczFormal4
