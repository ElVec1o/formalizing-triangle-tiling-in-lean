import Mathlib

/-!
Credit: Michael Beeson and Rosu (Lemma 34, Case 3: the sector `alpha + 2 beta` is filled by three tiles), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.
# BRPF W4 S6: arithmetic of three disjoint wedges filling a sector  (NOTE/UNAUDITED)
`three_core`: three open intervals inside `[A, B]`, pairwise disjoint, with total width `B - A`, tile it: one starts at `A` and one ends at `B`.
-/

namespace Erdos634.Draft.BRPFW4

theorem disj_of_no_common {l1 h1 l2 h2 : ℝ} (h : ¬ ∃ φ : ℝ, l1 < φ ∧ φ < h1 ∧ l2 < φ ∧ φ < h2) (hl1 : l1 < h1) (hl2 : l2 < h2) :
    h1 ≤ l2 ∨ h2 ≤ l1 := by
  by_contra hc
  push_neg at hc
  obtain ⟨c1, c2⟩ := hc
  have hmm : max l1 l2 < min h1 h2 := max_lt (lt_min hl1 c2) (lt_min c1 hl2)
  have a1 := le_max_left l1 l2
  have a2 := le_max_right l1 l2
  have b1 := min_le_left h1 h2
  have b2 := min_le_right h1 h2
  exact h ⟨(max l1 l2 + min h1 h2) / 2, by linarith, by linarith, by linarith, by linarith⟩

theorem three_core {A B l1 h1 l2 h2 l3 h3 : ℝ}
    (a1 : A ≤ l1) (a2 : A ≤ l2) (a3 : A ≤ l3) (b1 : h1 ≤ B) (b2 : h2 ≤ B) (b3 : h3 ≤ B)
    (w1 : l1 < h1) (w2 : l2 < h2) (w3 : l3 < h3)
    (d12 : h1 ≤ l2 ∨ h2 ≤ l1) (d13 : h1 ≤ l3 ∨ h3 ≤ l1) (d23 : h2 ≤ l3 ∨ h3 ≤ l2)
    (hs : (h1 - l1) + (h2 - l2) + (h3 - l3) = B - A) :
    (l1 = A ∨ l2 = A ∨ l3 = A) ∧ (h1 = B ∨ h2 = B ∨ h3 = B) := by
  constructor
  · by_contra hne
    push_neg at hne
    obtain ⟨n1, n2, n3⟩ := hne
    have p1 := lt_of_le_of_ne a1 (Ne.symm n1)
    have p2 := lt_of_le_of_ne a2 (Ne.symm n2)
    have p3 := lt_of_le_of_ne a3 (Ne.symm n3)
    rcases d12 with x | x <;> rcases d13 with y | y <;> rcases d23 with z | z <;> linarith
  · by_contra hne
    push_neg at hne
    obtain ⟨n1, n2, n3⟩ := hne
    have p1 := lt_of_le_of_ne b1 n1
    have p2 := lt_of_le_of_ne b2 n2
    have p3 := lt_of_le_of_ne b3 n3
    rcases d12 with x | x <;> rcases d13 with y | y <;> rcases d23 with z | z <;> linarith

end Erdos634.Draft.BRPFW4
