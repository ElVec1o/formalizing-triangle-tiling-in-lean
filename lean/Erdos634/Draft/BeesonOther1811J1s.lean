import Erdos634.Draft.BeesonOther1811J1

/-!
# Beeson 1811.09723 v5, Lemma 14: p-slices of the box (to keep each `lean` process small)

NOTE, UNAUDITED.  Credit: Michael Beeson (Lemma 14, Fig. 24), Laczkovich, Zhang, Herdt, Rosu, Paliy.
-/

namespace Erdos634.Draft.BeesonOther1811J

def BoxOKr (L : List (ℕ × ℕ × ℕ)) (N : ℕ) (an : ℤ) (ps : List ℕ) : Prop :=
  ∀ p ∈ ps, ∀ q ∈ List.range (N/6+2), ∀ r ∈ List.range (N/6+2),
    2 ≤ r → p + q + r < N/6+2 → (an = -1 → 1 ≤ p ∧ 1 ≤ q) → CellOK L N an p q r

set_option synthInstance.maxSize 4096 in
instance (L : List (ℕ × ℕ × ℕ)) (N : ℕ) (an : ℤ) (ps : List ℕ) : Decidable (BoxOKr L N an ps) := by
  unfold BoxOKr; infer_instance

theorem boxOK_of_cover {L N an} (ps : List ℕ) (hps : ∀ p, p < N/6+2 → p ∈ ps) (h : BoxOKr L N an ps) : BoxOK L N an :=
  fun p hp => h p (hps p (List.mem_range.1 hp))

theorem boxOKr_append {L N an} {ps qs : List ℕ} (h1 : BoxOKr L N an ps) (h2 : BoxOKr L N an qs) : BoxOKr L N an (ps ++ qs) := by
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · exact h1 p h
  · exact h2 p h

end Erdos634.Draft.BeesonOther1811J
