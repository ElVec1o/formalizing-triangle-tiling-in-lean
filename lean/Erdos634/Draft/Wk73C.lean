import Erdos634.Draft.Wk73A

/-!
# Wk73C: literal enclosures with a checked inclusion, and chunk combinators for kernel tests

NOTE / UNAUDITED beyond the build.  Credit: M. Laczkovich, DCG 19 (1998) (Thm 2); generic helpers.
* `ivIncl a b` (`a ⊆ b`), `InIV_of_incl`, `litFS A e lit h`: an element of `fastAlg A` with a LITERAL enclosure `lit` that is checked (by `h : ivIncl (A.iv e) lit = true`) to contain the tight enclosure.
* `range_of_all`: `(List.range' lo len).all P = true → ∀ j ∈ [lo, lo + len), P j = true`; `union_range`: glue two adjacent ranges.  These let the tests be split into small kernel computations.
-/

namespace Erdos634.Draft.Wk73

open Erdos634.Draft.Wk72

def ivIncl (a b : IV) : Bool := decide (b.1 ≤ a.1 ∧ a.2 ≤ b.2)

theorem InIV_of_incl {a b : IV} {x : ℝ} (h : ivIncl a b = true) (hx : InIV a x) : InIV b x := by
  unfold ivIncl at h
  have h' : b.1 ≤ a.1 ∧ a.2 ≤ b.2 := of_decide_eq_true h
  obtain ⟨h1, h2⟩ := h'
  have h1' : (b.1 : ℝ) ≤ (a.1 : ℝ) := Rat.cast_le.mpr h1
  have h2' : (a.2 : ℝ) ≤ (b.2 : ℝ) := Rat.cast_le.mpr h2
  exact ⟨h1'.trans hx.1, hx.2.trans h2'⟩

def litFS (A : Alg) (e : A.S) (lit : IV) (h : ivIncl (A.iv e) lit = true) : FS A :=
  ⟨e, lit, InIV_of_incl h (A.iv_sound e)⟩

theorem range_of_all {lo len : ℕ} {P : ℕ → Bool} (h : (List.range' lo len).all P = true) :
    ∀ j, lo ≤ j → j < lo + len → P j = true := by
  intro j h1 h2
  rw [List.all_eq_true] at h
  exact h j (List.mem_range'.mpr ⟨j - lo, by omega, by omega⟩)

theorem union_range {P : ℕ → Prop} {a b c : ℕ} (h1 : ∀ j, a ≤ j → j < b → P j) (h2 : ∀ j, b ≤ j → j < c → P j) :
    ∀ j, a ≤ j → j < c → P j := by
  intro j ha hc
  rcases lt_or_ge j b with h | h
  · exact h1 j ha h
  · exact h2 j h hc

end Erdos634.Draft.Wk73
