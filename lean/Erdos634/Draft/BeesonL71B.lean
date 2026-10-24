import Erdos634.Draft.BeesonL71A

/-!
# Beeson 1206.1974 v7, Lemma 7.1, chunk B: the parity count along the fan (the combinatorial core of the printed proof)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.1), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

Abstract fan `Delta_0, ..., Delta_{k-1}` at `Q`, rays `0, ..., k` (tile `i` lies between rays `i` and `i+1`).  `cl i` / `cr i`: the tile's edge on
ray `i` / `i+1` is a `c` edge.  A tile with an `alpha`/`beta` angle at `Q` has exactly ONE `c` edge at `Q` (its angle is opposite `a` or `b`);
the right-angle tile has none (its two edges at `Q` are `a`, `b`).  `fan_parity`: if tile 0 has `c` on ray 0, tile `k-1` has no `c` on
its last ray, and the number of non-right tiles is even, then at some interior ray `i+1` exactly one of the two adjacent tiles has a `c`
edge there, i.e. an `a/c` or `b/c` edge at `Q` (the other tile's edge on that ray is then `a` or `b`).
-/

namespace Erdos634.BeesonL71

open Finset

def b2n (b : Bool) : ℕ := if b then 1 else 0

theorem telescope (cl cr : ℕ → Bool) (hm : ∀ i, cr i = cl (i + 1)) (k : ℕ) :
    (∑ i ∈ range (k + 1), (b2n (cl i) + b2n (cr i))) % 2 = (b2n (cl 0) + b2n (cr k)) % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, hm k]
    unfold b2n; split_ifs <;> simp_all <;> omega

theorem fan_parity (k : ℕ) (hk : 0 < k) (nr cl cr : ℕ → Bool)
    (hnr : ∀ i, i < k → nr i = true → (cl i = true ↔ cr i = false))
    (hr : ∀ i, i < k → nr i = false → cl i = false ∧ cr i = false)
    (h0 : cl 0 = true) (hk' : cr (k - 1) = false)
    (hev : Even (∑ i ∈ range k, b2n (nr i))) :
    ∃ i, i + 1 < k ∧ cr i ≠ cl (i + 1) := by
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hk2 : cr k' = false := by simpa using hk'
  have hm : ∀ i, i < k' → cr i = cl (i + 1) := fun i hi => hno i (by omega)
  -- extend the matching to all indices by redefining beyond k'
  set cl' : ℕ → Bool := fun i => if i ≤ k' then cl i else false with hcl'
  set cr' : ℕ → Bool := fun i => if i < k' then cr i else if i = k' then cr i else cl' (i + 1) with hcr'
  have hm' : ∀ i, cr' i = cl' (i + 1) := by
    intro i
    simp only [hcr', hcl']
    by_cases h1 : i < k'
    · simp [h1, show i + 1 ≤ k' by omega, hm i h1]
    · by_cases h2 : i = k'
      · subst h2; simp [hk2]
      · simp [h1, h2, show ¬ i + 1 ≤ k' by omega]
  have htel := telescope cl' cr' hm' k'
  have hsum : ∑ i ∈ range (k' + 1), (b2n (cl' i) + b2n (cr' i)) = ∑ i ∈ range (k' + 1), b2n (nr i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < k' + 1 := Finset.mem_range.mp hi
    have hl : cl' i = cl i := by simp [hcl', show i ≤ k' by omega]
    have hr2 : cr' i = cr i := by
      simp only [hcr']
      by_cases h1 : i < k'
      · simp [h1]
      · have : i = k' := by omega
        subst this; simp
    rw [hl, hr2]
    cases hn : nr i
    · obtain ⟨a, b⟩ := hr i hi' hn; simp [a, b, b2n]
    · have := hnr i hi' hn
      cases hc : cl i <;> cases hd : cr i <;> simp_all [b2n]
  rw [hsum] at htel
  have h0' : cl' 0 = true := by simp [hcl', h0]
  have hk'' : cr' k' = false := by simp [hcr', hk2]
  have e1 : b2n true = 1 := rfl
  have e2 : b2n false = 0 := rfl
  rw [h0', hk'', e1, e2] at htel
  obtain ⟨t, ht⟩ := hev
  omega

/-- Witness for every hypothesis: `k = 2`, two non-right tiles (an `alpha` then a `beta`), `c` on the first ray (tile 0) and on the
second ray (tile 1's first ray), none on the last ray: all hypotheses hold and the conclusion is witnessed at `i = 0`. -/
theorem witness_parity : ∃ (k : ℕ) (nr cl cr : ℕ → Bool), 0 < k ∧
    (∀ i, i < k → nr i = true → (cl i = true ↔ cr i = false)) ∧ (∀ i, i < k → nr i = false → cl i = false ∧ cr i = false) ∧
    cl 0 = true ∧ cr (k - 1) = false ∧ Even (∑ i ∈ range k, b2n (nr i)) := by
  refine ⟨2, fun _ => true, fun i => decide (i < 2), fun _ => false, by norm_num, ?_, ?_, rfl, rfl, ?_⟩
  · intro i hi _; simp; omega
  · intro i _ h; simp at h
  · exact ⟨1, by simp [b2n, Finset.sum_range_succ]⟩

end Erdos634.BeesonL71

#print axioms Erdos634.BeesonL71.fan_parity
#print axioms Erdos634.BeesonL71.witness_parity
