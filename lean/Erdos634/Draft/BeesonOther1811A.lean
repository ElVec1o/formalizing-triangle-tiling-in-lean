import Mathlib

/-!
# Beeson, "No triangle can be cut into seven congruent triangles" (arXiv 1811.09723 v5): counting cores of Lemmas 7, 9, 12, 13

NOTE, UNAUDITED.  Credit: Michael Beeson (1811.09723), Beeson-Rosu, Zhang, Laczkovich, Herdt, Paliy.  Formalization debt, not progress
on the /goal outcomes.  These are the ABSTRACT combinatorial / arithmetic cores only; the geometric facts that feed them (which
tile sits at which boundary vertex) are NOT formalized here.  Nothing here is claimed for a real dissection except where a witness is named.

* `lemma7_pigeonhole`: core of Lemma 7.  `n` tiles along a side with `n+1` boundary points; each tile's gamma sits at an end of its
  base edge and a boundary point carries at most one gamma (gamma > pi/2).  Then some gamma is at an end point.
* `lemma9_count`: the final count of Lemma 9 (`N >= k+2`) once two non-boundary tiles are exhibited.  The case analysis that produces
  the two non-boundary tiles is geometric and NOT formalized.
* `lemma12_gamma120_arith`, `lemma12_gamma60_arith`: the two arithmetic contradictions inside the proof of Lemma 12.
  FINDING: the printed proof's step "b^2 = 0 mod a, a and b coprime: contradiction" is not a contradiction by itself (it forces
  a = b = 1, i.e. alpha = beta, excluded only by alpha/pi irrational).  `lemma12_gamma120_arith` states the corrected version.
* `lemma13_*`: the counting of Lemma 13.  FINDING (arithmetic slip in the printed gamma = pi/3 case): `3(2k-1) - 6 <= N` gives
  `6k <= N + 9`, not the printed `6k <= N + 6`; `lemma13_gamma60_printed_step_fails` exhibits `k = 5, N = 21`.  The printed
  conclusion `p+q+r <= N/6 + 1` therefore does not follow from the printed count (the sharp conclusion is `<= N/6 + 3/2`).
-/

namespace Erdos634.Draft.BeesonOther1811A

/-- Lemma 7, core: `f` sends each of the `n` tiles on the side to the boundary point (position `0..n`) carrying its gamma, injectively
(a boundary vertex carries at most one gamma since gamma > pi/2).  Then some gamma sits at position `0` or `n`. -/
theorem lemma7_pigeonhole {n : ℕ} (hn : 0 < n) (f : Fin n → Fin (n + 1)) (hf : Function.Injective f) :
    ∃ i, (f i).val = 0 ∨ (f i).val = n := by
  by_contra h
  push_neg at h
  -- every value lies in 1..n-1, a set of size n-1 < n
  have hmap : ∀ i, (f i).val - 1 < n - 1 := by
    intro i
    have h1 := (h i).1
    have h2 := (h i).2
    have h3 := (f i).isLt
    omega
  let g : Fin n → Fin (n - 1) := fun i => ⟨(f i).val - 1, hmap i⟩
  have hg : Function.Injective g := by
    intro i j hij
    apply hf
    apply Fin.ext
    have := congrArg Fin.val hij
    simp only [g] at this
    have h1 := (h i).1
    have h2 := (h j).1
    omega
  have := Fintype.card_le_of_injective g hg
  simp at this
  omega

/-- Witness that the hypotheses of `lemma7_pigeonhole` are satisfiable: `n = 3`, the injective placement `0, 1, 3`. -/
example : ∃ f : Fin 3 → Fin 4, Function.Injective f ∧ ∃ i, (f i).val = 0 ∨ (f i).val = 3 :=
  ⟨![0, 1, 3], by decide, 0, Or.inl rfl⟩

/-- Lemma 9, final count: `B` is the set of boundary tiles (`k <= |B|`) and two distinct tiles lie outside `B`. -/
theorem lemma9_count {N k : ℕ} (B : Finset (Fin N)) (hk : k ≤ B.card) (x y : Fin N) (hx : x ∉ B) (hy : y ∉ B) (hxy : x ≠ y) :
    k + 2 ≤ N := by
  have hsub : insert x (insert y B) ⊆ Finset.univ := Finset.subset_univ _
  have hxn : x ∉ insert y B := by simp [hx, hxy]
  have hc : (insert x (insert y B)).card = B.card + 2 := by
    rw [Finset.card_insert_of_notMem hxn, Finset.card_insert_of_notMem hy]
  have := Finset.card_le_card hsub
  simp at this
  omega

/-- Lemma 12 (gamma = 2 pi / 3), corrected arithmetic.  If `C = c^2 = n a b` and `C = a^2 + a b + b^2` (`C` a natural number, `c` need not be integral) with `a, b` coprime, then `a = b = 1`
(the printed text calls this a contradiction; it is one only because `a = b` makes alpha = beta, a rational multiple of pi). -/
theorem lemma12_gamma120_arith {a b C n : ℕ} (hab : Nat.Coprime a b)
    (h1 : C = n * a * b) (h2 : C = a ^ 2 + a * b + b ^ 2) : a = 1 ∧ b = 1 := by
  have h3 : n * a * b = (a ^ 2 + a * b) + b ^ 2 := by rw [← h1, h2]
  have hda : a ∣ b ^ 2 := by
    have h4 : a ∣ (a ^ 2 + a * b) + b ^ 2 := by
      rw [← h3]; exact Dvd.intro_left _ (by ring : n * b * a = n * a * b)
    exact (Nat.dvd_add_right (Dvd.dvd.add (Dvd.intro (a) (by ring)) (Dvd.intro b rfl))).mp h4
  have hdb : b ∣ a ^ 2 := by
    have h4 : b ∣ (b ^ 2 + a * b) + a ^ 2 := by
      have : b ∣ n * a * b := Dvd.intro_left _ rfl
      rw [h3] at this
      have e : (a ^ 2 + a * b) + b ^ 2 = (b ^ 2 + a * b) + a ^ 2 := by ring
      rwa [e] at this
    exact (Nat.dvd_add_right (Dvd.dvd.add (Dvd.intro b (by ring)) (Dvd.intro_left a rfl))).mp h4
  exact ⟨Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right 2 hab) hda,
    Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right 2 hab.symm) hdb⟩

/-- Witness: `a = b = 1, c^2 = 3 = 3 a b` satisfies both hypotheses (an equilateral triangle of side `sqrt 3` cut into three 30-30-120 tiles),
so the lemma is not vacuous; it is excluded in Lemma 12 only because `a = b` means alpha = beta. -/
example : ∃ a b C n : ℕ, Nat.Coprime a b ∧ C = n * a * b ∧ C = a ^ 2 + a * b + b ^ 2 :=
  ⟨1, 1, 3, 3, by decide, by decide, by decide⟩

/-- Lemma 12 (gamma = pi/3), arithmetic, CORRECTED.  `b^2 = n a b` and `c^2 = a^2 + b^2 - a b` (reals, `a, b > 0`) give
`c^2 = a^2 (n^2 - n + 1)`.  FINDING: the printed text concludes `c^2 = a^2` (hence `a = c`, "contradiction"); that holds only when
`n^2 = n`, i.e. `n = 1` (`b = a`).  `lemma12_gamma60_printed_algebra_fails` gives `a = 1, n = 3` (`b = 3`, `c^2 = 7`). -/
theorem lemma12_gamma60_arith {a b c n : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h1 : b ^ 2 = n * a * b) (h2 : c ^ 2 = a ^ 2 + b ^ 2 - a * b) : c ^ 2 = a ^ 2 * (n ^ 2 - n + 1) := by
  have hb' : b = n * a := by
    have : b * (b - n * a) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hb.ne'
    · linarith
  rw [h2, hb']; ring

theorem lemma12_gamma60_printed_algebra_fails :
    ∃ a b c n : ℝ, 0 < a ∧ 0 < b ∧ b ^ 2 = n * a * b ∧ c ^ 2 = a ^ 2 + b ^ 2 - a * b ∧ c ^ 2 ≠ a ^ 2 :=
  ⟨1, 3, Real.sqrt 7, 3, by norm_num, by norm_num, by norm_num, by rw [Real.sq_sqrt (by norm_num)]; norm_num,
    by rw [Real.sq_sqrt (by norm_num)]; norm_num⟩

/-- Lemma 13 (gamma = 2 pi / 3): `3(2k-1) <= N` gives `k <= N/6 + 1` (printed conclusion; here even `N/6 + 1/2`). -/
theorem lemma13_gamma120 {k N : ℕ} (hk : 0 < k) (h : 3 * (2 * k - 1) ≤ N) : (k : ℝ) ≤ N / 6 + 1 / 2 := by
  have : 6 * k ≤ N + 3 := by omega
  have h' : (6 * k : ℝ) ≤ N + 3 := by exact_mod_cast this
  linarith

/-- Lemma 13 (gamma = pi/3), CORRECT arithmetic: `3(2k-1) - 6 <= N` gives `6k <= N + 9`, i.e. `k <= N/6 + 3/2`. -/
theorem lemma13_gamma60 {k N : ℕ} (hk : 0 < k) (h : 3 * (2 * k - 1) ≤ N + 6) : (k : ℝ) ≤ N / 6 + 3 / 2 := by
  have : 6 * k ≤ N + 9 := by omega
  have h' : (6 * k : ℝ) ≤ N + 9 := by exact_mod_cast this
  linarith

/-- The printed step `3(2k-1) - 6 <= N  ==>  6k <= N + 6` is false: `k = 5, N = 21`. -/
theorem lemma13_gamma60_printed_step_fails : ∃ k N : ℕ, 3 * (2 * k - 1) ≤ N + 6 ∧ ¬ 6 * k ≤ N + 6 :=
  ⟨5, 21, by decide, by decide⟩

#print axioms lemma7_pigeonhole
#print axioms lemma9_count
#print axioms lemma12_gamma120_arith
#print axioms lemma12_gamma60_arith
#print axioms lemma12_gamma60_printed_algebra_fails
#print axioms lemma13_gamma120
#print axioms lemma13_gamma60
#print axioms lemma13_gamma60_printed_step_fails

end Erdos634.Draft.BeesonOther1811A
