import Mathlib
import Erdos634.Draft.BeesonRowL30
import Erdos634.Draft.BRPFW4Lat
import Erdos634.Draft.BeesonFan9Geom

/-!
# BRPF W4, session S1 (module C2): the rigidity windows of the paper's tile as statements about finite families of edges (segment-partition form)

NOTE, UNAUDITED.  Credit: Michael Beeson and Rosu (Lemma 30 A, B, C, used in Lemmas 32-34), Laczkovich, Bonfioli, Zhang, Paliy, Herdt.  Formalization debt.

`window_A/B/C`: real/natural form of `BeesonRowL30.lemma30_A/B/C` (one window `k` for the paper's tile: `n a`, `n b`, `n c` for `n < k`).  `sum_split3` (copied verbatim from `ThmDRowFarLat`: tile-independent)
splits a finite family of edges of lengths in `{a, b, c}` into counts.  `all_len_a/b`, `no_b_of_c`: if the edges covering a segment of length `n a` (resp. `n b`, `n c`), `n < k`, all have lengths in
`{a,b,c}`, then all are `a` (resp. all `b`; none is `b`).  These are the "partition of a segment by edges + Lemma 30" steps of the printed proofs of Lemmas 32 and 33.
-/

open scoped Classical

namespace Erdos634.Draft.BRPFW4

theorem sum_split3 {ι : Type*} (s : Finset ι) (len : ι → ℝ) (a b c : ℝ)
    (h : ∀ e ∈ s, len e = a ∨ len e = b ∨ len e = c) :
    ∃ P Q R : ℕ, ((P : ℝ) * a + (Q : ℝ) * b + (R : ℝ) * c = ∑ e ∈ s, len e) ∧
      (Q = 0 → R = 0 → ∀ e ∈ s, len e = a) := by
  classical
  refine ⟨(s.filter fun e => len e = a).card,
          (s.filter fun e => ¬ len e = a ∧ len e = b).card,
          (s.filter fun e => ¬ len e = a ∧ ¬ len e = b).card, ?_, ?_⟩
  · have hsplit1 := Finset.sum_filter_add_sum_filter_not s (fun e => len e = a) len
    have hsplit2 := Finset.sum_filter_add_sum_filter_not
      (s.filter fun e => ¬ len e = a) (fun e => len e = b) len
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
    have hA : ∑ e ∈ s.filter (fun e => len e = a), len e
        = ((s.filter fun e => len e = a).card : ℝ) * a := by
      rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2),
        Finset.sum_const, nsmul_eq_mul]
    have hB : ∑ e ∈ s.filter (fun e => ¬ len e = a ∧ len e = b), len e
        = ((s.filter fun e => ¬ len e = a ∧ len e = b).card : ℝ) * b := by
      rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2.2),
        Finset.sum_const, nsmul_eq_mul]
    have hC : ∑ e ∈ s.filter (fun e => ¬ len e = a ∧ ¬ len e = b), len e
        = ((s.filter fun e => ¬ len e = a ∧ ¬ len e = b).card : ℝ) * c := by
      rw [Finset.sum_congr rfl (fun e he => ?_), Finset.sum_const, nsmul_eq_mul]
      have hmem := Finset.mem_filter.mp he
      rcases h e hmem.1 with h' | h' | h'
      · exact absurd h' hmem.2.1
      · exact absurd h' hmem.2.2
      · exact h'
    rw [hA] at hsplit1
    rw [hB, hC] at hsplit2
    linarith [hsplit1, hsplit2]
  · intro hQ hR e he
    by_contra hne
    by_cases hb : len e = b
    · have : e ∈ s.filter (fun e => ¬ len e = a ∧ len e = b) := Finset.mem_filter.mpr ⟨he, hne, hb⟩
      rw [Finset.card_eq_zero] at hQ
      rw [hQ] at this; simp at this
    · have : e ∈ s.filter (fun e => ¬ len e = a ∧ ¬ len e = b) := Finset.mem_filter.mpr ⟨he, hne, hb⟩
      rw [Finset.card_eq_zero] at hR
      rw [hR] at this; simp at this


section win
variable {k m : ℕ}

theorem window_A (hm : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k) {w P Q R : ℕ} (hw : 1 ≤ w) (hwk : w < k)
    (h : (P : ℝ) * ((k : ℝ) * m) + Q * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) + R * (k : ℝ) ^ 2 = w * ((k : ℝ) * m)) :
    P = w ∧ Q = 0 ∧ R = 0 := by
  have hz : (P : ℤ) * ((k : ℤ) * m) + Q * ((k : ℤ) ^ 2 - (m : ℤ) ^ 2) + R * (k : ℤ) ^ 2 = w * ((k : ℤ) * m) := by exact_mod_cast h
  have := Erdos634.BeesonRowL30.lemma30_A (k := (k : ℤ)) (m := (m : ℤ)) (by exact_mod_cast hm) (by exact_mod_cast hmk)
    (Nat.isCoprime_iff_coprime.mpr hco) (n := (w : ℤ)) (by exact_mod_cast hw) (by exact_mod_cast hwk)
    (by positivity) (by positivity) (by positivity) hz
  omega

theorem window_B (hm : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k) {w P Q R : ℕ} (hw : 1 ≤ w) (hwk : w < k)
    (h : (P : ℝ) * ((k : ℝ) * m) + Q * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) + R * (k : ℝ) ^ 2 = w * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) :
    P = 0 ∧ Q = w ∧ R = 0 := by
  have hz : (P : ℤ) * ((k : ℤ) * m) + Q * ((k : ℤ) ^ 2 - (m : ℤ) ^ 2) + R * (k : ℤ) ^ 2 = w * ((k : ℤ) ^ 2 - (m : ℤ) ^ 2) := by exact_mod_cast h
  have := Erdos634.BeesonRowL30.lemma30_B (k := (k : ℤ)) (m := (m : ℤ)) (by exact_mod_cast hm) (by exact_mod_cast hmk)
    (Nat.isCoprime_iff_coprime.mpr hco) (n := (w : ℤ)) (by exact_mod_cast hw) (by exact_mod_cast hwk)
    (by positivity) (by positivity) (by positivity) hz
  omega

theorem window_C (hm : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k) {w P Q R : ℕ} (hw : 1 ≤ w) (hwk : w < k)
    (h : (P : ℝ) * ((k : ℝ) * m) + Q * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) + R * (k : ℝ) ^ 2 = w * (k : ℝ) ^ 2) : Q = 0 := by
  have hz : (P : ℤ) * ((k : ℤ) * m) + Q * ((k : ℤ) ^ 2 - (m : ℤ) ^ 2) + R * (k : ℤ) ^ 2 = w * (k : ℤ) ^ 2 := by exact_mod_cast h
  have := Erdos634.BeesonRowL30.lemma30_C (k := (k : ℤ)) (m := (m : ℤ)) (by exact_mod_cast hm) (by exact_mod_cast hmk)
    (Nat.isCoprime_iff_coprime.mpr hco) (n := (w : ℤ)) (by exact_mod_cast hw) (by exact_mod_cast hwk)
    (by positivity) (by positivity) (by positivity) hz
  exact_mod_cast this

/-- **segment of length `w a`, `w < k`, covered by edges of lengths in `{a, b, c}`: all edges are `a`** (cf. `ThmDRowFarLat.all_len_a`). -/
theorem all_len_a {ι : Type*} (s : Finset ι) (len : ι → ℝ) (hm : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k)
    {w : ℕ} (hw : 1 ≤ w) (hwk : w < k)
    (h : ∀ e ∈ s, len e = (k : ℝ) * m ∨ len e = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 ∨ len e = (k : ℝ) ^ 2)
    (hsum : ∑ e ∈ s, len e = (w : ℝ) * ((k : ℝ) * m)) : ∀ e ∈ s, len e = (k : ℝ) * m := by
  obtain ⟨P, Q, R, hPQR, hall⟩ := sum_split3 s len _ _ _ h
  have := window_A hm hmk hco hw hwk (P := P) (Q := Q) (R := R) (by rw [hPQR, hsum])
  exact hall this.2.1 this.2.2

theorem lens_distinct (hm : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k) :
    (k : ℝ) * m ≠ (k : ℝ) ^ 2 - (m : ℝ) ^ 2 ∧ (k : ℝ) * m ≠ (k : ℝ) ^ 2 ∧ (k : ℝ) ^ 2 - (m : ℝ) ^ 2 ≠ (k : ℝ) ^ 2 := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmkR : (m : ℝ) < k := by exact_mod_cast hmk
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hz : (k : ℤ) ^ 2 - (m : ℤ) ^ 2 = ((1 : ℕ) : ℤ) * ((k : ℤ) * m) := by
      have : ((k : ℤ) * m : ℤ) = (k : ℤ) ^ 2 - (m : ℤ) ^ 2 := by exact_mod_cast h
      simpa using this.symm
    exact Erdos634.Draft.BeesonFan9.not_b_mul_a (k := (k : ℤ)) (m := (m : ℤ)) (by exact_mod_cast hm) (by exact_mod_cast hmk)
      (Nat.isCoprime_iff_coprime.mpr hco) 1 hz
  · intro h; nlinarith
  · intro h; nlinarith

/-- three-way count with membership information (lengths pairwise distinct) -/
theorem split3d {ι : Type*} (s : Finset ι) (len : ι → ℝ) {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ e ∈ s, len e = a ∨ len e = b ∨ len e = c) :
    ∃ P Q R : ℕ, (P : ℝ) * a + Q * b + R * c = ∑ e ∈ s, len e ∧
      (∀ e ∈ s, len e = a → 1 ≤ P) ∧ (∀ e ∈ s, len e = b → 1 ≤ Q) ∧ (∀ e ∈ s, len e = c → 1 ≤ R) := by
  classical
  refine ⟨(s.filter fun e => len e = a).card, (s.filter fun e => len e = b).card, (s.filter fun e => len e = c).card, ?_, ?_, ?_, ?_⟩
  · have hs : s = (s.filter fun e => len e = a) ∪ (s.filter fun e => len e = b) ∪ (s.filter fun e => len e = c) := by
      ext e; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro he; rcases h e he with h1 | h1 | h1 <;> tauto
      · rintro ((⟨he, -⟩ | ⟨he, -⟩) | ⟨he, -⟩) <;> exact he
    have d1 : Disjoint (s.filter fun e => len e = a) (s.filter fun e => len e = b) := by
      rw [Finset.disjoint_filter]; intro e _ h1 h2; exact hab (h1.symm.trans h2)
    have d2 : Disjoint ((s.filter fun e => len e = a) ∪ (s.filter fun e => len e = b)) (s.filter fun e => len e = c) := by
      rw [Finset.disjoint_union_left]; constructor <;> rw [Finset.disjoint_filter] <;> intro e _ h1 h2
      · exact hac (h1.symm.trans h2)
      · exact hbc (h1.symm.trans h2)
    conv_rhs => rw [hs, Finset.sum_union d2, Finset.sum_union d1]
    rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2 : ∀ e ∈ s.filter (fun e => len e = a), len e = a),
      Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2 : ∀ e ∈ s.filter (fun e => len e = b), len e = b),
      Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2 : ∀ e ∈ s.filter (fun e => len e = c), len e = c)]
    simp [Finset.sum_const, nsmul_eq_mul]
  · intro e he h1; exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, h1⟩⟩
  · intro e he h1; exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, h1⟩⟩
  · intro e he h1; exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, h1⟩⟩

/-- **segment of length `w b`, `w < k`: all edges are `b`** -/
theorem all_len_b {ι : Type*} (s : Finset ι) (len : ι → ℝ) (hm : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k)
    {w : ℕ} (hw : 1 ≤ w) (hwk : w < k)
    (h : ∀ e ∈ s, len e = (k : ℝ) * m ∨ len e = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 ∨ len e = (k : ℝ) ^ 2)
    (hsum : ∑ e ∈ s, len e = (w : ℝ) * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) : ∀ e ∈ s, len e = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
  obtain ⟨hab, hac, hbc⟩ := lens_distinct hm hmk hco
  obtain ⟨P, Q, R, hPQR, hP, -, hR⟩ := split3d s len hab hac hbc h
  have h3 := window_B hm hmk hco hw hwk (P := P) (Q := Q) (R := R) (by rw [hPQR, hsum])
  intro e he
  rcases h e he with h1 | h1 | h1
  · have := hP e he h1; omega
  · exact h1
  · have := hR e he h1; omega

/-- **a segment of length `w c`, `w < k`, is covered by edges none of which is a `b` edge** (printed use of Lemma 30 C) -/
theorem no_b_of_c {ι : Type*} (s : Finset ι) (len : ι → ℝ) (hm : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k)
    {w : ℕ} (hw : 1 ≤ w) (hwk : w < k)
    (h : ∀ e ∈ s, len e = (k : ℝ) * m ∨ len e = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 ∨ len e = (k : ℝ) ^ 2)
    (hsum : ∑ e ∈ s, len e = (w : ℝ) * (k : ℝ) ^ 2) : ∀ e ∈ s, len e ≠ (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
  obtain ⟨hab, hac, hbc⟩ := lens_distinct hm hmk hco
  obtain ⟨P, Q, R, hPQR, -, hQ, -⟩ := split3d s len hab hac hbc h
  have h0 := window_C hm hmk hco hw hwk (P := P) (Q := Q) (R := R) (by rw [hPQR, hsum])
  intro e he h1
  have := hQ e he h1; omega

/-- the first edge of a chord of length `j b`, `j < k`, is a `b` edge (e/f convention: `a = e f`, `b = f^2 - e^2`, `c = f^2`; here `k = f`, `m = e`) -/
theorem first_len_jbB (hm : 1 ≤ m) (hmk : m < k) (hco : Nat.Coprime m k) {x y z j : ℕ} (hj1 : 1 ≤ j) (hj : j < k)
    {l : ℝ} (hl : l = (m : ℝ) * k ∨ l = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 ∨ l = (k : ℝ) ^ 2)
    (h : l + ((x : ℝ) * ((m : ℝ) * k) + y * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2) + z * (k : ℝ) ^ 2) = (j : ℝ) * ((k : ℝ) ^ 2 - (m : ℝ) ^ 2)) :
    l = (k : ℝ) ^ 2 - (m : ℝ) ^ 2 := by
  rcases hl with rfl | rfl | rfl
  · exfalso
    have := window_B hm hmk hco (w := j) (P := x + 1) (Q := y) (R := z) hj1 hj (by push_cast; linarith)
    omega
  · rfl
  · exfalso
    have := window_B hm hmk hco (w := j) (P := x) (Q := y) (R := z + 1) hj1 hj (by push_cast; linarith)
    omega

end win

end Erdos634.Draft.BRPFW4
