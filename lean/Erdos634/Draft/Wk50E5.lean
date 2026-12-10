import Erdos634.Draft.Wk50E4

/-!
# Wk50E5: the corners of the reduced polygon along the zig-zag (DCG 19 Lemma 7, atom R3a assembled)

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425, Lemma 7.
`CornerOK B m y t k a b`: the corner of `newV` at `k` with neighbours `a`, `b` has interior angle in `{gamma, gamma + pi, delta, delta + pi}` and the class bit of the print's
sequence `(1 0)^m ++ (y :: t)` at position `k` is the class of that angle.  Proved here for `k < 2 m` (the zig-zag): odd `k = 2 j + 1` is a `W` (class 0), even `k = 2 j` an `X` (class 1),
`k = 0` is `U_1` (class 1) and `k = 2 m - 1` is `U_2` (class 0).
-/

namespace Erdos634.Draft.Wk50

open scoped Classical RealInnerProductSpace Fin.NatCast
open Erdos634.Geometry Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48 Erdos634.Draft.Wk48B Erdos634.Draft.Wk49

def Four (γ δ a : ℝ) : Prop := a = γ ∨ a = γ + Real.pi ∨ a = δ ∨ a = δ + Real.pi

def CornerOK {γ δ : ℝ} (B : PolyA γ δ) (m : ℕ) (y : Bool) (t : List Bool) (k a b : ℕ) : Prop :=
  Four γ δ (intAngle3 (newV B m a) (newV B m k) (newV B m b)) ∧
  (blk false m ++ (y :: t))[k]? = some (decide (intAngle3 (newV B m a) (newV B m k) (newV B m b) = δ ∨
    intAngle3 (newV B m a) (newV B m k) (newV B m b) = δ + Real.pi))

theorem blk_getq (m : ℕ) (r : List Bool) {k : ℕ} (hk : k < 2 * m) :
    (blk false m ++ r)[k]? = some (decide (k % 2 = 0)) := by
  rw [List.getElem?_eq_getElem (by rw [List.length_append, blk_len]; omega), blk_get_lt m r k hk]

theorem bit_true {γ δ a : ℝ} (h : a = δ ∨ a = δ + Real.pi) : decide (a = δ ∨ a = δ + Real.pi) = true :=
  decide_eq_true h

theorem bit_false {γ δ a : ℝ} (hS : Std γ δ) (h : a = γ ∨ a = γ + Real.pi) : decide (a = δ ∨ a = δ + Real.pi) = false := by
  obtain ⟨hγ, hδ, hsum, hne⟩ := hS
  apply decide_eq_false
  have hγδ : γ ≠ δ := by
    intro e; apply hne; linarith
  rintro (h1 | h1) <;> rcases h with h | h <;> first | exact hγδ (by linarith) | linarith [Real.pi_pos]

theorem newV_zig_even {γ δ : ℝ} (B : PolyA γ δ) {m j : ℕ} (h : 2 * j < 2 * m) :
    newV B m (2 * j) = zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j := by
  rw [newV_lt B h]; exact zig_even _ _ _ _ j

theorem newV_zig_odd {γ δ : ℝ} (B : PolyA γ δ) {m j : ℕ} (h : 2 * j + 1 < 2 * m) :
    newV B m (2 * j + 1) = zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ (j + 1) := by
  rw [newV_lt B h]; exact zig_odd _ _ _ _ j

/-- `W_{j+1}`, `2 j + 3 <= 2 m` -/
theorem corner_W {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) {j : ℕ} (hj : 2 * j + 3 ≤ 2 * m) :
    CornerOK B m y t (2 * j + 1) (2 * j) (2 * j + 2) := by
  obtain ⟨hγ, hδ, hsum, hne⟩ := H.std
  have hγ1 : γ < Real.pi := by linarith
  have hm : (0 : ℝ) < m := by exact_mod_cast H.hm
  have he : eB B ≠ 0 := sub_ne_zero.mpr (by have := side_ne_B B 0; rwa [zero_add] at this)
  have hℓ : 0 < ‖eB B‖ / m := div_pos (norm_pos_iff.mpr he) hm
  have hu : ‖uB B γ‖ = 1 := norm_uDir he γ
  have hc := cos_ne_zero_of_std hγ hγ1 hne
  have e1 : newV B m (2 * j) = zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ j := newV_zig_even B (by omega)
  have e2 : newV B m (2 * j + 1) = zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ (j + 1) := newV_zig_odd B (by omega)
  have e3 : newV B m (2 * j + 2) = zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ (j + 1) := by
    have := newV_zig_even B (m := m) (j := j + 1) (by omega)
    rw [show 2 * (j + 1) = 2 * j + 2 by ring] at this; exact this
  rw [CornerOK, e1, e2, e3]
  obtain ⟨a1, a2⟩ := ang_W hu (B.P.v 0) hℓ hγ hγ1 j
  rw [blk_getq m _ (by omega)]
  have hodd : (2 * j + 1) % 2 = 1 := by omega
  rcases lt_or_gt_of_ne hc with h | h
  · have := a2 h
    refine ⟨Or.inr (Or.inl this), ?_⟩
    rw [bit_false H.std (Or.inr this)]; simp [hodd]
  · have := a1 h
    refine ⟨Or.inl this, ?_⟩
    rw [bit_false H.std (Or.inl this)]; simp [hodd]

/-- `X_j`, `j >= 1`, `2 j + 2 <= 2 m` -/
theorem corner_X {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) {j : ℕ} (hj1 : 1 ≤ j) (hj : 2 * j + 2 ≤ 2 * m) :
    CornerOK B m y t (2 * j) (2 * j - 1) (2 * j + 1) := by
  obtain ⟨hγ, hδ, hsum, hne⟩ := H.std
  have hγ1 : γ < Real.pi := by linarith
  have hm : (0 : ℝ) < m := by exact_mod_cast H.hm
  have he : eB B ≠ 0 := sub_ne_zero.mpr (by have := side_ne_B B 0; rwa [zero_add] at this)
  have hℓ : 0 < ‖eB B‖ / m := div_pos (norm_pos_iff.mpr he) hm
  have hu : ‖uB B γ‖ = 1 := norm_uDir he γ
  have hc := cos_ne_zero_of_std hγ hγ1 hne
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have e1 : newV B m (2 * (i + 1) - 1) = zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ (i + 1) := by
    have := newV_zig_odd B (m := m) (j := i) (by omega)
    rw [show 2 * (i + 1) - 1 = 2 * i + 1 by omega]; exact this
  have e2 : newV B m (2 * (i + 1)) = zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ (i + 1) := newV_zig_even B (by omega)
  have e3 : newV B m (2 * (i + 1) + 1) = zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ (i + 1 + 1) := newV_zig_odd B (by omega)
  rw [CornerOK, e1, e2, e3]
  obtain ⟨a1, a2⟩ := ang_X hu (B.P.v 0) hsum hℓ hγ hγ1 (i + 1)
  rw [blk_getq m _ (by omega)]
  have hev : (2 * (i + 1)) % 2 = 0 := by omega
  rcases lt_or_gt_of_ne hc with h | h
  · have := a2 h
    refine ⟨Or.inr (Or.inr (Or.inl this)), ?_⟩
    rw [bit_true (γ := γ) (Or.inl this)]; simp [hev]
  · have := a1 h
    refine ⟨Or.inr (Or.inr (Or.inr this)), ?_⟩
    rw [bit_true (γ := γ) (Or.inr this)]; simp [hev]

/-- `U_1`: the vertex `0`, with neighbours `nn - 1` and `1` -/
theorem corner_U1 {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) :
    CornerOK B m y t 0 (nn B m - 1) 1 := by
  have h1 := (frame_data H).1
  have hm := H.hm
  have hnn := nn_ge B m
  have e0 : newV B m 0 = zX (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ 0 := by
    have := newV_zig_even B (m := m) (j := 0) (by omega); simpa using this
  have e1 : newV B m 1 = zW (B.P.v 0) (uB B γ) (‖eB B‖ / m) γ 1 := by
    have := newV_zig_odd B (m := m) (j := 0) (by omega); simpa using this
  have ea : newV B m (nn B m - 1) = B.P.v (0 - 1) := by
    rw [newV_ge B (by omega)]
    have : nn B m - 1 + 2 - 2 * m = B.N - 1 := by have := four_le B; unfold nn at *; omega
    rw [this, vN_N_sub_one]
  rw [CornerOK, e0, e1, ea, blk_getq m _ (by omega)]
  refine ⟨?_, ?_⟩
  · rcases h1 with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · simp only [Nat.zero_mod, decide_true]
    rw [bit_true (γ := γ) (by rcases h1 with h | h; exact Or.inl h; exact Or.inr h)]

/-- `U_2`: the vertex `2 m - 1`, with neighbours `2 m - 2` and `2 m` -/
theorem corner_U2 {γ δ : ℝ} {B : PolyA γ δ} {y : Bool} {t : List Bool} {m : ℕ} (H : RedOK B y t m) :
    CornerOK B m y t (2 * m - 1) (2 * m - 2) (2 * m) := by
  have hm := H.hm
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have h2 := (frame_data H).2.1 j rfl
  have e0 : newV B (j + 1) (2 * (j + 1) - 1) = zW (B.P.v 0) (uB B γ) (‖eB B‖ / ((j + 1 : ℕ) : ℝ)) γ (j + 1) := by
    have := newV_zig_odd B (m := j + 1) (j := j) (by omega)
    rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega]; exact this
  have e1 : newV B (j + 1) (2 * (j + 1) - 2) = zX (B.P.v 0) (uB B γ) (‖eB B‖ / ((j + 1 : ℕ) : ℝ)) γ j := by
    have := newV_zig_even B (m := j + 1) (j := j) (by omega)
    rw [show 2 * (j + 1) - 2 = 2 * j by omega]; exact this
  have e2 : newV B (j + 1) (2 * (j + 1)) = B.P.v (1 + 1) := by
    rw [newV_ge B (by omega), show 2 * (j + 1) + 2 - 2 * (j + 1) = 2 by omega, vN_two]
  rw [CornerOK, e0, e1, e2, blk_getq (j + 1) _ (by omega)]
  have hodd : (2 * (j + 1) - 1) % 2 = 1 := by omega
  refine ⟨?_, ?_⟩
  · rcases h2 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · rw [bit_false H.std h2]; simp [hodd]

end Erdos634.Draft.Wk50
