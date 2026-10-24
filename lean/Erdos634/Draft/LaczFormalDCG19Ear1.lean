-- Draft/LaczFormalDCG19Ear1.lean -- STEP B1 of `thm4_simple_polygon` (Laczkovich DCG 19 (1998), Thm 4; Beeson-Zhang): the even-odd crossing parity of a
--   positively oriented triangle, in plain real coordinates (Mathlib only).  `tri_in`: strict interior (all three orientations > 0) => parity 1;
--   `tri_out`: some orientation < 0 => parity 0.  Points are `ℝ × ℝ`; `crossR` is the coordinate form of `crossc` of PolyG1.
-- NOTE, UNAUDITED.
import Mathlib

open scoped Classical

namespace Erdos634.Draft.LaczFormal4E

/-- orientation of `x` with respect to the directed edge `a → b`. -/
def ori (a b x : ℝ × ℝ) : ℝ := (b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1)

/-- Coordinate form of the half-open ray crossing (ray in direction `+e₁`, heights are `.2`). -/
noncomputable def crossR (a b x : ℝ × ℝ) : ZMod 2 :=
  if ((a.2 ≤ x.2) ≠ (b.2 ≤ x.2)) ∧ x.1 < a.1 + (x.2 - a.2) * (b.1 - a.1) / (b.2 - a.2) then 1 else 0

theorem crossR_val (a b x : ℝ × ℝ) :
    crossR a b x = if (a.2 ≤ x.2) = (b.2 ≤ x.2) then 0 else
      if a.2 ≤ x.2 then (if 0 < ori a b x then 1 else 0) else (if ori a b x < 0 then 1 else 0) := by
  unfold crossR ori
  by_cases h : (a.2 ≤ x.2) = (b.2 ≤ x.2)
  · have : ¬ ((a.2 ≤ x.2) ≠ (b.2 ≤ x.2)) := by simpa using h
    rw [if_pos h, if_neg (fun hh => this hh.1)]
  · have hne : (a.2 ≤ x.2) ≠ (b.2 ≤ x.2) := h
    rw [if_neg h]
    by_cases ha : a.2 ≤ x.2
    · have hb : x.2 < b.2 := by
        by_contra hb; exact h (by simp [ha, not_lt.mp hb])
      have hd : 0 < b.2 - a.2 := by linarith
      rw [if_pos ha]
      have key : (x.1 < a.1 + (x.2 - a.2) * (b.1 - a.1) / (b.2 - a.2)) ↔ 0 < (b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1) := by
        have e : x.1 - a.1 < (x.2 - a.2) * (b.1 - a.1) / (b.2 - a.2) ↔ (x.1 - a.1) * (b.2 - a.2) < (x.2 - a.2) * (b.1 - a.1) := lt_div_iff₀ hd
        constructor
        · intro h1; have := e.mp (by linarith); nlinarith
        · intro h1; have := e.mpr (by nlinarith); linarith
      by_cases hc : 0 < (b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1)
      · rw [if_pos ⟨hne, key.mpr hc⟩, if_pos hc]
      · rw [if_neg (fun hh => hc (key.mp hh.2)), if_neg hc]
    · have hb : b.2 ≤ x.2 := by by_contra hb; exact h (by simp [ha, hb])
      have ha' : x.2 < a.2 := not_le.mp ha
      have hd : b.2 - a.2 < 0 := by linarith
      rw [if_neg ha]
      have key : (x.1 < a.1 + (x.2 - a.2) * (b.1 - a.1) / (b.2 - a.2)) ↔ (b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1) < 0 := by
        have e : x.1 - a.1 < (x.2 - a.2) * (b.1 - a.1) / (b.2 - a.2) ↔ (x.2 - a.2) * (b.1 - a.1) < (x.1 - a.1) * (b.2 - a.2) := lt_div_iff_of_neg hd
        constructor
        · intro h1; have := e.mp (by linarith); nlinarith
        · intro h1; have := e.mpr (by nlinarith); linarith
      by_cases hc : (b.1 - a.1) * (x.2 - a.2) - (b.2 - a.2) * (x.1 - a.1) < 0
      · rw [if_pos ⟨hne, key.mpr hc⟩, if_pos hc]
      · rw [if_neg (fun hh => hc (key.mp hh.2)), if_neg hc]

/-- Barycentric identities. -/
theorem bary (u v w x : ℝ × ℝ) :
    ori u v x + ori v w x + ori w u x = ori u v w ∧
    ori v w x * (x.2 - u.2) + ori w u x * (x.2 - v.2) + ori u v x * (x.2 - w.2) = 0 := by
  unfold ori; constructor <;> ring

theorem tri_in (u v w x : ℝ × ℝ) (hA : 0 < ori u v w) (h1 : 0 < ori u v x) (h2 : 0 < ori v w x) (h3 : 0 < ori w u x) :
    crossR u v x + crossR v w x + crossR w u x = 1 := by
  obtain ⟨hs, hb⟩ := bary u v w x
  have hAe : ori u v w = (v.1 - u.1) * (w.2 - u.2) - (v.2 - u.2) * (w.1 - u.1) := rfl
  rw [crossR_val u v x, crossR_val v w x, crossR_val w u x]
  by_cases a : u.2 ≤ x.2 <;> by_cases b : v.2 ≤ x.2 <;> by_cases c : w.2 ≤ x.2 <;> simp only [a, b, c, if_true, if_false, h1, h2, h3, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr h3.le]
  all_goals (try simp)
  all_goals exfalso
  all_goals first
    | (have e1 : (x.2 - u.2) = 0 := by
         have := mul_nonneg h2.le (sub_nonneg.mpr a); have := mul_nonneg h3.le (sub_nonneg.mpr b); have := mul_nonneg h1.le (sub_nonneg.mpr c)
         by_contra hne
         have : 0 < ori v w x * (x.2 - u.2) := mul_pos h2 (lt_of_le_of_ne (sub_nonneg.mpr a) (Ne.symm hne))
         linarith
       have e2 : (x.2 - v.2) = 0 := by
         have := mul_nonneg h2.le (sub_nonneg.mpr a); have := mul_nonneg h3.le (sub_nonneg.mpr b); have := mul_nonneg h1.le (sub_nonneg.mpr c)
         by_contra hne
         have : 0 < ori w u x * (x.2 - v.2) := mul_pos h3 (lt_of_le_of_ne (sub_nonneg.mpr b) (Ne.symm hne))
         linarith
       have e3 : u.2 = w.2 := by
         have := mul_nonneg h2.le (sub_nonneg.mpr a); have := mul_nonneg h3.le (sub_nonneg.mpr b); have := mul_nonneg h1.le (sub_nonneg.mpr c)
         by_contra hne
         have : 0 < ori u v x * (x.2 - w.2) := mul_pos h1 (lt_of_le_of_ne (sub_nonneg.mpr c) (fun hh => hne (by linarith)))
         linarith
       rw [hAe] at hA
       have : v.2 = u.2 := by linarith
       rw [this, ← e3] at hA; nlinarith)
    | (have := mul_pos h2 (sub_pos.mpr (not_le.mp ‹¬u.2 ≤ x.2›)); have := mul_pos h3 (sub_pos.mpr (not_le.mp ‹¬v.2 ≤ x.2›)); have := mul_pos h1 (sub_pos.mpr (not_le.mp ‹¬w.2 ≤ x.2›))
       linarith [hb])

theorem tri_out (u v w x : ℝ × ℝ) (hA : 0 < ori u v w) (h : ori u v x < 0 ∨ ori v w x < 0 ∨ ori w u x < 0) :
    crossR u v x + crossR v w x + crossR w u x = 0 := by
  obtain ⟨hs, hb⟩ := bary u v w x
  rw [crossR_val u v x, crossR_val v w x, crossR_val w u x]
  rcases lt_trichotomy (ori u v x) 0 with h1 | h1 | h1 <;>
  rcases lt_trichotomy (ori v w x) 0 with h2 | h2 | h2 <;>
  rcases lt_trichotomy (ori w u x) 0 with h3 | h3 | h3 <;>
  (try (exfalso; rcases h with h | h | h <;> linarith)) <;>
  by_cases a : u.2 ≤ x.2 <;> by_cases b : v.2 ≤ x.2 <;> by_cases c : w.2 ≤ x.2 <;>
  simp only [a, b, c, if_true, if_false, h1, h2, h3, lt_irrefl, not_lt.mpr h1.le, not_lt.mpr h2.le, not_lt.mpr h3.le, h1.le, h2.le, h3.le] <;>
  (try simp) <;>
  (try decide) <;>
  (try (exfalso; (try simp only [not_le] at a b c); nlinarith [hb, hs, hA]))

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.crossR_val
#print axioms Erdos634.Draft.LaczFormal4E.tri_in
#print axioms Erdos634.Draft.LaczFormal4E.tri_out
