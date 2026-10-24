import Erdos634.Draft.LaczFormal1990F3
import Erdos634.Draft.LaczFormal1990A

/-!
# Laczkovich 1990, Lemma 3 geometry (blocker B1), part F5: one tile seen from the abscissa `x1`

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (Combinatorica 10 (1990), Lemma 3; DCG 48 (2012), Lemma 3.9).

For a tile with sorted vertex abscissas `p0 ≤ p1 ≤ p2` and a fixed `x1`, whose vertex abscissas avoid `(a, x1) ∪ (x1, b)`:

* `tileLen_left`, `tileLen_right`: the section length is `u + σ (x - x1)` on `(a, x1)` (resp. `(x1, b)`), with `(u, σ)` given by
  `leftData` (resp. `rightData`);
* `classify`: the jump `dU = uL - uR` and the slope drop `dS = σL - σR` are, according to the position of the vertices relative
  to `x1`: `0, 0` (no vertex at `x1`); `0, > 0` (a kink: `p0 < p1 = x1 < p2`); `h, > 0` (vertical side on the right, `p1 = p2 = x1`);
  `-h, > 0` (vertical side on the left, `p0 = p1 = x1`); `0, < 0` (an extreme vertex at `x1` without vertical side);
* `SlopeIn` and `kink_data`, `ev_data`, `sv_data`: the coefficients `t, s` of Lemma 3, in `F`.
-/

namespace Erdos634.Laczkovich.L1990F5

open Erdos634.Geometry Erdos634.Laczkovich.L1990F1 Erdos634.Laczkovich.L1990F2 Erdos634.Laczkovich.L1990F3
open Erdos634.Laczkovich.L1990A (abs_mem')

/-- height of the tent. -/
noncomputable def hT (T : Tri) : ℝ := |DT T| / (px T 2 - px T 0)

theorem p0_lt_p2 (T : Tri) (h01 : px T 0 ≤ px T 1) (h12 : px T 1 ≤ px T 2) : px T 0 < px T 2 := by
  by_contra h
  have h02 : px T 0 = px T 2 := le_antisymm (h01.trans h12) (not_lt.1 h)
  have e1 : px T 1 = px T 0 := le_antisymm (h02 ▸ h12) h01
  apply DT_ne_zero T
  unfold DT Dd
  rw [e1, ← h02]; ring

theorem hT_pos (T : Tri) (h01 : px T 0 ≤ px T 1) (h12 : px T 1 ≤ px T 2) : 0 < hT T := by
  unfold hT
  have := p0_lt_p2 T h01 h12
  have := abs_pos.2 (DT_ne_zero T)
  positivity

/-- value and slope of the section length just left of `x1`. -/
noncomputable def leftData (T : Tri) (x1 : ℝ) : ℝ × ℝ :=
  if px T 0 < x1 ∧ x1 ≤ px T 2 then
    (if px T 1 < x1 then (hT T * (px T 2 - x1) / (px T 2 - px T 1), -(hT T) / (px T 2 - px T 1))
     else (hT T * (x1 - px T 0) / (px T 1 - px T 0), hT T / (px T 1 - px T 0)))
  else (0, 0)

/-- value and slope of the section length just right of `x1`. -/
noncomputable def rightData (T : Tri) (x1 : ℝ) : ℝ × ℝ :=
  if px T 0 ≤ x1 ∧ x1 < px T 2 then
    (if px T 1 ≤ x1 then (hT T * (px T 2 - x1) / (px T 2 - px T 1), -(hT T) / (px T 2 - px T 1))
     else (hT T * (x1 - px T 0) / (px T 1 - px T 0), hT T / (px T 1 - px T 0)))
  else (0, 0)

theorem dich_left {a x x1 p : ℝ} (h : p ≤ a ∨ x1 ≤ p) (hax : a < x) (hx : x < x1) :
    (p < x ↔ p < x1) ∧ (x < p ↔ x1 ≤ p) := by
  rcases h with h | h
  · refine ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
  · refine ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => h, fun _ => by linarith⟩⟩

theorem dich_right {x1 b x p : ℝ} (h : p ≤ x1 ∨ b ≤ p) (hx1 : x1 < x) (hxb : x < b) :
    (p < x ↔ p ≤ x1) ∧ (x < p ↔ x1 < p) := by
  rcases h with h | h
  · refine ⟨⟨fun _ => h, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩
  · refine ⟨⟨fun _ => by linarith, fun _ => by linarith⟩, ⟨fun _ => by linarith, fun _ => by linarith⟩⟩

theorem tileLen_left (T : Tri) (h01 : px T 0 ≤ px T 1) (h12 : px T 1 ≤ px T 2) {a x1 x : ℝ}
    (hd : ∀ k, px T k ≤ a ∨ x1 ≤ px T k) (hax : a < x) (hx : x < x1) :
    tileLen T x = (leftData T x1).1 + (leftData T x1).2 * (x - x1) := by
  have d0 := dich_left (hd 0) hax hx
  have d1 := dich_left (hd 1) hax hx
  have d2 := dich_left (hd 2) hax hx
  have hpos := hT_pos T h01 h12
  have hp02 : px T 2 - px T 0 ≠ 0 := (sub_pos.2 (p0_lt_p2 T h01 h12)).ne'
  unfold tileLen leftData tent hT
  simp only [d0.1, d2.2, d1.2]
  by_cases hA : px T 0 < x1 ∧ x1 ≤ px T 2
  · rw [if_pos hA, if_pos hA]
    by_cases hB : px T 1 < x1
    · have hB' : ¬ x1 ≤ px T 1 := not_le.2 hB
      rw [if_neg hB', if_pos hB]
      have : px T 2 - px T 1 ≠ 0 := by linarith [hA.2]
      simp only
      field_simp
      ring
    · have hB' : x1 ≤ px T 1 := not_lt.1 hB
      rw [if_pos hB', if_neg hB]
      have : px T 1 - px T 0 ≠ 0 := by linarith [hA.1]
      simp only
      field_simp
      ring
  · rw [if_neg hA, if_neg hA]
    simp

theorem tileLen_right (T : Tri) (h01 : px T 0 ≤ px T 1) (h12 : px T 1 ≤ px T 2) {b x1 x : ℝ}
    (hd : ∀ k, px T k ≤ x1 ∨ b ≤ px T k) (hx1 : x1 < x) (hxb : x < b) :
    tileLen T x = (rightData T x1).1 + (rightData T x1).2 * (x - x1) := by
  have d0 := dich_right (hd 0) hx1 hxb
  have d1 := dich_right (hd 1) hx1 hxb
  have d2 := dich_right (hd 2) hx1 hxb
  have hpos := hT_pos T h01 h12
  have hp02 : px T 2 - px T 0 ≠ 0 := (sub_pos.2 (p0_lt_p2 T h01 h12)).ne'
  unfold tileLen rightData tent hT
  simp only [d0.1, d2.2, d1.2]
  by_cases hA : px T 0 ≤ x1 ∧ x1 < px T 2
  · rw [if_pos hA, if_pos hA]
    by_cases hB : px T 1 ≤ x1
    · have hB' : ¬ x1 < px T 1 := not_lt.2 hB
      rw [if_neg hB', if_pos hB]
      have : px T 2 - px T 1 ≠ 0 := by linarith [hA.2]
      simp only
      field_simp
      ring
    · have hB' : x1 < px T 1 := not_le.1 hB
      rw [if_pos hB', if_neg hB]
      have : px T 1 - px T 0 ≠ 0 := by linarith [hA.1]
      simp only
      field_simp
      ring
  · rw [if_neg hA, if_neg hA]
    simp

/-- jump of the left/right limits. -/
noncomputable def dU (T : Tri) (x1 : ℝ) : ℝ := (leftData T x1).1 - (rightData T x1).1
/-- drop of the slope. -/
noncomputable def dS (T : Tri) (x1 : ℝ) : ℝ := (leftData T x1).2 - (rightData T x1).2

/-- **Classification of a tile at `x1`.** -/
theorem classify_zero (T : Tri) (h01 : px T 0 ≤ px T 1) (h12 : px T 1 ≤ px T 2) (x1 : ℝ)
    (hz : ∀ k, px T k ≠ x1) : dU T x1 = 0 ∧ dS T x1 = 0 := by
  have hpos := hT_pos T h01 h12
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  unfold dU dS leftData rightData
  rcases lt_or_gt_of_ne h0 with a0 | a0
  · rcases lt_or_gt_of_ne h2 with a2 | a2
    · -- p2 < x1
      have c1 : ¬ (px T 0 < x1 ∧ x1 ≤ px T 2) := fun h => by linarith [h.2]
      have c2 : ¬ (px T 0 ≤ x1 ∧ x1 < px T 2) := fun h => by linarith [h.2]
      rw [if_neg c1, if_neg c2]; simp
    · -- p0 < x1 < p2
      have c1 : (px T 0 < x1 ∧ x1 ≤ px T 2) := ⟨a0, a2.le⟩
      have c2 : (px T 0 ≤ x1 ∧ x1 < px T 2) := ⟨a0.le, a2⟩
      rw [if_pos c1, if_pos c2]
      rcases lt_or_gt_of_ne h1 with a1 | a1
      · rw [if_pos a1, if_pos a1.le]; simp
      · rw [if_neg (not_lt.2 a1.le), if_neg (not_le.2 a1)]; simp
  · -- p0 > x1
    have c1 : ¬ (px T 0 < x1 ∧ x1 ≤ px T 2) := fun h => by linarith [h.1]
    have c2 : ¬ (px T 0 ≤ x1 ∧ x1 < px T 2) := fun h => by linarith [h.1]
    rw [if_neg c1, if_neg c2]; simp

theorem classify_kink (T : Tri) (h01 : px T 0 ≤ px T 1) (h12 : px T 1 ≤ px T 2) (x1 : ℝ)
    (a0 : px T 0 < x1) (a1 : px T 1 = x1) (a2 : x1 < px T 2) : dU T x1 = 0 ∧ 0 < dS T x1 := by
  have hpos := hT_pos T h01 h12
  have c1 : (px T 0 < x1 ∧ x1 ≤ px T 2) := ⟨a0, a2.le⟩
  have c2 : (px T 0 ≤ x1 ∧ x1 < px T 2) := ⟨a0.le, a2⟩
  unfold dU dS leftData rightData
  rw [if_pos c1, if_pos c2, if_neg (by rw [a1]; exact lt_irrefl _), if_pos a1.le, a1]
  have e1 : x1 - px T 0 ≠ 0 := by linarith
  have e2 : px T 2 - x1 ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · simp only; field_simp; ring
  · simp only
    have : 0 < hT T / (x1 - px T 0) + hT T / (px T 2 - x1) := by
      have := sub_pos.2 a0; have := sub_pos.2 a2; positivity
    have eq : hT T / (x1 - px T 0) - -hT T / (px T 2 - x1) = hT T / (x1 - px T 0) + hT T / (px T 2 - x1) := by
      ring
    rw [eq]; exact this

theorem classify_ev (T : Tri) (h01 : px T 0 ≤ px T 1) (h12 : px T 1 ≤ px T 2) (x1 : ℝ)
    (a0 : px T 0 < x1) (a1 : px T 1 = x1) (a2 : px T 2 = x1) : dU T x1 = hT T ∧ 0 < dS T x1 := by
  have hpos := hT_pos T h01 h12
  have c1 : (px T 0 < x1 ∧ x1 ≤ px T 2) := ⟨a0, a2.ge⟩
  have c2 : ¬ (px T 0 ≤ x1 ∧ x1 < px T 2) := fun h => by linarith [h.2]
  unfold dU dS leftData rightData
  rw [if_pos c1, if_neg c2, if_neg (by rw [a1]; exact lt_irrefl _), a1]
  have e1 : x1 - px T 0 ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · simp only; field_simp; ring
  · simp only
    have := sub_pos.2 a0
    have : 0 < hT T / (x1 - px T 0) := by positivity
    linarith

theorem classify_sv (T : Tri) (h01 : px T 0 ≤ px T 1) (h12 : px T 1 ≤ px T 2) (x1 : ℝ)
    (a0 : px T 0 = x1) (a1 : px T 1 = x1) (a2 : x1 < px T 2) : dU T x1 = -hT T ∧ 0 < dS T x1 := by
  have hpos := hT_pos T h01 h12
  have c1 : ¬ (px T 0 < x1 ∧ x1 ≤ px T 2) := fun h => by linarith [h.1]
  have c2 : (px T 0 ≤ x1 ∧ x1 < px T 2) := ⟨a0.le, a2⟩
  unfold dU dS leftData rightData
  rw [if_neg c1, if_pos c2, if_pos a1.le, a1]
  have e2 : px T 2 - x1 ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · simp only; field_simp; ring
  · simp only
    have := sub_pos.2 a2
    have : 0 < hT T / (px T 2 - x1) := by positivity
    have eq : (0:ℝ) - -hT T / (px T 2 - x1) = hT T / (px T 2 - x1) := by ring
    simp only [zero_sub, neg_neg, neg_div]
    linarith

theorem classify_neg (T : Tri) (h01 : px T 0 ≤ px T 1) (h12 : px T 1 ≤ px T 2) (x1 : ℝ)
    (hne : px T 1 ≠ x1) (hex : ∃ k, px T k = x1) : dU T x1 = 0 ∧ dS T x1 < 0 := by
  have hpos := hT_pos T h01 h12
  have hp02 := p0_lt_p2 T h01 h12
  rcases hex with ⟨k, hk⟩
  have hcases : px T 0 = x1 ∨ px T 2 = x1 := by
    fin_cases k
    · exact Or.inl hk
    · exact absurd hk hne
    · exact Or.inr hk
  rcases hcases with a0 | a2
  · -- p0 = x1 < p1
    have a1 : x1 < px T 1 := lt_of_le_of_ne (a0 ▸ h01) (Ne.symm hne)
    have c1 : ¬ (px T 0 < x1 ∧ x1 ≤ px T 2) := fun h => by linarith [h.1]
    have c2 : (px T 0 ≤ x1 ∧ x1 < px T 2) := ⟨a0.le, by linarith⟩
    unfold dU dS leftData rightData
    rw [if_neg c1, if_pos c2, if_neg (not_le.2 a1), a0]
    have e1 : px T 1 - x1 ≠ 0 := by linarith
    refine ⟨?_, ?_⟩
    · simp only; field_simp; ring
    · simp only
      have := sub_pos.2 a1
      have : 0 < hT T / (px T 1 - x1) := by positivity
      linarith
  · -- p1 < p2 = x1
    have a1 : px T 1 < x1 := lt_of_le_of_ne (a2 ▸ h12) hne
    have a0 : px T 0 < x1 := by linarith [h01]
    have c1 : (px T 0 < x1 ∧ x1 ≤ px T 2) := ⟨a0, a2.ge⟩
    have c2 : ¬ (px T 0 ≤ x1 ∧ x1 < px T 2) := fun h => by linarith [h.2]
    unfold dU dS leftData rightData
    rw [if_pos c1, if_neg c2, if_pos a1, a2]
    have e1 : x1 - px T 1 ≠ 0 := by linarith
    refine ⟨?_, ?_⟩
    · simp only; field_simp; ring
    · simp only
      have := sub_pos.2 a1
      have : 0 < hT T / (x1 - px T 1) := by positivity
      have eq : -hT T / (x1 - px T 1) - 0 = -(hT T / (x1 - px T 1)) := by ring
      simp only [sub_zero, neg_div]
      linarith

/-! ### The coefficients in `F` -/

/-- the slopes of all non-vertical sides of `T` lie in `F`. -/
def SlopeIn (F : Subfield ℝ) (T : Tri) : Prop :=
  ∀ j k, px T j ≠ px T k → (py T j - py T k) / (px T j - px T k) ∈ F

theorem kink_data (F : Subfield ℝ) (T : Tri) (hF : SlopeIn F T) (h01 : px T 0 < px T 1) (h12 : px T 1 < px T 2) :
    ∃ t s : ℝ, t ∈ F ∧ s ∈ F ∧ 0 < t ∧ 0 < s ∧ t * (px T 1 - px T 0) = s * (px T 2 - px T 1) := by
  refine Erdos634.Laczkovich.L1990A.lemma3_case_i F (yb := px T 0) (wb := py T 0) (x := px T 1) (v := py T 1)
    (zc := px T 2) (wc := py T 2) h01 h12 ?_ ?_ ?_ ?_
  · intro h
    apply DT_ne_zero T
    have e2 : px T 2 - px T 0 ≠ 0 := by linarith
    have hh : (py T 1 - py T 0) * (px T 2 - px T 0) = (py T 2 - py T 0) * (px T 1 - px T 0) := by
      rw [show py T 1 - py T 0 = (py T 2 - py T 0) / (px T 2 - px T 0) * (px T 1 - px T 0) by linarith [h]]
      field_simp
    unfold DT Dd
    linarith [hh]
  · exact hF 1 0 (by linarith)
  · exact hF 2 1 (by linarith)
  · exact hF 2 0 (by linarith)

theorem ev_data (F : Subfield ℝ) (T : Tri) (hF : SlopeIn F T) {x1 : ℝ} (h01 : px T 0 < x1) (a1 : px T 1 = x1)
    (a2 : px T 2 = x1) : ∃ t : ℝ, t ∈ F ∧ 0 < t ∧ hT T = t * (x1 - px T 0) := by
  have m1 := hF 1 0 (by linarith)
  have m2 := hF 2 0 (by linarith)
  have hne : py T 1 ≠ py T 2 := by
    intro h
    apply DT_ne_zero T
    unfold DT Dd
    rw [a1, a2, h]; ring
  refine ⟨|(py T 1 - py T 0) / (px T 1 - px T 0) - (py T 2 - py T 0) / (px T 2 - px T 0)|, ?_, ?_, ?_⟩
  · exact abs_mem' F (F.sub_mem m1 m2)
  · rw [a1, a2]
    have : (py T 1 - py T 0) / (x1 - px T 0) - (py T 2 - py T 0) / (x1 - px T 0) =
        (py T 1 - py T 2) / (x1 - px T 0) := by ring
    rw [this]
    exact abs_pos.2 (div_ne_zero (sub_ne_zero.2 hne) (by linarith))
  · unfold hT DT Dd
    rw [a1, a2]
    have hx : 0 < x1 - px T 0 := by linarith
    have e : (x1 - px T 0) * (py T 2 - py T 0) - (x1 - px T 0) * (py T 1 - py T 0) =
        (x1 - px T 0) * (py T 2 - py T 1) := by ring
    have e2 : (py T 1 - py T 0) / (x1 - px T 0) - (py T 2 - py T 0) / (x1 - px T 0) =
        (py T 1 - py T 2) / (x1 - px T 0) := by ring
    rw [e, e2, abs_mul, abs_div, abs_of_pos hx, abs_sub_comm (py T 2)]
    field_simp

theorem sv_data (F : Subfield ℝ) (T : Tri) (hF : SlopeIn F T) {x1 : ℝ} (a0 : px T 0 = x1) (a1 : px T 1 = x1)
    (h12 : x1 < px T 2) : ∃ s : ℝ, s ∈ F ∧ 0 < s ∧ hT T = s * (px T 2 - x1) := by
  have m1 := hF 2 0 (by linarith)
  have m2 := hF 2 1 (by linarith)
  have hne : py T 0 ≠ py T 1 := by
    intro h
    apply DT_ne_zero T
    unfold DT Dd
    rw [a0, a1, h]; ring
  refine ⟨|(py T 2 - py T 0) / (px T 2 - px T 0) - (py T 2 - py T 1) / (px T 2 - px T 1)|, ?_, ?_, ?_⟩
  · exact abs_mem' F (F.sub_mem m1 m2)
  · rw [a0, a1]
    have : (py T 2 - py T 0) / (px T 2 - x1) - (py T 2 - py T 1) / (px T 2 - x1) =
        (py T 1 - py T 0) / (px T 2 - x1) := by ring
    rw [this]
    exact abs_pos.2 (div_ne_zero (sub_ne_zero.2 hne.symm) (by linarith))
  · unfold hT DT Dd
    rw [a0, a1]
    have hx : 0 < px T 2 - x1 := by linarith
    have e : (x1 - x1) * (py T 2 - py T 0) - (px T 2 - x1) * (py T 1 - py T 0) =
        -((px T 2 - x1) * (py T 1 - py T 0)) := by ring
    have e2 : (py T 2 - py T 0) / (px T 2 - x1) - (py T 2 - py T 1) / (px T 2 - x1) =
        (py T 1 - py T 0) / (px T 2 - x1) := by ring
    rw [e, e2, abs_neg, abs_mul, abs_div, abs_of_pos hx]
    field_simp

end Erdos634.Laczkovich.L1990F5
