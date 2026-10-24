-- Draft/LaczFormalDCG19Ear7.lean -- STEP B2b (intersection lemma, real coordinates): if the edge [a,b] and the segment [x,y] (x.2 ≤ y.2) do not intersect, they are
--   strictly separated in the sense `SepE` of Ear6 (by line xy, by line ab, or by heights).  Together with Ear6: parity is constant along every boundary-free segment.
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19Ear6

open scoped Classical

namespace Erdos634.Draft.LaczFormal4E

def Inter (x y a b : ℝ × ℝ) : Prop :=
  ∃ t s : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧ x.1 + t * (y.1 - x.1) = a.1 + s * (b.1 - a.1) ∧ x.2 + t * (y.2 - x.2) = a.2 + s * (b.2 - a.2)

theorem frac01 (P Q : ℝ) (h : P * Q ≤ 0) (hne : P - Q ≠ 0) : 0 ≤ P / (P - Q) ∧ P / (P - Q) ≤ 1 := by
  rcases lt_or_gt_of_ne hne with hn | hp
  · have hP : P ≤ 0 := by by_contra hc; push Not at hc; nlinarith
    have hQ : 0 ≤ Q := by by_contra hc; push Not at hc; nlinarith
    exact ⟨div_nonneg_of_nonpos hP hn.le, (div_le_one_of_neg hn).mpr (by linarith)⟩
  · have hP : 0 ≤ P := by by_contra hc; push Not at hc; nlinarith
    have hQ : Q ≤ 0 := by by_contra hc; push Not at hc; nlinarith
    exact ⟨div_nonneg hP hp.le, (div_le_one hp).mpr (by linarith)⟩

theorem mul_nonpos_of_not_same (P Q : ℝ) (h1 : 0 < P → Q ≤ 0) (h2 : P < 0 → 0 ≤ Q) : P * Q ≤ 0 := by
  rcases lt_trichotomy P 0 with hp | hp | hp
  · exact mul_nonpos_of_nonpos_of_nonneg hp.le (h2 hp)
  · simp [hp]
  · exact mul_nonpos_of_nonneg_of_nonpos hp.le (h1 hp)

theorem sepE_of_not_inter (a b x y : ℝ × ℝ) (hxy : x.2 ≤ y.2) (h : ¬ Inter x y a b) : SepE a b x y := by
  by_contra hS
  apply h
  unfold SepE at hS
  push Not at hS
  obtain ⟨hA1, hA2, hX1, hX2, hD1, hD2⟩ := hS
  have hAB : ori x y a * ori x y b ≤ 0 := mul_nonpos_of_not_same _ _ hA1 hA2
  have hXY : ori a b x * ori a b y ≤ 0 := mul_nonpos_of_not_same _ _ hX1 hX2
  have hrel := ori_rel a b x y
  by_cases hne : ori a b x - ori a b y = 0
  · have hXe : ori a b x = ori a b y := by linarith
    have hX0 : ori a b x = 0 := by rw [hXe] at hXY ⊢; exact mul_self_eq_zero.mp (le_antisymm hXY (mul_self_nonneg _))
    have hY0 : ori a b y = 0 := by rw [← hXe]; exact hX0
    have hAe : ori x y a = ori x y b := by linarith
    have hA0 : ori x y a = 0 := by rw [hAe] at hAB ⊢; exact mul_self_eq_zero.mp (le_antisymm hAB (mul_self_nonneg _))
    have hB0 : ori x y b = 0 := by rw [← hAe]; exact hA0
    unfold ori at hX0 hY0 hA0 hB0
    by_cases hm : a.2 ≤ x.2 ∨ b.2 ≤ x.2
    · -- the point x lies on the edge
      have hPQ : (x.2 - a.2) * (x.2 - b.2) ≤ 0 := by
        rcases hm with hm | hm
        · have := hD1 hm; nlinarith
        · have : x.2 < a.2 := by by_contra hc; push Not at hc; have := hD1 hc; linarith
          nlinarith
      have hne2 : (x.2 - a.2) - (x.2 - b.2) ≠ 0 := by
        intro h0
        have hb : b.2 = a.2 := by linarith
        rcases hm with hm | hm
        · have := hD1 hm; linarith
        · have : x.2 < a.2 := by by_contra hc; push Not at hc; have := hD1 hc; linarith
          linarith
      obtain ⟨s1, s2⟩ := frac01 _ _ hPQ hne2
      have hba : b.2 - a.2 ≠ 0 := by intro h0; apply hne2; linarith
      refine ⟨0, (x.2 - a.2) / ((x.2 - a.2) - (x.2 - b.2)), le_rfl, zero_le_one, s1, s2, ?_, ?_⟩
      · have e : (x.2 - a.2) - (x.2 - b.2) = b.2 - a.2 := by ring
        rw [e]; field_simp; linarith
      · have e : (x.2 - a.2) - (x.2 - b.2) = b.2 - a.2 := by ring
        rw [e]; field_simp; ring
    · push Not at hm
      obtain ⟨hma, hmb⟩ := hm
      -- both endpoints are strictly above x; the lower one lies in the segment
      have key : ∀ c : ℝ × ℝ, x.2 < c.2 → c.2 ≤ y.2 → ((y.1 - x.1) * (c.2 - x.2) - (y.2 - x.2) * (c.1 - x.1) = 0) →
          ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x.1 + t * (y.1 - x.1) = c.1 ∧ x.2 + t * (y.2 - x.2) = c.2 := by
        intro c h1 h2 h3
        have hp : 0 < y.2 - x.2 := by linarith
        refine ⟨(c.2 - x.2) / (y.2 - x.2), div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith), ?_, ?_⟩
        · field_simp; linarith
        · field_simp; ring
      by_cases hab : a.2 ≤ b.2
      · have hay : a.2 ≤ y.2 := by
          by_contra hc; push Not at hc; have := hD2 hc; linarith
        obtain ⟨t, t1, t2, e1, e2⟩ := key a hma hay hA0
        exact ⟨t, 0, t1, t2, le_rfl, zero_le_one, by simpa using e1, by simpa using e2⟩
      · push Not at hab
        have hby : b.2 ≤ y.2 := by
          by_contra hc; push Not at hc; have := hD2 (by linarith); linarith
        obtain ⟨t, t1, t2, e1, e2⟩ := key b hmb hby hB0
        exact ⟨t, 1, t1, t2, zero_le_one, le_rfl, by linarith, by linarith⟩
  · have hne' : ori x y a - ori x y b ≠ 0 := by intro h0; apply hne; linarith
    obtain ⟨t1, t2⟩ := frac01 _ _ hXY hne
    obtain ⟨s1, s2⟩ := frac01 _ _ hAB hne'
    refine ⟨ori a b x / (ori a b x - ori a b y), ori x y a / (ori x y a - ori x y b), t1, t2, s1, s2, ?_, ?_⟩
    · unfold ori at hne hne' ⊢
      field_simp
      ring
    · unfold ori at hne hne' ⊢
      field_simp
      ring

end Erdos634.Draft.LaczFormal4E

#print axioms Erdos634.Draft.LaczFormal4E.sepE_of_not_inter
