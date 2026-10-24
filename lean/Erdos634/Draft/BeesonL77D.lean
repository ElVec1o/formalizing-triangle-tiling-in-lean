import Erdos634.Draft.BeesonL77C

/-!
# Beeson 1206.1974 v7, Lemma 7.2 (i): `straddle_dichotomy`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2 (i) and Def. 6.1 (iv)), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

For a segment `[X, Y]` and an edge `[P1, P2]` on the same line: the edges meet in at most one point, or the edge lies in `[X, Y]`, or `X` or `Y` lies in the OPEN interior of the edge.
This is the `hNS` hypothesis of `interior_segment_walk` for a chain edge, or else the strengthened (iv) (`PivStrong`) at an endpoint of the wall.
-/

open Erdos634.Geometry

namespace Erdos634.Draft.BeesonL77

theorem straddle_dichotomy {X Y P1 P2 : Plane} (hXY : X ≠ Y) (h1 : cross (Y - X) (P1 - X) = 0)
    (h2 : cross (Y - X) (P2 - X) = 0) (hne : P1 ≠ P2) :
    (segment ℝ P1 P2 ∩ segment ℝ X Y).Subsingleton ∨ segment ℝ P1 P2 ⊆ segment ℝ X Y ∨
      X ∈ openSegment ℝ P1 P2 ∨ Y ∈ openSegment ℝ P1 P2 := by
  set v : Plane := Y - X with hv
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hXY.symm
  set s1 := sP v X P1 with hs1
  set s2 := sP v X P2 with hs2
  have hP1 : P1 = X + s1 • v := pt_eq hv0 h1
  have hP2 : P2 = X + s2 • v := pt_eq hv0 h2
  have hs12 : s1 ≠ s2 := by
    intro h; apply hne; rw [hP1, hP2, h]
  have hsmul : ∀ a b : ℝ, X + a • v = X + b • v → a = b := by
    intro a b h
    have : (a - b) • v = 0 := by
      have := congrArg (fun w => w - X) h
      simp only [add_sub_cancel_left] at this
      rw [sub_smul, this, sub_self]
    rcases smul_eq_zero.mp this with h0 | h0
    · linarith
    · exact absurd h0 hv0
  -- points of the segment P1 P2
  have hE : ∀ z ∈ segment ℝ P1 P2, ∃ s, min s1 s2 ≤ s ∧ s ≤ max s1 s2 ∧ z = X + s • v := by
    intro z hz
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    refine ⟨a * s1 + b * s2, ?_, ?_, ?_⟩
    · have e : a * min s1 s2 + b * min s1 s2 = min s1 s2 := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_nonneg ha (sub_nonneg.2 (min_le_left s1 s2)), mul_nonneg hb (sub_nonneg.2 (min_le_right s1 s2))]
    · have e : a * max s1 s2 + b * max s1 s2 = max s1 s2 := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_nonneg ha (sub_nonneg.2 (le_max_left s1 s2)), mul_nonneg hb (sub_nonneg.2 (le_max_right s1 s2))]
    · rw [hP1, hP2]
      have : a • (X + s1 • v) + b • (X + s2 • v) = (a + b) • X + (a * s1 + b * s2) • v := by module
      rw [this, hab, one_smul]
  have hS : ∀ z ∈ segment ℝ X Y, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = X + t • v := by
    intro z hz
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    refine ⟨b, hb, by linarith, ?_⟩
    rw [hv]
    have ha' : a = 1 - b := by linarith
    rw [ha']; module
  have hSmem : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → X + t • v ∈ segment ℝ X Y := by
    intro t ht0 ht1
    refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
    rw [hv]; module
  have hopen : ∀ a b t : ℝ, 0 < a → 0 < b → a + b = 1 → a * s1 + b * s2 = t → X + t • v ∈ openSegment ℝ P1 P2 := by
    intro a b t ha hb hab ht
    refine ⟨a, b, ha, hb, hab, ?_⟩
    rw [hP1, hP2]
    have : a • (X + s1 • v) + b • (X + s2 • v) = (a + b) • X + (a * s1 + b * s2) • v := by module
    rw [this, hab, ht, one_smul]
  rcases interval_tri s1 s2 with hh | hh | hh | hh | hh
  · left
    intro z hz w hw
    obtain ⟨s, hsl, hsh, hzs⟩ := hE z hz.1
    obtain ⟨t, ht0, ht1, hzt⟩ := hS z hz.2
    obtain ⟨s', hsl', hsh', hws⟩ := hE w hw.1
    obtain ⟨t', ht0', ht1', hwt⟩ := hS w hw.2
    have e1 := hsmul _ _ (hzs.symm.trans hzt)
    have e2 := hsmul _ _ (hws.symm.trans hwt)
    have h3 : s = 0 := by linarith
    have h4 : s' = 0 := by linarith
    rw [hzs, hws, h3, h4]
  · left
    intro z hz w hw
    obtain ⟨s, hsl, hsh, hzs⟩ := hE z hz.1
    obtain ⟨t, ht0, ht1, hzt⟩ := hS z hz.2
    obtain ⟨s', hsl', hsh', hws⟩ := hE w hw.1
    obtain ⟨t', ht0', ht1', hwt⟩ := hS w hw.2
    have e1 := hsmul _ _ (hzs.symm.trans hzt)
    have e2 := hsmul _ _ (hws.symm.trans hwt)
    have h3 : s = 1 := by linarith
    have h4 : s' = 1 := by linarith
    rw [hzs, hws, h3, h4]
  · right; left
    intro z hz
    obtain ⟨s, hsl, hsh, rfl⟩ := hE z hz
    exact hSmem s (by linarith [hh.1]) (by linarith [hh.2])
  · right; right; left
    have : X = X + (0 : ℝ) • v := by simp
    rw [this]
    rcases lt_or_gt_of_ne hs12 with hlt | hgt
    · have hm : min s1 s2 = s1 := min_eq_left hlt.le
      have hM : max s1 s2 = s2 := max_eq_right hlt.le
      rw [hm] at hh; rw [hM] at hh
      refine hopen (s2 / (s2 - s1)) (-s1 / (s2 - s1)) 0 (div_pos hh.2 (by linarith)) (div_pos (by linarith [hh.1]) (by linarith)) ?_ ?_
      · field_simp; ring
      · field_simp; ring
    · have hm : min s1 s2 = s2 := min_eq_right hgt.le
      have hM : max s1 s2 = s1 := max_eq_left hgt.le
      rw [hm] at hh; rw [hM] at hh
      refine hopen (s2 / (s2 - s1)) (-s1 / (s2 - s1)) 0 (div_pos_of_neg_of_neg hh.1 (by linarith)) (div_pos_of_neg_of_neg (by linarith [hh.2]) (by linarith)) ?_ ?_
      · field_simp; ring
      · field_simp; ring
  · right; right; right
    have : Y = X + (1 : ℝ) • v := by rw [hv]; simp
    rw [this]
    rcases lt_or_gt_of_ne hs12 with hlt | hgt
    · have hm : min s1 s2 = s1 := min_eq_left hlt.le
      have hM : max s1 s2 = s2 := max_eq_right hlt.le
      rw [hm] at hh; rw [hM] at hh
      refine hopen ((s2 - 1) / (s2 - s1)) ((1 - s1) / (s2 - s1)) 1 (div_pos (by linarith [hh.2]) (by linarith)) (div_pos (by linarith [hh.1]) (by linarith)) ?_ ?_
      · field_simp; ring
      · field_simp; ring
    · have hm : min s1 s2 = s2 := min_eq_right hgt.le
      have hM : max s1 s2 = s1 := max_eq_left hgt.le
      rw [hm] at hh; rw [hM] at hh
      refine hopen ((s2 - 1) / (s2 - s1)) ((1 - s1) / (s2 - s1)) 1 (div_pos_of_neg_of_neg (by linarith [hh.1]) (by linarith)) (div_pos_of_neg_of_neg (by linarith [hh.2]) (by linarith)) ?_ ?_
      · field_simp; ring
      · field_simp; ring

end Erdos634.Draft.BeesonL77

#print axioms Erdos634.Draft.BeesonL77.straddle_dichotomy
