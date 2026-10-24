import Erdos634.Draft.BeesonL72C

/-!
# Beeson 1206.1974 v7, Lemma 7.2: `sector_side` (a fan sector does not cross the line of two opposite spokes)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2), Laczkovich (DCG 48 (2012)), Beeson-Rosu, Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

If the fan has end rays `q y1` positively parallel to `u` and `q y2` positively parallel to `-u` (the two opposite spokes `PQ`, `-PQ` of the half-fan of
`half_fan`; the start ray `p s` of the half-fan is the end ray of the preceding sector), then no sector `x` has points `z1`, `z2` of its open cone on the
two strict sides of the line `R u`: every sector lies in one open half-plane of that line.  Proof: a positive combination `w` of `z1`, `z2` lies on the line
and in the open cone, so `u` or `-u`, hence `q y1` or `q y2`, lies in the open cone of `x`, contradicting `no_straddle`.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonL72

theorem inInt_scale {p q z : V2} (h : inInt p q z) {l : ℝ} (hl : 0 < l) : inInt p q (l * z.1, l * z.2) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · unfold crs at *; nlinarith
  · unfold crs at *; nlinarith

theorem sector_side {ι : Type*} {p q : ι → V2} (hok : ∀ s, SecOK (p s) (q s))
    (hdis : ∀ s t, s ≠ t → ∀ z, ¬ (inInt (p s) (q s) z ∧ inInt (p t) (q t) z))
    {u : V2} {y1 y2 : ι} (h1 : Par (q y1) u) (h2 : Par (q y2) (-u.1, -u.2)) (x : ι) {z1 z2 : V2}
    (hz1 : inInt (p x) (q x) z1) (hz2 : inInt (p x) (q x) z2) (ha : 0 < crs u z1) (hb : crs u z2 < 0) : False := by
  have hns : ∀ y, ¬ inInt (p x) (q x) (q y) := by
    intro y
    by_cases hxy : x = y
    · subst hxy; rintro ⟨-, h⟩; unfold crs at h; nlinarith
    · exact no_straddle hok hdis x y hxy
  set w : V2 := ((-crs u z2) * z1.1 + crs u z1 * z2.1, (-crs u z2) * z1.2 + crs u z1 * z2.2) with hw
  have hwint : inInt (p x) (q x) w := by
    have f1 : crs (p x) w = (-crs u z2) * crs (p x) z1 + crs u z1 * crs (p x) z2 := by
      simp only [hw]; unfold crs; ring
    have f2 : crs w (q x) = (-crs u z2) * crs z1 (q x) + crs u z1 * crs z2 (q x) := by
      simp only [hw]; unfold crs; ring
    refine ⟨?_, ?_⟩
    · rw [f1]; exact add_pos (mul_pos (neg_pos.mpr hb) hz1.1) (mul_pos ha hz2.1)
    · rw [f2]; exact add_pos (mul_pos (neg_pos.mpr hb) hz1.2) (mul_pos ha hz2.2)
  have hcw : crs u w = 0 := by unfold crs at *; simp only [hw]; ring
  have hu : 0 < nsq u := nsq_pos h1.ne_right
  -- w = mu * u
  set mu : ℝ := dt w u / nsq u with hmu
  have hwmu : w = (mu * u.1, mu * u.2) := by
    have hc0 := hcw
    unfold crs at hc0
    have e1 : w.1 * nsq u = dt w u * u.1 := by unfold nsq dt; linear_combination (-u.2) * hc0
    have e2 : w.2 * nsq u = dt w u * u.2 := by unfold nsq dt; linear_combination (u.1) * hc0
    refine Prod.ext ?_ ?_
    · show w.1 = mu * u.1
      calc w.1 = dt w u * u.1 / nsq u := (eq_div_iff hu.ne').mpr e1
        _ = mu * u.1 := by rw [hmu]; ring
    · show w.2 = mu * u.2
      calc w.2 = dt w u * u.2 / nsq u := (eq_div_iff hu.ne').mpr e2
        _ = mu * u.2 := by rw [hmu]; ring
  obtain ⟨c1, hc1, hq1⟩ := h1.smul
  obtain ⟨c2, hc2, hq2⟩ := h2.smul
  rcases lt_trichotomy mu 0 with hm | hm | hm
  · -- w = mu u with mu < 0: q y2 = c2 (-u) = (c2 / (-mu)) w
    apply hns y2
    have := inInt_scale hwint (l := c2 / (-mu)) (by apply div_pos hc2; linarith)
    have e : (c2 / -mu * w.1, c2 / -mu * w.2) = q y2 := by
      rw [hq2, hwmu]; ext
      · show c2 / -mu * (mu * u.1) = c2 * -u.1; have : mu ≠ 0 := hm.ne; field_simp; try ring
      · show c2 / -mu * (mu * u.2) = c2 * -u.2; have : mu ≠ 0 := hm.ne; field_simp; try ring
    rwa [e] at this
  · have : crs (p x) w = 0 := by rw [hwmu, hm]; unfold crs; ring
    exact absurd hwint.1 (by rw [this]; exact lt_irrefl _)
  · apply hns y1
    have := inInt_scale hwint (l := c1 / mu) (div_pos hc1 hm)
    have e : (c1 / mu * w.1, c1 / mu * w.2) = q y1 := by
      rw [hq1, hwmu]; ext
      · show c1 / mu * (mu * u.1) = c1 * u.1; have : mu ≠ 0 := hm.ne'; field_simp; try ring
      · show c1 / mu * (mu * u.2) = c1 * u.2; have : mu ≠ 0 := hm.ne'; field_simp; try ring
    rwa [e] at this

end Erdos634.Draft.BeesonL72

#print axioms Erdos634.Draft.BeesonL72.sector_side
