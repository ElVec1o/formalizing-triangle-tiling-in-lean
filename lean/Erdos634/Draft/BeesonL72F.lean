import Erdos634.Draft.BeesonL72D
import Erdos634.Draft.BeesonL72E

/-!
# Beeson 1206.1974 v7, Lemma 7.2: `pi_sector` (a tile with `V` in the open interior of an edge is a straight sector of the fan at `V`)

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2; remark after Def. 6.1), Laczkovich (DCG 48 (2012)), Beeson-Rosu, Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

`cone_dir`: a vertex `W` of a tile `T` (`V in T`) gives a direction `toV2 (W - V)` in the closed local cone of `T` at `V`.
`pi_sector`: if `V` lies in the open segment `W1 W2` of two points of the tile `x` of the fan `F` at `V`, then the sector of `x` is straight and its two spokes are
`u` and `-u` (`u = toV2 (W1 - V)`): `(Par p u and Par q (-u)) or (Par p (-u) and Par q u)`.  Applied to the Side-2 tile of `PivStrong` (`LinkC'`) this says
that the Side-2 tile fills the half-plane (printed: "Y lies on the interior of an edge of a tile on the other side").
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonL72

variable {N : ℕ}

theorem cone_dir (T : Tri) {V W : Plane} {p q : V2} (hl : LocalCone T V p q) (hV : V ∈ T.carrier) (hW : W ∈ T.carrier) :
    inCone p q (toV2 (W - V)) := by
  obtain ⟨r, hr, H⟩ := hl
  set ε : ℝ := min 1 (r / (2 * (‖W - V‖ + 1))) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ r / (2 * (‖W - V‖ + 1)) := min_le_right _ _
  set y : Plane := (1 - ε) • V + ε • W with hy
  have hymem : y ∈ T.carrier := T.convex hV hW (by linarith) hε0.le (by ring)
  have hyV : y - V = ε • (W - V) := by rw [hy]; module
  have hd : dist y V < r := by
    rw [dist_eq_norm, hyV, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
    have h1 : ε * ‖W - V‖ ≤ r / (2 * (‖W - V‖ + 1)) * ‖W - V‖ :=
      mul_le_mul_of_nonneg_right hε2 (norm_nonneg _)
    have h2 : r / (2 * (‖W - V‖ + 1)) * ‖W - V‖ < r := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (W - V)]
    linarith
  have hc := (H y hd).mp hymem
  rw [hyV] at hc
  have e : toV2 (ε • (W - V)) = (ε * (toV2 (W - V)).1, ε * (toV2 (W - V)).2) := by simp [toV2]
  rw [e] at hc
  obtain ⟨c1, c2⟩ := hc
  unfold inCone crs at *
  constructor <;> nlinarith

theorem par_or_neg {a u : V2} (ha : a ≠ 0) (hu : u ≠ 0) (h : crs a u = 0) : Par a u ∨ Par a (-u.1, -u.2) := by
  have hna := nsq_pos ha
  have hnu := nsq_pos hu
  have hid : (crs a u) ^ 2 + (dt a u) ^ 2 = nsq a * nsq u := by unfold crs dt nsq; ring
  have hdt : dt a u ≠ 0 := by
    intro h0
    rw [h, h0] at hid
    nlinarith [mul_pos hna hnu]
  rcases lt_or_gt_of_ne hdt with hneg | hpos
  · right
    refine ⟨by unfold crs at *; linarith, ?_⟩
    unfold dt at *; linarith
  · exact Or.inl ⟨h, hpos⟩

theorem pi_sector (D : Dissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ) (x : AtV D V) {W1 W2 : Plane}
    (hW1 : W1 ∈ (D.tile x.1).carrier) (hW2 : W2 ∈ (D.tile x.1).carrier) (hV : V ∈ openSegment ℝ W1 W2) (hW1V : W1 ≠ V) :
    (Par (F.p x) (toV2 (W1 - V)) ∧ Par (F.q x) (-(toV2 (W1 - V)).1, -(toV2 (W1 - V)).2)) ∨
    (Par (F.p x) (-(toV2 (W1 - V)).1, -(toV2 (W1 - V)).2) ∧ Par (F.q x) (toV2 (W1 - V))) := by
  obtain ⟨a, b, ha, hb, hab, hVab⟩ := hV
  have hVc := x.2
  have c1 := cone_dir (D.tile x.1) (F.hloc x) hVc hW1
  have c2 := cone_dir (D.tile x.1) (F.hloc x) hVc hW2
  set u : V2 := toV2 (W1 - V) with hu
  -- toV2 (W2 - V) = -(a/b) u
  have hrel : toV2 (W2 - V) = (-(a / b) * u.1, -(a / b) * u.2) := by
    have e : W2 - V = (-(a / b)) • (W1 - V) := by
      rw [← hVab]
      have hb' : b = 1 - a := by linarith
      subst hb'
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp
      ring
    rw [e]; simp [toV2, hu]
  rw [hrel] at c2
  have hk : 0 < a / b := div_pos ha hb
  obtain ⟨c1a, c1b⟩ := c1
  obtain ⟨c2a, c2b⟩ := c2
  have hcp : crs (F.p x) u = 0 := by
    have : crs (F.p x) (-(a / b) * u.1, -(a / b) * u.2) = -(a / b) * crs (F.p x) u := by unfold crs; ring
    rw [this] at c2a
    nlinarith
  have hcq : crs u (F.q x) = 0 := by
    have : crs (-(a / b) * u.1, -(a / b) * u.2) (F.q x) = -(a / b) * crs u (F.q x) := by unfold crs; ring
    rw [this] at c2b
    nlinarith
  have hok := F.hok x
  have hp0 : F.p x ≠ 0 := hok.ne_p
  have hq0 : F.q x ≠ 0 := hok.ne_q
  have hu0 : u ≠ 0 := toV2_ne_zero (sub_ne_zero.mpr hW1V)
  have hcq' : crs (F.q x) u = 0 := by unfold crs at hcq ⊢; linarith
  have same : ∀ {s t : V2}, Par s t → ¬ SecOK s t := by
    intro s t h hs
    rcases hs with h1 | ⟨-, h2⟩
    · exact absurd h.1 h1.ne'
    · exact absurd h.2 (not_lt.mpr h2.le)
  have hneg : ∀ {t : V2}, t ≠ 0 → Par t (-t.1, -t.2) → False := by
    intro t _ h; unfold Par dt at h; nlinarith [h.2, sq_nonneg t.1, sq_nonneg t.2]
  rcases par_or_neg hp0 hu0 hcp with hp | hp <;> rcases par_or_neg hq0 hu0 hcq' with hq | hq
  · exact absurd hok (same (hp.trans hq.symm))
  · exact Or.inl ⟨hp, hq⟩
  · exact Or.inr ⟨hp, hq⟩
  · exact absurd hok (same (hp.trans hq.symm))

end Erdos634.Draft.BeesonL72

#print axioms Erdos634.Draft.BeesonL72.pi_sector
