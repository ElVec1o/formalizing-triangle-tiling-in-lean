import Erdos634.Draft.BeesonL72D

/-!
# Beeson 1206.1974 v7, Lemma 7.2: two distinct sectors of a fan cannot start on the same ray, nor end on the same ray

NOTE, internal reading audit 2026-11-14, SOUND WITH GAPS (work item internal notes); no outside check.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2), Laczkovich (DCG 48 (2012)), Beeson-Rosu, Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

`plus_ray_int`: just after the start ray `p` of an admissible sector one is in its open cone (this duplicates `Graph.plus_ray_int`, LaczFormalGraphWalk:94, with the same statement; harmless).  `same_start_unique`, `same_end_unique`: if two sectors of a family with
pairwise disjoint open cones have start rays (resp. end rays) positively parallel, they are the same sector.  This is the "unique sector adjacent to a ray on a
given side" used to identify the supported tile `Delta1'` of `P'Q` with the extension tile `E` of `PQ` in the in-degree argument (see internal notes).
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonL72

variable {N : ℕ}

theorem plus_ray_int {p q : V2} (hs : SecOK p q) :
    ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ → inInt p q (zplus p ε) := by
  have hp := nsq_pos hs.ne_p
  have e1 : ∀ ε, crs p (zplus p ε) = ε * nsq p := by intro ε; unfold crs zplus nsq; ring
  have e2 : ∀ ε, crs (zplus p ε) q = crs p q - ε * dt p q := by intro ε; unfold crs dt zplus; ring
  rcases hs with h | ⟨h0, hd⟩
  · obtain ⟨δ, hδ, H⟩ := affine_pos_small (crs p q) (-(dt p q)) h
    refine ⟨δ, hδ, fun ε hε hεδ => ⟨?_, ?_⟩⟩
    · rw [e1]; positivity
    · rw [e2]; have := H ε hε hεδ; linarith
  · refine ⟨1, one_pos, fun ε hε _ => ⟨?_, ?_⟩⟩
    · rw [e1]; positivity
    · rw [e2, h0]; nlinarith

theorem zplus_scale (p : V2) {c : ℝ} (ε : ℝ) : zplus (c * p.1, c * p.2) ε = (c * (zplus p ε).1, c * (zplus p ε).2) := by
  unfold zplus; ext <;> simp <;> ring

theorem same_start_unique {ι : Type*} {p q : ι → V2} (hok : ∀ s, SecOK (p s) (q s))
    (hdis : ∀ s t, s ≠ t → ∀ z, ¬ (inInt (p s) (q s) z ∧ inInt (p t) (q t) z))
    {x y : ι} (hxy : x ≠ y) (h : Par (p x) (p y)) : False := by
  obtain ⟨c, hc, hpc⟩ := h.smul
  obtain ⟨d1, hd1, H1⟩ := plus_ray_int (hok x)
  obtain ⟨d2, hd2, H2⟩ := plus_ray_int (hok y)
  set ε : ℝ := min d1 d2 / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < d1 := by have := min_le_left d1 d2; linarith
  have hε2 : ε < d2 := by have := min_le_right d1 d2; linarith
  have hx := H1 ε hε0 hε1
  have hy := H2 ε hε0 hε2
  -- p x = c * p y, so zplus (p x) ε = c * zplus (p y) ε
  rw [hpc, zplus_scale] at hx
  have hy' := inInt_scale hy hc
  -- both are c * zplus (p y) ε: transfer the x-cone condition back by scaling c
  have hx' : inInt (p x) (q x) (c * (zplus (p y) ε).1, c * (zplus (p y) ε).2) := by
    rw [hpc]; exact hx
  exact hdis x y hxy _ ⟨hx', hy'⟩

theorem same_end_unique {ι : Type*} {p q : ι → V2} (hok : ∀ s, SecOK (p s) (q s))
    (hdis : ∀ s t, s ≠ t → ∀ z, ¬ (inInt (p s) (q s) z ∧ inInt (p t) (q t) z))
    {x y : ι} (hxy : x ≠ y) (h : Par (q x) (q y)) : False := by
  obtain ⟨c, hc, hqc⟩ := h.smul
  obtain ⟨d1, hd1, H1⟩ := minus_ray_int (hok x)
  obtain ⟨d2, hd2, H2⟩ := minus_ray_int (hok y)
  set ε : ℝ := min d1 d2 / 2 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < d1 := by have := min_le_left d1 d2; linarith
  have hε2 : ε < d2 := by have := min_le_right d1 d2; linarith
  have hx := H1 ε hε0 hε1
  have hy := H2 ε hε0 hε2
  have hz : zminus (q x) ε = (c * (zminus (q y) ε).1, c * (zminus (q y) ε).2) := by
    rw [hqc]; unfold zminus; ext <;> simp <;> ring
  rw [hz] at hx
  exact hdis x y hxy _ ⟨hx, inInt_scale hy hc⟩

theorem fan_same_start (D : Dissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ) {x y : AtV D V} (hxy : x ≠ y)
    (h : Par (F.p x) (F.p y)) : False :=
  same_start_unique F.hok (tiles_disjoint D V F.p F.q F.hloc) hxy h

theorem fan_same_end (D : Dissection N) {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ) {x y : AtV D V} (hxy : x ≠ y)
    (h : Par (F.q x) (F.q y)) : False :=
  same_end_unique F.hok (tiles_disjoint D V F.p F.q F.hloc) hxy h

end Erdos634.Draft.BeesonL72

#print axioms Erdos634.Draft.BeesonL72.fan_same_start
#print axioms Erdos634.Draft.BeesonL72.fan_same_end
