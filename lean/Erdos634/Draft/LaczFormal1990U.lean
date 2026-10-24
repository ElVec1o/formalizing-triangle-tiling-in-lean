import Mathlib
import Erdos634.Draft.LaczFormal1990S

/-!
# Laczkovich, DCG 48 (2012), Lemma 3.9 (B4), part U: the angle bookkeeping on the bottom side (first triple)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.9, p.343), Beeson-Zhang.
`chain_c_false`: if the model has an acute angle at vertex 0 and an obtuse angle at vertex 2 (as `(pi/8, pi/4, 5pi/8)`), a chain
of tile edges on the bottom side of a rectangle cannot consist only of edges lying on the side opposite vertex 1 (angle
bookkeeping: the first tile has an acute angle at the corner, so an obtuse angle at its other end, and two obtuse angles
at a junction overlap, `junction_overlap`; the last tile cannot be obtuse at the far corner).
-/

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Laczkovich.L1990N Erdos634.Laczkovich.L1990M
  Erdos634.RegionDissection Erdos634.Laczkovich.L1990S

namespace Erdos634.Laczkovich.L1990U

theorem angleAt_eq_corner (T : Tri) {m n k : Fin 3} (hmn : m ≠ n) (hmk : m ≠ k) (hnk : n ≠ k) :
    angleAt T m = cornerAngle (T.pts n) (T.pts m) (T.pts k) := by
  have : (n = m + 1 ∧ k = m + 2) ∨ (n = m + 2 ∧ k = m + 1) := by
    revert hmn hmk hnk; revert m n k; decide
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · unfold angleAt cornerAngle
    exact EuclideanGeometry.angle_comm (V := Plane) _ _ _

/-- for an edge whose apex has model type `1` (angles at base vertices are the model's `0` and `2` angles):
exactly one of the two base angles is the one at model vertex `2`. -/
theorem base_angles {N : ℕ} (C : CongruentRegionDissection N) {e : BE N} {R : RegionDissection N}
    (hok : e.Ok R) (hty : tyOf C e = 1) :
    (angleAt (C.tile e.i) e.a = angleAt C.model 0 ∧ angleAt (C.tile e.i) e.b = angleAt C.model 2) ∨
    (angleAt (C.tile e.i) e.a = angleAt C.model 2 ∧ angleAt (C.tile e.i) e.b = angleAt C.model 0) := by
  obtain ⟨hab, hak, hbk, _, _, _⟩ := hok
  have ha := (tauOf_spec C e.i e.a).1
  have hb := (tauOf_spec C e.i e.b).1
  set τ := tauOf C e.i
  have hk : τ e.k = 1 := hty
  have key : (τ e.a = 0 ∧ τ e.b = 2) ∨ (τ e.a = 2 ∧ τ e.b = 0) := by
    have h1 : τ e.a ≠ τ e.b := fun h => hab (τ.injective h)
    have h2 : τ e.a ≠ τ e.k := fun h => hak (τ.injective h)
    have h3 : τ e.b ≠ τ e.k := fun h => hbk (τ.injective h)
    rw [hk] at h2 h3
    revert h1 h2 h3; generalize τ e.a = x; generalize τ e.b = y
    revert x y; decide
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; rw [ha, h1, hb, h2]; exact ⟨rfl, rfl⟩
  · right; rw [ha, h1, hb, h2]; exact ⟨rfl, rfl⟩


theorem obtuse_apex_a {N : ℕ} (C : CongruentRegionDissection N) {e : BE N} (hok : e.Ok C.toRegionDissection)
    (hA : Real.pi / 2 < angleAt (C.tile e.i) e.a) :
    (C.tile e.i).pts e.k 0 < (C.tile e.i).pts e.a 0 := by
  obtain ⟨hab, hak, hbk, ha, hb, hlt⟩ := hok
  have h := obtuse_cross (T := C.tile e.i) (m := e.a) (n := e.b) (k := e.k) hab hak hbk (hb.trans ha.symm) (by
    rw [angleAt_eq_corner _ hab hak hbk] at hA; exact hA)
  simp only [BE.xa, BE.xb] at hlt
  by_contra hcon
  push Not at hcon
  nlinarith

theorem obtuse_apex_b {N : ℕ} (C : CongruentRegionDissection N) {e : BE N} (hok : e.Ok C.toRegionDissection)
    (hB : Real.pi / 2 < angleAt (C.tile e.i) e.b) :
    (C.tile e.i).pts e.b 0 < (C.tile e.i).pts e.k 0 := by
  obtain ⟨hab, hak, hbk, ha, hb, hlt⟩ := hok
  have h := obtuse_cross (T := C.tile e.i) (m := e.b) (n := e.a) (k := e.k) hab.symm hbk hak (ha.trans hb.symm) (by
    rw [angleAt_eq_corner _ hab.symm hbk hak] at hB; exact hB)
  simp only [BE.xa, BE.xb] at hlt
  by_contra hcon
  push Not at hcon
  nlinarith

theorem chain_c_false {N : ℕ} (C : CongruentRegionDissection N) {W H : ℝ} (hW : 0 < W)
    (hreg : C.region = Rect W H)
    (hobt : Real.pi / 2 < angleAt C.model 2) (hac : angleAt C.model 0 < Real.pi / 2) :
    ∀ (u : ℝ) (l : List (BE N)), Chain C.toRegionDissection W u l → (∀ e ∈ l, tyOf C e = 1) →
      (u = 0 ∨ ∃ ep : BE N, ep.Ok C.toRegionDissection ∧ ep.xb C.toRegionDissection = u ∧
        Real.pi / 2 < angleAt (C.tile ep.i) ep.b) → False := by
  intro u l h
  have hreg' : C.toRegionDissection.region = Rect W H := hreg
  induction h with
  | nil =>
    intro _ hpre
    rcases hpre with h0 | ⟨ep, hep, hxb, hobtp⟩
    · exact hW.ne h0.symm
    · have := obtuse_apex_b C hep hobtp
      have h2 := (vertex_mem_rect hreg' ep.i ep.k).1.2
      have h3 : ep.xb C.toRegionDissection = (C.tile ep.i).pts ep.b 0 := rfl
      change (C.tile ep.i).pts ep.k 0 ≤ W at h2
      linarith
  | cons e l' he hl' ih =>
    intro hty hpre
    have hty_e : tyOf C e = 1 := hty e (by simp)
    have hty' : ∀ e' ∈ l', tyOf C e' = 1 := fun e' h' => hty e' (by simp [h'])
    have hba := base_angles C he hty_e
    by_cases hobA : Real.pi / 2 < angleAt (C.tile e.i) e.a
    · exfalso
      have hka := obtuse_apex_a C he hobA
      rcases hpre with h0 | ⟨ep, hep, hxb, hobtp⟩
      · have h2 := (vertex_mem_rect hreg' e.i e.k).1.1
        have h3 : e.xa C.toRegionDissection = (C.tile e.i).pts e.a 0 := rfl
        change 0 ≤ (C.tile e.i).pts e.k 0 at h2
        linarith
      · -- junction of `ep` (obtuse at its right vertex) and `e` (obtuse at its left vertex)
        have hkb := obtuse_apex_b C hep hobtp
        have hne : ep.i ≠ e.i := by
          intro h
          have := same_tile_eq hreg' hep he h
          rw [this] at hxb
          have := he.2.2.2.2.2
          simp only [BE.xa, BE.xb] at hxb this
          linarith
        have hap := apex_pos hreg' hep
        have hap' := apex_pos hreg' he
        obtain ⟨hab, hak, hbk, ha, hb, hlt⟩ := he
        obtain ⟨hab', hak', hbk', ha', hb', hlt'⟩ := hep
        exact junction_overlap (C.interiors_disjoint hne) hab'.symm hbk' hak' hab hak hbk hb' ha' ha hb
          hxb.symm hlt' hkb hlt hka (mul_pos hap hap')
    · have hb : Real.pi / 2 < angleAt (C.tile e.i) e.b := by
        rcases hba with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2]; exact hobt
        · exact absurd (h1 ▸ hobt) hobA
      exact ih hty' (Or.inr ⟨e, he, rfl, hb⟩)

end Erdos634.Laczkovich.L1990U
