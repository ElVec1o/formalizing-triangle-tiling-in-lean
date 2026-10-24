import Erdos634.Draft.BeesonL72H

/-!
# Beeson 1206.1974 v7, Lemma 7.2, in-degree: (B) the open cone of a straight sector is a half-plane; (C) a vertex of a tile is not in an open edge of the same tile

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.1974 v7, Lemma 7.2), Laczkovich (DCG 48 (2012)), Beeson-Rosu, Zhang, Paliy.
Formalization debt, not progress on the /goal outcomes.

(B) `straight_cone`: a sector `(p, q)` with `q` a positive multiple of `-p` has open cone `{z | 0 < crs p z}`; `other_in_closed_half`: every other sector of a family with
pairwise disjoint open cones has its open cone in `{z | crs p z <= 0}`.
(C) `vertex_not_in_open_edge`: if `T.pts k` is in the open segment between two DISTINCT vertices `T.pts a`, `T.pts b` of the triangle `T`, then False.
-/

open Erdos634.Geometry Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonL72

theorem straight_cone {p q : V2} (h : Par q (-p.1, -p.2)) (z : V2) : inInt p q z ↔ 0 < crs p z := by
  obtain ⟨c, hc, hq⟩ := h.smul
  have e : crs z q = c * crs p z := by rw [hq]; unfold crs; ring
  constructor
  · exact fun h => h.1
  · intro h1; exact ⟨h1, by rw [e]; positivity⟩

theorem other_in_closed_half {ι : Type*} {p q : ι → V2}
    (hdis : ∀ s t, s ≠ t → ∀ z, ¬ (inInt (p s) (q s) z ∧ inInt (p t) (q t) z))
    {T x : ι} (hxT : x ≠ T) (hT : Par (q T) (-(p T).1, -(p T).2)) {z : V2} (hz : inInt (p x) (q x) z) :
    crs (p T) z ≤ 0 := by
  by_contra h
  rw [not_le] at h
  exact hdis x T hxT z ⟨hz, (straight_cone hT z).mpr h⟩

theorem vertex_not_in_open_edge (T : Tri) {k a b : Fin 3} (hab : a ≠ b) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : α + β = 1) (h : T.pts k = α • T.pts a + β • T.pts b) : False := by
  have hinj := T.indep.injective
  have hx := congrArg (fun v => v 0) h
  have hy := congrArg (fun v => v 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy
  have hd := T.det_ne_zero
  unfold Tri.det at hd
  simp only [PiLp.sub_apply] at hd
  have hα' : α = 1 - β := by linarith
  subst hα'
  by_cases hk : k = a ∨ k = b
  · -- degenerate: the vertex is an endpoint, so the two endpoints coincide
    have hxy : T.pts a = T.pts b := by
      rcases hk with rfl | rfl
      · have h0 : β * ((T.pts b) 0 - (T.pts k) 0) = 0 := by linarith
        have h1 : β * ((T.pts b) 1 - (T.pts k) 1) = 0 := by linarith
        have e0 := (mul_eq_zero.mp h0).resolve_left hβ.ne'
        have e1 := (mul_eq_zero.mp h1).resolve_left hβ.ne'
        ext i; fin_cases i
        · simp; linarith
        · simp; linarith
      · have h0 : (1 - β) * ((T.pts a) 0 - (T.pts k) 0) = 0 := by linarith
        have h1 : (1 - β) * ((T.pts a) 1 - (T.pts k) 1) = 0 := by linarith
        have e0 := (mul_eq_zero.mp h0).resolve_left hα.ne'
        have e1 := (mul_eq_zero.mp h1).resolve_left hα.ne'
        ext i; fin_cases i
        · simp; linarith
        · simp; linarith
    exact hab (hinj hxy)
  · push Not at hk
    obtain ⟨hka, hkb⟩ := hk
    fin_cases a <;> fin_cases b <;> fin_cases k <;> simp at hab hka hkb hx hy ⊢ <;>
      (rw [hx, hy] at hd; exact hd (by ring))

end Erdos634.Draft.BeesonL72

#print axioms Erdos634.Draft.BeesonL72.vertex_not_in_open_edge
#print axioms Erdos634.Draft.BeesonL72.other_in_closed_half
