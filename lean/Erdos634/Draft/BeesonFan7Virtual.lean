import Erdos634.Draft.BeesonFan7Corner
import Erdos634.Draft.LaczFormalGraphExt

/-!
# SpokeLabels, part 5: a tile edge lying on the boundary ray of a virtual sector is on the frontier of the target

NOTE, UNAUDITED.  Credit: Michael Beeson (arXiv 1206.1974 v7), Beeson-Rosu, Zhang, Laczkovich, Paliy.
Formalization debt, not progress on the /goal outcomes.

For the uniform fan `ExtFan D V κ` (virtual sectors `pe j, qe j` fill the complement of the target cone):

* `virtual_ray_frontier`: if a vertex `R` of the target (any point of the target) lies on the ray `R - V` that is the first (resp. second) ray of a
  virtual sector, then `R` is on the frontier of the target.  (A point in the interior would put the points just inside the virtual sector in the target.)
-/

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.LaczFormal.Graph

namespace Erdos634.Draft.BeesonFan

variable {N : ℕ}

theorem exists_left_dir {a b d : V2} (hs : SecOK a b) {c : ℝ} (hc : 0 < c) (hd : d = (c * a.1, c * a.2)) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → inInt a b ((d.1 + t * (-a.2), d.2 + t * a.1)) := by
  subst hd
  have hn := nsq_pos hs.ne_p
  have e1 : ∀ t : ℝ, crs a (c * a.1 + t * (-a.2), c * a.2 + t * a.1) = t * nsq a := by
    intro t; unfold crs nsq; ring
  have e2 : ∀ t : ℝ, crs (c * a.1 + t * (-a.2), c * a.2 + t * a.1) b = c * crs a b + t * (-(dt a b)) := by
    intro t; unfold crs dt; ring
  rcases hs with h | ⟨h1, h2⟩
  · obtain ⟨δ, hδ, H⟩ := affine_pos_small (c * crs a b) (-(dt a b)) (mul_pos hc h)
    refine ⟨δ, hδ, fun t ht ht2 => ⟨?_, ?_⟩⟩
    · show 0 < crs a (c * a.1 + t * (-a.2), c * a.2 + t * a.1)
      rw [e1]; exact mul_pos ht hn
    · show 0 < crs (c * a.1 + t * (-a.2), c * a.2 + t * a.1) b
      rw [e2]; exact H t ht ht2
  · refine ⟨1, one_pos, fun t ht _ => ⟨?_, ?_⟩⟩
    · show 0 < crs a (c * a.1 + t * (-a.2), c * a.2 + t * a.1)
      rw [e1]; exact mul_pos ht hn
    · show 0 < crs (c * a.1 + t * (-a.2), c * a.2 + t * a.1) b
      rw [e2, h1]; nlinarith

theorem exists_right_dir {a b d : V2} (hs : SecOK a b) {c : ℝ} (hc : 0 < c) (hd : d = (c * b.1, c * b.2)) :
    ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → inInt a b ((d.1 + t * b.2, d.2 + t * (-b.1))) := by
  subst hd
  have hn := nsq_pos hs.ne_q
  have e1 : ∀ t : ℝ, crs a (c * b.1 + t * b.2, c * b.2 + t * (-b.1)) = c * crs a b + t * (-(dt a b)) := by
    intro t; unfold crs dt; ring
  have e2 : ∀ t : ℝ, crs (c * b.1 + t * b.2, c * b.2 + t * (-b.1)) b = t * nsq b := by
    intro t; unfold crs nsq; ring
  rcases hs with h | ⟨h1, h2⟩
  · obtain ⟨δ, hδ, H⟩ := affine_pos_small (c * crs a b) (-(dt a b)) (mul_pos hc h)
    refine ⟨δ, hδ, fun t ht ht2 => ⟨?_, ?_⟩⟩
    · show 0 < crs a (c * b.1 + t * b.2, c * b.2 + t * (-b.1))
      rw [e1]; exact H t ht ht2
    · show 0 < crs (c * b.1 + t * b.2, c * b.2 + t * (-b.1)) b
      rw [e2]; exact mul_pos ht hn
  · refine ⟨1, one_pos, fun t ht _ => ⟨?_, ?_⟩⟩
    · show 0 < crs a (c * b.1 + t * b.2, c * b.2 + t * (-b.1))
      rw [e1, h1]; nlinarith
    · show 0 < crs (c * b.1 + t * b.2, c * b.2 + t * (-b.1)) b
      rw [e2]; exact mul_pos ht hn

theorem tgt_near_dir {D : Dissection N} {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ)
    (hV : V ∈ D.target.carrier) {R : Plane} (hR : R ∈ interior D.target.carrier) (w : V2) :
    ∃ t0 > 0, ∀ t : ℝ, 0 < t → t < t0 →
      (((toV2 (R - V)).1 + t * w.1, (toV2 (R - V)).2 + t * w.2) : V2) ∈ F.Tgt := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior R hR
  set u : Plane := mkPt w.1 w.2 with hu
  refine ⟨r / (‖u‖ + 1), by positivity, fun t ht ht2 => ?_⟩
  have hun := norm_nonneg u
  set y0 : Plane := R + t • u with hy0
  have hy0r : dist y0 R < r := by
    rw [dist_eq_norm, hy0, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
    rw [lt_div_iff₀ (by positivity)] at ht2
    nlinarith
  have hy0c : y0 ∈ D.target.carrier := interior_subset (hball hy0r)
  have hz : toV2 (y0 - V) = (((toV2 (R - V)).1 + t * w.1, (toV2 (R - V)).2 + t * w.2) : V2) := by
    simp [toV2, hy0, hu, mkPt]; constructor <;> ring
  set M : ℝ := ‖y0 - V‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  set s : ℝ := min 1 (F.R / (2 * (M + 1))) with hs
  have hs0 : 0 < s := lt_min one_pos (by have := F.hR; positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs2 : s ≤ F.R / (2 * (M + 1)) := min_le_right _ _
  set y : Plane := V + s • (y0 - V) with hy
  have hyc : y ∈ D.target.carrier := by
    have : y = (1 - s) • V + s • y0 := by rw [hy]; module
    rw [this]
    exact D.target.convex hV hy0c (by linarith) hs0.le (by ring)
  have hyd : dist y V < F.R := by
    rw [dist_eq_norm, hy, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le, ← hM]
    have h1 : s * M ≤ F.R / (2 * (M + 1)) * M := mul_le_mul_of_nonneg_right hs2 hM0
    have h2 : F.R / (2 * (M + 1)) * M < F.R := by
      have hR0 := F.hR
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hyT := (F.hT y hyd).mp hyc
  have h3 : toV2 (y - V) = (s * (toV2 (y0 - V)).1, s * (toV2 (y0 - V)).2) := by simp [toV2, hy]
  rw [h3, hz] at hyT
  exact F.Tgt_inv hs0 hyT

theorem virtual_ray_frontier {D : Dissection N} {V : Plane} {κ : Type} [Fintype κ] (F : ExtFan D V κ)
    (hV : V ∈ D.target.carrier) (j : κ) {R : Plane} (hR : R ∈ D.target.carrier)
    (h : Par (F.pe j) (toV2 (R - V)) ∨ Par (toV2 (R - V)) (F.qe j)) : R ∈ frontier D.target.carrier := by
  refine ⟨by rw [D.target.isCompact.isClosed.closure_eq]; exact hR, fun hint => ?_⟩
  rcases h with h | h
  · obtain ⟨c, hc, hcd⟩ := h.symm.smul
    obtain ⟨δ, hδ, H⟩ := exists_left_dir (F.hokE j) hc hcd
    obtain ⟨t0, ht0, H2⟩ := tgt_near_dir F hV hint (-(F.pe j).2, (F.pe j).1)
    set t := min δ t0 / 2 with htd
    have ht : 0 < t := by have := lt_min hδ ht0; positivity
    have h1 : t < δ := by have := min_le_left δ t0; have := lt_min hδ ht0; linarith
    have h2 : t < t0 := by have := min_le_right δ t0; have := lt_min hδ ht0; linarith
    exact F.hextT j _ (H t ht h1) (H2 t ht h2)
  · obtain ⟨c, hc, hcd⟩ := h.smul
    obtain ⟨δ, hδ, H⟩ := exists_right_dir (F.hokE j) hc hcd
    obtain ⟨t0, ht0, H2⟩ := tgt_near_dir F hV hint ((F.qe j).2, -(F.qe j).1)
    set t := min δ t0 / 2 with htd
    have ht : 0 < t := by have := lt_min hδ ht0; positivity
    have h1 : t < δ := by have := min_le_left δ t0; have := lt_min hδ ht0; linarith
    have h2 : t < t0 := by have := min_le_right δ t0; have := lt_min hδ ht0; linarith
    exact F.hextT j _ (H t ht h1) (H2 t ht h2)

end Erdos634.Draft.BeesonFan

#print axioms Erdos634.Draft.BeesonFan.virtual_ray_frontier
