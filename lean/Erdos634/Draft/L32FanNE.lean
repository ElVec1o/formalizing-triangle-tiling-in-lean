import Mathlib
import Erdos634.Draft.L32FanND

/-!
# DCG 48 (2012) Remark 2.3, general N, part E: irregularity, the similarity invariant, continuum

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 48 (2012), Remark 2.3), Beeson-Zhang.  Formalization debt.

Irregularity: with the identity vertex correspondence (model vertices `P_0, P_1, X` = labels `0, 1, 2`) the apex `X` carries `m` corners
of label `2` and none of labels `0, 1`, and `P_0` carries one corner of label `0` and none of label `1`.

Similarity invariant: `sideRatio` = (shortest side)/(longest side) of the polygon; similar polygons have proportional side multisets,
so it is a similarity invariant.  For `0 < gamma <= pi/3` the sides are `1` (two legs) and `c = sqrt(2 - 2 cos gamma)` (`m` chords), so the
ratio is `c`, which determines `gamma`.
-/

namespace Erdos634.Draft.L32FanN

open Erdos634.Geometry Erdos634.CertCoord Erdos634.AreaDet Erdos634.RegionDissection Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG Erdos634.Draft.L32Fan3

theorem cntR_ne_gen {N : ℕ} {C : CongruentRegionDissection N} (X : Plane) (l l' : Fin 3)
    (h1 : ∃ i : Fin N, (C.tile i).pts l = X) (h2 : ∀ i : Fin N, (C.tile i).pts l' ≠ X) :
    cntR C (fun _ => 1) X l ≠ cntR C (fun _ => 1) X l' := by
  have e2 : cntR C (fun _ => 1) X l' = 0 := by
    unfold cntR
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨i, v⟩ _ ⟨hp, hv⟩
    simp only [Equiv.Perm.coe_one, id_eq] at hv hp
    subst hv
    exact h2 i hp
  have e1 : 0 < cntR C (fun _ => 1) X l := by
    unfold cntR
    obtain ⟨i, hi⟩ := h1
    exact Finset.card_pos.mpr ⟨(i, l), by simp [hi]⟩
  omega

theorem PtR_ne_X (θ : ℝ) : PtR θ ≠ mkPt 0 0 := by
  intro h
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp [PtR, mkPt_zero, mkPt_one] at h0 h1
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem PtR_ne_PtR {x y : ℝ} (h0 : 0 < y - x) (h1 : y - x < Real.pi) : PtR x ≠ PtR y := by
  intro h
  have := cross_PtR x y
  rw [← h, cross2_self] at this
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 h1
  linarith

variable (m : ℕ) (γ : ℝ) (hm : 1 ≤ m) (hg : 0 < γ) (hmg : (m : ℝ) * γ < Real.pi)
include hm hg hmg

theorem fan_idxA : ∀ (i : Fin m) (v : Fin 3),
    angleAt (fanCRD m γ hm hg hmg).model ((fun _ => (1 : Equiv.Perm (Fin 3))) i v)
      = angleAt ((fanCRD m γ hm hg hmg).tile i) v := by
  intro i v
  exact angleAt_eq_of_dists _ _ (tile_d01 m γ hm hg hmg ((i : ℕ) * γ)).symm
    (tile_d12 m γ hm hg hmg ((i : ℕ) * γ)).symm (tile_d20 m γ hm hg hmg ((i : ℕ) * γ)).symm v

theorem fan_irr : IrregularIdx (fanCRD m γ hm hg hmg) (fun _ => 1) := by
  have hγπ := gam_lt_pi m γ hm hg hmg
  let i0 : Fin m := ⟨0, by omega⟩
  have p0 : ∀ i : Fin m, ((fanCRD m γ hm hg hmg).tile i).pts 0 = PtR ((i : ℕ) * γ) := fun i =>
    tile_pt0 m γ hm hg hmg _
  have p1 : ∀ i : Fin m, ((fanCRD m γ hm hg hmg).tile i).pts 1 = PtR ((i : ℕ) * γ + γ) := fun i =>
    tile_pt1 m γ hm hg hmg _
  have p2 : ∀ i : Fin m, ((fanCRD m γ hm hg hmg).tile i).pts 2 = mkPt 0 0 := fun i =>
    tile_pt2 m γ hm hg hmg _
  have q0 : ((fanCRD m γ hm hg hmg).tile i0).pts 0 = PtR 0 := by
    rw [p0]; simp [i0]
  have hmγ : ∀ i : Fin m, ((i : ℕ) : ℝ) * γ + γ < Real.pi := by
    intro i
    have : (((i : ℕ) + 1 : ℕ) : ℝ) * γ < Real.pi := ang_lt m γ hg hmg (by have := i.2; omega)
    rw [cast_succ_mul] at this
    exact this
  refine ⟨⟨PtR 0, cntR_ne_gen _ 0 1 ⟨i0, q0⟩ ?_⟩, ⟨mkPt 0 0, (cntR_ne_gen _ 2 0 ⟨i0, p2 i0⟩ ?_).symm⟩,
    ⟨mkPt 0 0, (cntR_ne_gen _ 2 1 ⟨i0, p2 i0⟩ ?_).symm⟩⟩
  · intro i
    rw [p1]
    have h0 : (0 : ℝ) < ((i : ℕ) : ℝ) * γ + γ := by positivity
    exact (PtR_ne_PtR (x := 0) (y := ((i : ℕ) : ℝ) * γ + γ) (by linarith) (by linarith [hmγ i])).symm
  · intro i
    rw [p0]; exact PtR_ne_X _
  · intro i
    rw [p1]; exact PtR_ne_X _

end Erdos634.Draft.L32FanN
