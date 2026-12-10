import Mathlib
import Erdos634.Draft.Wk70D
import Erdos634.Draft.Wk58H

/-!
# Wk70E: `ld_simtri`, ANY triangle similar to the model with integer ratio is a labelled dissection (item 15d, atom R11d.G1)

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012) 330-372, p. 334-335: "It is easy to check that the tiling obtained this way is regular"; Discrete Math. 140 (1995) Lemma 2.1);
`Wk58.ld_cells`, `LD` (this project).

`ld_simtri`: let `T` be a triangle (any orientation), `M0` the model, `n >= 1`, `pi` a vertex correspondence with
`dist (T.pts i) (T.pts j) = n * dist (M0.pts (pi i)) (M0.pts (pi j))` (so `T` is a copy of `n M0`, reflections allowed, vertex `i` of `T` carries the model label `pi i`).
Then `LD M0 T.carrier d` with `d X = [T.pts (pi^-1 0) = X] - [T.pts (pi^-1 1) = X]`: the `n^2` cells of `T` carry the labels of `M0`, and the defect `#label0 - #label1` is concentrated at the
two corners of `T` that carry the labels `0` and `1`.  (This is the labelled form of Lemma 2.1 and the unit used for every piece of the Lemma 2.2 constructions.)
* `ld_simtri_pos`: the positively oriented case (`ld_tri_perm` with `V = T.pts 0`, `u = (T.pts 1 - T.pts 0)/n`, `w = (T.pts 2 - T.pts 0)/n`).
* `ld_simtri`: the negatively oriented case by exchanging the vertices `1, 2`.
Witness: `ld_simtri_witness` (the model itself, `n = 1`, resp. `n = 2`), controls `ld_simtri_zero` (`n = 0` is impossible for a nondegenerate `T`).
-/

open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.Wk36 Erdos634.CertCoord Erdos634.Draft.Wk43
  Erdos634.Draft.Wk58

namespace Erdos634.Draft.Wk70

theorem tri_det_cross (T : Tri) : cross2 (T.pts 1 - T.pts 0) (T.pts 2 - T.pts 0) ≠ 0 := by
  have h := T.det_ne_zero
  unfold Tri.det at h
  unfold cross2
  exact h

theorem triOf_carrier_eq (T : Tri) (h : 0 < cross2 (T.pts 1 - T.pts 0) (T.pts 2 - T.pts 0)) :
    (Erdos634.Draft.LaczFormal.Thm21.triOf (T.pts 0) (T.pts 1) (T.pts 2) h).carrier = T.carrier := by
  have hp : (Erdos634.Draft.LaczFormal.Thm21.triOf (T.pts 0) (T.pts 1) (T.pts 2) h).pts = T.pts := by
    funext k
    fin_cases k <;> rfl
  unfold Tri.carrier
  rw [hp]

theorem ld_simtri_pos (M0 T : Tri) (π : Equiv.Perm (Fin 3)) (n : ℕ) (hn : 1 ≤ n)
    (hK : 0 < cross2 (T.pts 1 - T.pts 0) (T.pts 2 - T.pts 0))
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = (n : ℝ) * dist (M0.pts (π i)) (M0.pts (π j))) :
    LD M0 T.carrier (fun X => (open Classical in if T.pts (π.symm 0) = X then (1 : ℤ) else 0) -
      (open Classical in if T.pts (π.symm 1) = X then (1 : ℤ) else 0)) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set u : Plane := (1 / (n : ℝ)) • (T.pts 1 - T.pts 0) with hu
  set w : Plane := (1 / (n : ℝ)) • (T.pts 2 - T.pts 0) with hw
  have hKuw : 0 < cross2 u w := by
    rw [hu, hw, cross2_smul_left, Erdos634.Draft.LaczFormal.Thm21.cross2_smul_right]
    have : 0 < 1 / (n : ℝ) * (1 / (n : ℝ)) := by positivity
    nlinarith
  have hb : T.pts 0 + (n : ℝ) • u = T.pts 1 := by
    rw [hu, smul_smul, mul_one_div_cancel hnR.ne', one_smul]; abel
  have hc : T.pts 0 + (n : ℝ) • w = T.pts 2 := by
    rw [hw, smul_smul, mul_one_div_cancel hnR.ne', one_smul]; abel
  have nu : ‖u‖ = dist (M0.pts (π 0)) (M0.pts (π 1)) := by
    rw [hu, norm_smul, ← dist_eq_norm', hd 0 1]
    simp only [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
    field_simp
  have nw : ‖w‖ = dist (M0.pts (π 0)) (M0.pts (π 2)) := by
    rw [hw, norm_smul, ← dist_eq_norm', hd 0 2]
    simp only [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
    field_simp
  have nuw : ‖u - w‖ = dist (M0.pts (π 1)) (M0.pts (π 2)) := by
    have e : u - w = (1 / (n : ℝ)) • (T.pts 1 - T.pts 2) := by rw [hu, hw, ← smul_sub]; congr 1; abel
    rw [e, norm_smul, ← dist_eq_norm, hd 1 2]
    simp only [Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
    field_simp
  have key := ld_tri_perm hKuw (T.pts 0) M0 π nu nw nuw n hn
  have hreg : triReg u w (T.pts 0) n = T.carrier :=
    (triReg_eq_tri hKuw (T.pts 0) (T.pts 1) (T.pts 2) n hn hb.symm hc.symm hK).symm.trans (triOf_carrier_eq T hK)
  have hcorner : ∀ k, corner u w (T.pts 0) n k = T.pts k := by
    intro k
    fin_cases k
    · rfl
    · exact hb
    · exact hc
  refine LD.congr_d (LD.congr_R key hreg) (fun X => ?_)
  rw [hcorner, hcorner]

/-- **R11d.G1.**  Any triangle `T` that is an `n`-fold copy of the model (vertex `i` of `T` carrying the label `pi i`, reflections allowed) is a labelled `n^2`-cell dissection with the defect
`[T.pts (pi^-1 0) = X] - [T.pts (pi^-1 1) = X]`. -/
theorem ld_simtri (M0 T : Tri) (π : Equiv.Perm (Fin 3)) (n : ℕ) (hn : 1 ≤ n)
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = (n : ℝ) * dist (M0.pts (π i)) (M0.pts (π j))) :
    LD M0 T.carrier (fun X => (open Classical in if T.pts (π.symm 0) = X then (1 : ℤ) else 0) -
      (open Classical in if T.pts (π.symm 1) = X then (1 : ℤ) else 0)) := by
  rcases lt_or_gt_of_ne (tri_det_cross T) with hneg | hpos
  · set s : Equiv.Perm (Fin 3) := Equiv.swap 1 2 with hs
    have hcr : 0 < cross2 ((T.relabel s).pts 1 - (T.relabel s).pts 0) ((T.relabel s).pts 2 - (T.relabel s).pts 0) := by
      have e : cross2 ((T.relabel s).pts 1 - (T.relabel s).pts 0) ((T.relabel s).pts 2 - (T.relabel s).pts 0) =
          - cross2 (T.pts 1 - T.pts 0) (T.pts 2 - T.pts 0) := by
        simp only [Tri.relabel_pts, hs]
        have s1 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
        have s2 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
        have s3 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
        rw [s1, s2, s3]
        unfold cross2
        ring
      rw [e]; linarith
    have hd' : ∀ i j, dist ((T.relabel s).pts i) ((T.relabel s).pts j) =
        (n : ℝ) * dist (M0.pts ((s.trans π) i)) (M0.pts ((s.trans π) j)) := by
      intro i j
      simp only [Tri.relabel_pts, Equiv.trans_apply]
      exact hd (s i) (s j)
    have key := ld_simtri_pos M0 (T.relabel s) (s.trans π) n hn hcr hd'
    have hcar : (T.relabel s).carrier = T.carrier := by
      unfold Tri.carrier
      congr 1
      show Set.range (fun k => T.pts (s k)) = Set.range T.pts
      exact (Equiv.surjective s).range_comp T.pts
    refine LD.congr_d (LD.congr_R key hcar) (fun X => ?_)
    have ss : ∀ k, s (s k) = k := fun k => Equiv.swap_apply_self 1 2 k
    have hsy : s.symm = s := by rw [hs, Equiv.symm_swap]
    have h0 : (T.relabel s).pts ((s.trans π).symm 0) = T.pts (π.symm 0) := by
      simp only [Tri.relabel_pts, Equiv.symm_trans_apply, hsy, ss]
    have h1 : (T.relabel s).pts ((s.trans π).symm 1) = T.pts (π.symm 1) := by
      simp only [Tri.relabel_pts, Equiv.symm_trans_apply, hsy, ss]
    simp only [h0, h1]
  · exact ld_simtri_pos M0 T π n hn hpos hd

/-- witness: the model is a one-cell dissection of itself (`n = 1`, `pi = 1`) -/
theorem ld_simtri_witness (M0 : Tri) : ∃ d, LD M0 M0.carrier d :=
  ⟨_, ld_simtri M0 M0 1 1 le_rfl (by intro i j; simp)⟩

/-- witness 2: the model with vertices `1, 2` exchanged is a copy of the model (a reflected one), with `n = 1` -/
theorem ld_simtri_witness_reflected (M0 : Tri) : ∃ d, LD M0 (M0.relabel (Equiv.swap 1 2)).carrier d :=
  ⟨_, ld_simtri M0 (M0.relabel (Equiv.swap 1 2)) (Equiv.swap 1 2) 1 le_rfl (by intro i j; simp [Tri.relabel_pts])⟩

/-- negative control: `n = 0` is impossible for a nondegenerate triangle -/
theorem ld_simtri_n_zero (M0 T : Tri) (π : Equiv.Perm (Fin 3)) :
    ¬ ∀ i j, dist (T.pts i) (T.pts j) = ((0 : ℕ) : ℝ) * dist (M0.pts (π i)) (M0.pts (π j)) := by
  intro h
  have h01 := h 0 1
  simp at h01
  exact absurd (T.indep.injective h01) (by decide)

#print axioms Erdos634.Draft.Wk70.ld_simtri_pos
#print axioms Erdos634.Draft.Wk70.ld_simtri
#print axioms Erdos634.Draft.Wk70.ld_simtri_witness_reflected

end Erdos634.Draft.Wk70
