import Mathlib
import Erdos634.AngleSumDissection
import Erdos634.Draft.LaczFormalRGTypes
import Erdos634.Draft.LaczFormalThm21Def
import Erdos634.Draft.Wk40A

/-!
# Wk40B: regularity from the angle sum (no construction needed): `#alpha = #beta` at every point when `alpha` is irrational

NOTE, UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  No label is raised by this file.
Credit: Miklos Laczkovich (Discrete Comput. Geom. 48 (2012), Theorem 2.1 (iv); regular tilings, Sect. 2); angle sums: `Dissection.sum_localAngle_eq` (this project).

* `localAngle_eq_of_carrier_eq`: the local angle of a triangle at a point depends only on its carrier.
* `localAngle_decomp`: `localAngle T X = (sum over the vertices of T equal to X of the corner angle) + n * pi`, `n` a natural number.
* `corner_sum`: for a `CongruentRegionDissection` with an angle-preserving `idx`, the corner angles at `X` add up to `sum_l cntR l * angle_l`.
* `regularPQ_of_irrational`: a `CongruentDissection` whose model has `alpha` not a rational multiple of `pi`, `gamma` and the local angles of the target at every point rational multiples
  of `pi`, is `RegularPQ` (as a region dissection).  At a point `X` the angles `alpha, beta, gamma` meet with multiplicities `a0, a1, a2` and `a0 alpha + a1 beta + a2 gamma + m pi = L`,
  `L` the target's local angle; `beta = pi - alpha - gamma` turns this into `(a0 - a1) alpha in Q pi`, so `a0 = a1`.
-/

open scoped Classical
open MeasureTheory Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement Erdos634.Draft.LaczFormal.Thm21 Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.Wk40

theorem localAngle_eq_of_carrier_eq (T U : Tri) (h : T.carrier = U.carrier) (X : Plane) :
    T.localAngle X = U.localAngle X := by
  obtain ⟨r1, hr1, h1⟩ := T.volume_inter_ball_localAngle X
  obtain ⟨r2, hr2, h2⟩ := U.volume_inter_ball_localAngle X
  have hr : 0 < min r1 r2 := lt_min hr1 hr2
  have e1 := h1 (min r1 r2) hr (min_le_left _ _)
  have e2 := h2 (min r1 r2) hr (min_le_right _ _)
  rw [h] at e1
  have e := e1.symm.trans e2
  have ht := T.localAngle_nonneg X
  have hu := U.localAngle_nonneg X
  have hr2' : (0 : ℝ) < min r1 r2 ^ 2 := by positivity
  have := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp e
  have h3 : T.localAngle X / 2 * min r1 r2 ^ 2 = U.localAngle X / 2 * min r1 r2 ^ 2 := this
  have := mul_right_cancel₀ hr2'.ne' h3
  linarith

theorem localAngle_decomp (T : Tri) (X : Plane) :
    ∃ n : ℕ, T.localAngle X = (∑ v : Fin 3, if T.pts v = X then angleAt T v else 0) + n * Real.pi := by
  by_cases hv : ∃ j, X = T.pts j
  · obtain ⟨j, hj⟩ := hv
    refine ⟨0, ?_⟩
    subst hj
    have hs : (∑ v : Fin 3, if T.pts v = T.pts j then angleAt T v else 0) = angleAt T j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        rw [if_neg]
        intro h
        exact hb (T.indep.injective h)
      · simp
    rw [hs, Tri.localAngle_vertex]
    simp [angleAt]
  · have hs : (∑ v : Fin 3, if T.pts v = X then angleAt T v else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro v _
      rw [if_neg]
      intro h
      exact hv ⟨v, h.symm⟩
    rw [hs]
    unfold Tri.localAngle
    rw [dif_neg hv]
    split_ifs
    · exact ⟨2, by push_cast; ring⟩
    · exact ⟨1, by push_cast; ring⟩
    · exact ⟨0, by push_cast; ring⟩

theorem corner_sum {N : ℕ} (C : CongruentRegionDissection N) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i v, angleAt C.model (idx i v) = angleAt (C.tile i) v) (X : Plane) :
    (∑ i : Fin N, ∑ v : Fin 3, if (C.tile i).pts v = X then angleAt (C.tile i) v else 0)
      = ∑ l : Fin 3, (cntR C idx X l : ℝ) * angleAt C.model l := by
  rw [← Fintype.sum_prod_type' (f := fun i v => if (C.tile i).pts v = X then angleAt (C.tile i) v else 0)]
  have h1 : ∀ p : Fin N × Fin 3, (if (C.tile p.1).pts p.2 = X then angleAt (C.tile p.1) p.2 else 0)
      = ∑ l : Fin 3, if ((C.tile p.1).pts p.2 = X ∧ idx p.1 p.2 = l) then angleAt C.model l else 0 := by
    intro p
    by_cases hp : (C.tile p.1).pts p.2 = X
    · simp only [hp, true_and, if_true]
      rw [Finset.sum_ite_eq Finset.univ (idx p.1 p.2) (fun l => angleAt C.model l)]
      simp [hidx]
    · simp [hp]
  rw [Finset.sum_congr rfl (fun p _ => h1 p), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  unfold cntR
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

theorem regularPQ_of_irrational {N : ℕ} (D : CongruentDissection N)
    (hα : ¬ ∃ r : ℚ, angleAt D.model 0 = (r : ℝ) * Real.pi)
    (hγ : ∃ g : ℚ, angleAt D.model 2 = (g : ℝ) * Real.pi)
    (hT : ∀ X, ∃ r : ℚ, D.target.localAngle X = (r : ℝ) * Real.pi) : RegularPQ D.toRegion := by
  obtain ⟨idx, -, hidx⟩ := exists_idx_both D.toRegion
  refine ⟨idx, hidx, fun X => ?_⟩
  obtain ⟨g, hg⟩ := hγ
  obtain ⟨r, hr⟩ := hT X
  have hsum := D.toDissection.sum_localAngle_eq X
  choose n hn using fun i => localAngle_decomp (D.tile i) X
  have e1 : ∑ i, (D.tile i).localAngle X
      = (∑ i : Fin N, ∑ v : Fin 3, if (D.tile i).pts v = X then angleAt (D.tile i) v else 0) + (∑ i, (n i : ℝ)) * Real.pi := by
    rw [Finset.sum_congr rfl (fun i _ => hn i), Finset.sum_add_distrib, Finset.sum_mul]
  have hcs : (∑ i : Fin N, ∑ v : Fin 3, if (D.tile i).pts v = X then angleAt (D.tile i) v else 0)
      = ∑ l : Fin 3, (cntR D.toRegion idx X l : ℝ) * angleAt D.model l := corner_sum D.toRegion idx hidx X
  have eq : (r : ℝ) * Real.pi = (∑ l : Fin 3, (cntR D.toRegion idx X l : ℝ) * angleAt D.model l) + (∑ i, (n i : ℝ)) * Real.pi := by
    rw [← hr, ← hsum, e1, hcs]
  rw [Fin.sum_univ_three] at eq
  have hang : angleAt D.model 0 + angleAt D.model 1 + angleAt D.model 2 = Real.pi := D.model.angleAt_sum
  have hb : angleAt D.model 1 = Real.pi - angleAt D.model 0 - (g : ℝ) * Real.pi := by linarith
  rw [hb, hg] at eq
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (∑ i, (n i : ℝ)) = (m : ℝ) := ⟨∑ i, n i, by simp⟩
  rw [hm] at eq
  by_contra hne
  have hne' : (cntR D.toRegion idx X 0 : ℝ) - (cntR D.toRegion idx X 1 : ℝ) ≠ 0 := by
    intro h
    apply hne
    have : (cntR D.toRegion idx X 0 : ℝ) = (cntR D.toRegion idx X 1 : ℝ) := by linarith
    exact_mod_cast this
  apply hα
  refine ⟨((r : ℚ) - m - cntR D.toRegion idx X 1 + ((cntR D.toRegion idx X 1 : ℚ) - cntR D.toRegion idx X 2) * g)
    / ((cntR D.toRegion idx X 0 : ℚ) - cntR D.toRegion idx X 1), ?_⟩
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff hne']
  linear_combination (-1 : ℝ) * eq

end Erdos634.Draft.Wk40
