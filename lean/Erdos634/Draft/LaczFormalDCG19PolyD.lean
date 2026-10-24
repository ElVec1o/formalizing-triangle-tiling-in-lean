-- Draft/LaczFormalDCG19PolyD.lean -- `CornerData` from LOCAL ANGLE DENSITIES (any region, convex or not).
--   CONVENTION (printed, DCG 19 (1998) Sect. 2 and proof of Lemma 9): eq. (1) `p_i a + q_i b + r_i g = delta_i` is stated for the polygon vertices V_i, i <= n,
--   taken among the tile vertices; (2)/(3) for the others.  The print does NOT discuss a tile SIDE through a reflex corner of A; there (1) fails and the
--   corner sum is `delta_i - pi`.  The print covers this by the weakened condition (i'): `... = a_i or a_i - 1` at the start of the proof of Lemma 9, which is
--   why `CornerData.sum_corner` has both alternatives.  A polygon corner with angle not in {0, pi} (mod pi) is ALWAYS a tile vertex (`isVtx_of_density`): tile-side
--   contributions are multiples of pi.
--   `sum_la_eq`: sum of tile local angles at X = sAsum X + n*pi (n >= 0 counts tiles with X in the relative interior of a side (1) or inside (2)).
--   `cornerData_of_density`: if the summed local angle at the corner k is theta_k in (0,2pi)\{pi} and at every other tile vertex is pi or 2pi, then CornerData.
--   The densities come from `RGLoc.sum_localAngle_of_vol` (area of region cap ball = c/2 r^2).
-- NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4), Beeson-Zhang.
import Erdos634.Draft.LaczFormalDCG19PolyA
import Erdos634.PinPlumbing

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Graph Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement Erdos634.Draft.LaczFormal.RG

namespace Erdos634.Draft.LaczFormal4

set_option maxHeartbeats 6400000

variable {N : ℕ}

theorem tile_extra (T : Tri) (X : Plane) :
    ∃ m : ℕ, T.localAngle X = (∑ v : Fin 3, if T.pts v = X then T.angleAt v else 0) + m * Real.pi := by
  by_cases hv : ∃ j, X = T.pts j
  · obtain ⟨j, rfl⟩ := hv
    refine ⟨0, ?_⟩
    have : (∑ v : Fin 3, if T.pts v = T.pts j then T.angleAt v else 0) = T.angleAt j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        have : T.pts b ≠ T.pts j := fun h => hb (T.indep.injective h)
        simp [this]
      · simp
    have e : cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) = T.angleAt j := rfl
    rw [this, Tri.localAngle_vertex, e]
    simp
  · have hz : (∑ v : Fin 3, if T.pts v = X then T.angleAt v else 0) = 0 := by
      refine Finset.sum_eq_zero (fun v _ => ?_)
      have : T.pts v ≠ X := fun h => hv ⟨v, h.symm⟩
      simp [this]
    rw [hz]
    rcases Erdos634.PinPlumbing.localAngle_cases T X with ⟨j, hj, _⟩ | h | h | h
    · exact absurd ⟨j, hj⟩ hv
    · exact ⟨2, by rw [h]; push_cast; ring⟩
    · exact ⟨1, by rw [h]; push_cast; ring⟩
    · exact ⟨0, by rw [h]; push_cast; ring⟩

theorem sum_la_eq (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (X : Plane) : ∃ n : ℕ, ∑ i, (D.tile i).localAngle X = sAsum D idx X + n * Real.pi := by
  choose m hm using fun i => tile_extra (D.tile i) X
  refine ⟨∑ i, m i, ?_⟩
  have h1 : ∑ i, ∑ v : Fin 3, (if (D.tile i).pts v = X then (D.tile i).angleAt v else 0) = sAsum D idx X := by
    unfold sAsum
    rw [← sfiber_sum_P D idx X D.model.angleAt]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun v _ => ?_))
    simp only [hidxA]
  calc ∑ i, (D.tile i).localAngle X = ∑ i, ((∑ v : Fin 3, if (D.tile i).pts v = X then (D.tile i).angleAt v else 0) + m i * Real.pi) :=
        Finset.sum_congr rfl (fun i _ => hm i)
    _ = _ := by
      rw [Finset.sum_add_distrib, h1, ← Finset.sum_mul]
      push_cast; ring

/-- A point whose summed local angle is not a multiple of `π` is a tile vertex. -/
theorem isVtx_of_density (D : SimRD N) (X : Plane) (c : ℝ) (hc : ∑ i, (D.tile i).localAngle X = c) (h0 : 0 < c) (h2 : c < 2 * Real.pi)
    (h1 : c ≠ Real.pi) : X ∈ vtxSet D.toRegionDissection := by
  by_contra hX
  have hv : ∀ i j, (D.tile i).pts j ≠ X := fun i j h => hX (mem_vtxSet.mpr ⟨i, j, h⟩)
  have : ∀ i, ∃ m : ℕ, (D.tile i).localAngle X = m * Real.pi := by
    intro i
    obtain ⟨m, hm⟩ := tile_extra (D.tile i) X
    refine ⟨m, ?_⟩
    rw [hm]
    have : (∑ v : Fin 3, if (D.tile i).pts v = X then (D.tile i).angleAt v else 0) = 0 :=
      Finset.sum_eq_zero (fun v _ => by simp [hv i v])
    rw [this, zero_add]
  choose m hm using this
  have hsum : c = ((∑ i, m i : ℕ) : ℝ) * Real.pi := by
    rw [← hc]; push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => hm i)
  have hpi := Real.pi_pos
  set n := ∑ i, m i
  have hn0 : (0 : ℝ) < n := by
    by_contra h; push Not at h; nlinarith
  have hn2 : (n : ℝ) < 2 := by nlinarith
  have hn : n = 1 := by
    have : 0 < n := by exact_mod_cast hn0
    have : n < 2 := by exact_mod_cast hn2
    omega
  apply h1; rw [hsum, hn]; simp

/-- **`CornerData` from local densities.** -/
noncomputable def cornerData_of_density {M : ℕ} (D : SimRD N) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) (θ : Fin M → ℝ)
    (hθ : ∀ k, 0 < θ k ∧ θ k < 2 * Real.pi ∧ θ k ≠ Real.pi) (corner : Fin M → Plane) (hinj : Function.Injective corner)
    (hcorner : ∀ k, ∑ i, (D.tile i).localAngle (corner k) = θ k)
    (hother : ∀ X ∈ vtxSet D.toRegionDissection, (∀ k, X ≠ corner k) →
      ∑ i, (D.tile i).localAngle X = Real.pi ∨ ∑ i, (D.tile i).localAngle X = 2 * Real.pi) :
    CornerData D idx θ where
  corner := corner
  inj := hinj
  isVtx := fun k => isVtx_of_density D _ _ (hcorner k) (hθ k).1 (hθ k).2.1 (hθ k).2.2
  sum_corner := fun k => by
    obtain ⟨n, hn⟩ := sum_la_eq D idx hidxA (corner k)
    have hpos := sAsum_pos D idx (mem_vtxSet.mp (isVtx_of_density D _ _ (hcorner k) (hθ k).1 (hθ k).2.1 (hθ k).2.2))
    rw [hcorner k] at hn
    have hpi := Real.pi_pos
    obtain ⟨h1, h2, _⟩ := hθ k
    have hn0 : (n : ℝ) < 2 := by nlinarith
    have : n < 2 := by exact_mod_cast hn0
    interval_cases n
    · left; simpa using hn.symm
    · right; push_cast at hn; linarith
  sum_other := fun X hX hne => by
    obtain ⟨n, hn⟩ := sum_la_eq D idx hidxA X
    have hpos := sAsum_pos D idx (mem_vtxSet.mp hX)
    have hpi := Real.pi_pos
    rcases hother X hX hne with h | h <;> rw [h] at hn
    · have hn0 : (n : ℝ) < 1 := by nlinarith
      have h1 : n < 1 := by exact_mod_cast hn0
      have : n = 0 := by omega
      subst this; left; simp at hn; linarith
    · have hn0 : (n : ℝ) < 2 := by nlinarith
      have : n < 2 := by exact_mod_cast hn0
      interval_cases n
      · right; simp at hn; linarith
      · left; push_cast at hn; linarith

end Erdos634.Draft.LaczFormal4

#print axioms Erdos634.Draft.LaczFormal4.sum_la_eq
#print axioms Erdos634.Draft.LaczFormal4.isVtx_of_density
#print axioms Erdos634.Draft.LaczFormal4.cornerData_of_density
