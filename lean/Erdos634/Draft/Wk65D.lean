import Mathlib
import Erdos634.Draft.Wk65C

/-!
# Wk65D: the vertex equations of a similar-triangle tiling of a simple polygon (atoms T3-0d, T3-0e): equations (1), (2), (3) of the print

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich (DCG 19 (1998), p. 414: equations (1), (2), (3)).
For `P : SimpleLoop (m + 3)` counterclockwise with proper corners and `D : SimRD N` with `D.region = loopRegion P` (any `idx` labelling the tile corners by the model's angles):
* (corners) every `v j` is a tile vertex, and `sAsum D idx (v j) + n_j pi = intAngle P.v j` for a natural number `n_j` (`n_j = 1` exactly when a tile side runs through the reflex corner: the print's `delta_i - pi`);
* (others) every tile vertex that is not a corner has `sAsum = pi` or `2 pi` (equations (3), (2)): the density there is `k pi` because the ear triangulation `E` of `Wk65C` has no vertex there.
-/

namespace Erdos634.Draft.Wk65

open scoped Classical Fin.NatCast
open MeasureTheory
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.TilePlacement
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48
open Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.Wk25Shoe (shoe)

theorem pos_of_same_region {N N' : ℕ} (D : RegionDissection N) (E : RegionDissection N') (hN' : 0 < N')
    (h : D.region = E.region) : 0 < N := by
  by_contra h0
  have hN : N = 0 := by omega
  subst hN
  have hE : E.region.Nonempty := by
    rw [← E.covers]
    exact ⟨(E.tile ⟨0, hN'⟩).pts 0, Set.mem_iUnion.mpr ⟨⟨0, hN'⟩, subset_convexHull ℝ _ ⟨0, rfl⟩⟩⟩
  rw [← h, ← D.covers] at hE
  obtain ⟨x, hx⟩ := hE
  obtain ⟨i, -⟩ := Set.mem_iUnion.mp hx
  exact i.elim0

theorem tile_vertex_data {m N : ℕ} (P : SimpleLoop (m + 3)) (hs : 0 < shoe P.v)
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (D : SimRD N) (hreg : D.region = loopRegion P)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v) :
    0 < N ∧ (∀ j, P.v j ∈ vtxSet D.toRegionDissection) ∧
    (∀ j, ∃ n : ℕ, sAsum D idx (P.v j) + n * Real.pi = intAngle P.v j) ∧
    (∀ X ∈ vtxSet D.toRegionDissection, X ∉ Set.range P.v → sAsum D idx X = Real.pi ∨ sAsum D idx X = 2 * Real.pi) := by
  have hpi := Real.pi_pos
  have hinj : Function.Injective P.v := Erdos634.Draft.Wk47I.inj_of_corner P hcorner
  obtain ⟨N', E, hN, hE, hphi, hvt⟩ := exists_dissection_phi_vtx (m + 3) (by omega) P hinj
  have hN'0 : 0 < N' := by omega
  have hN0 : 0 < N := pos_of_same_region D.toRegionDissection E hN'0 (hreg.trans hE.symm)
  have hd : ∀ j, ∑ i, (D.tile i).localAngle (P.v j) = intAngle P.v j :=
    fun j => dens_corner D.toRegionDissection hN0 P hs hcorner hreg j
  have hvtx : ∀ j, P.v j ∈ vtxSet D.toRegionDissection := by
    intro j
    obtain ⟨h0, h1, h2⟩ := intAngle_bounds P.v j (hcorner j)
    exact isVtx_of_density D (P.v j) _ (hd j) h0 h1 h2
  refine ⟨hN0, hvtx, fun j => ?_, fun X hX hXn => ?_⟩
  · obtain ⟨n, hn⟩ := sum_la_eq D idx hidxA (P.v j)
    exact ⟨n, by rw [← hd j, hn]⟩
  · have hXE : X ∉ vtxSet E := fun h => hXn (hvt X h)
    obtain ⟨k, hk⟩ := dens_mul_pi E X hXE
    have hdE : ∑ i, (D.tile i).localAngle X = dens E X :=
      sum_la_coarse D.toRegionDissection E hN0 hN'0 (hreg.trans hE.symm) X
    obtain ⟨n, hn⟩ := sum_la_eq D idx hidxA X
    have hpos := sAsum_pos D idx (mem_vtxSet.mp hX)
    have hle := dens_le E hN'0 X
    rw [hk] at hle hdE
    have hk2 : (k : ℝ) ≤ 2 := by nlinarith
    have hk2' : k ≤ 2 := by exact_mod_cast hk2
    -- sAsum = (k - n) pi with positive value
    have hs1 : sAsum D idx X = ((k : ℝ) - n) * Real.pi := by rw [sub_mul]; linarith
    have hkn : (0 : ℝ) < (k : ℝ) - n := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hkn' : n < k := by
      have : (n : ℝ) < k := by linarith
      exact_mod_cast this
    have hcases : k - n = 1 ∨ k - n = 2 := by omega
    have hcast : ((k : ℝ) - n) = ((k - n : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkn'.le]
    rw [hs1, hcast]
    rcases hcases with h | h
    · left; rw [h]; simp
    · right; rw [h]; push_cast; ring

end Erdos634.Draft.Wk65

#print axioms Erdos634.Draft.Wk65.tile_vertex_data
