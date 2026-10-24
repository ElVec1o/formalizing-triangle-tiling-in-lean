import Mathlib
import Erdos634.Draft.L1990NC3C

/-!
# Laczkovich, Combinatorica 10 (1990), Theorem 1 -- non-convex part NC3-D: `invP_all` and `loopRegion_goodP`

NOTE, UNAUDITED.  Credit: Laczkovich (DCG 19 (1998), Thm 4; Combinatorica 10 (1990), Thm 1), Beeson-Zhang.

For every injective `SimpleLoop P` (>= 3 vertices): `loopRegion P` minus any finite set is preconnected, and every edge of `P`
lies in `loopRegion P`.  This discharges `PolyHyp.pre` for the region of a simple polygon.
-/

open scoped Classical
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E
open Fin.NatCast
open Erdos634.Draft.LaczFormal.WN (windP wind turnSum angStep edgeSetP edgeSet)
open Erdos634.Laczkovich.L1990NC3

namespace Erdos634.Laczkovich.L1990NC3

theorem invP_tri (P : SimpleLoop 3) (hinj : Function.Injective P.v) : InvP P := by
  obtain ⟨N, E, hN, hE, -, hvt⟩ := tri_dissection_vtx P hinj
  have hN1 : N = 1 := by omega
  subst hN1
  have hreg : loopRegion P = (E.tile 0).carrier := by
    rw [← hE, ← E.covers]; ext x; simp [Set.mem_iUnion, Fin.exists_fin_one]
  have hmem : ∀ k, ∃ i, P.v i = (E.tile 0).pts k := fun k => by
    obtain ⟨i, hi⟩ := hvt _ (Erdos634.Draft.LaczFormal.RG.mem_vtxSet.mpr ⟨0, k, rfl⟩)
    exact ⟨i, hi⟩
  choose g hg using hmem
  have hgi : Function.Injective g := fun a b hab => by
    apply (E.tile 0).indep.injective
    rw [← hg a, ← hg b, hab]
  have hgs : Function.Surjective g := Finite.injective_iff_surjective.mp hgi
  have hall : ∀ i, P.v i ∈ (E.tile 0).carrier := fun i => by
    obtain ⟨k, rfl⟩ := hgs i
    rw [hg]
    exact subset_convexHull ℝ _ (Set.mem_range_self k)
  refine ⟨?_, ?_⟩
  · rw [hreg]
    exact goodP_convex (E.tile 0).convex (Tri.interior_nonempty _)
  · intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    rw [hreg]
    exact (E.tile 0).convex.segment_subset (hall i) (hall (i + 1)) hi

theorem invP_all : ∀ (k : ℕ) [NeZero k], 3 ≤ k → ∀ P : SimpleLoop k, Function.Injective P.v → InvP P := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro _ hk P hinj
    rcases (show k = 3 ∨ 4 ≤ k by omega) with h3 | h4
    · subst h3; exact invP_tri P hinj
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
      have hm : 1 ≤ m := by omega
      obtain ⟨P', hE, hrg, hreg, hinj', -, hA, hleft, hlex, hcase⟩ := exists_ear_or_diagonal_reg3 P hm
      have hinj'' := hinj' hinj
      have transfer : InvP P' → InvP P := fun h => by
        unfold InvP at h ⊢
        rw [← hreg, ← hE]; exact h
      apply transfer
      rcases hcase with hempty | ⟨t, H⟩
      · have hQinj : Function.Injective (cutLoop P' hm hA hempty).v := fun a b h => Fin.succ_injective _ (hinj'' h)
        exact invP_ear P' hm hA hleft hempty (ih (m + 2) (by omega) (by omega) (cutLoop P' hm hA hempty) hQinj)
      · have ht1 := H.ht1
        have ht2 := H.ht2
        obtain ⟨r, hr⟩ : ∃ r, t + r = m + 3 := ⟨m + 3 - t, by omega⟩
        exact invP_diag H r hr hlex
          (ih (t + 1) (by omega) (by omega) (P1 H) (P1_inj H))
          (ih (r + 1) (by omega) (by omega) (P2 H r hr) (P2_inj H r hr))

theorem loopRegion_goodP {k : ℕ} [NeZero k] (hk : 3 ≤ k) (P : SimpleLoop k) (hinj : Function.Injective P.v) :
    GoodP (loopRegion P) := (invP_all k hk P hinj).1

theorem edgeSetP_sub_loopRegion {k : ℕ} [NeZero k] (hk : 3 ≤ k) (P : SimpleLoop k) (hinj : Function.Injective P.v) :
    edgeSetP P.v ⊆ loopRegion P := (invP_all k hk P hinj).2

end Erdos634.Laczkovich.L1990NC3

#print axioms Erdos634.Laczkovich.L1990NC3.loopRegion_goodP
#print axioms Erdos634.Laczkovich.L1990NC3.edgeSetP_sub_loopRegion
