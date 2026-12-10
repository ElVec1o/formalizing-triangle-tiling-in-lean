import Mathlib
import Erdos634.Draft.Wk66G
import Erdos634.Draft.Wk57A
import Erdos634.Draft.Wk53T
import Erdos634.Draft.Wk47I
import Erdos634.Draft.Wk49F
import Erdos634.Draft.LaczDCG19T4N10

/-!
# Wk66J: wrappers W1 for DCG 19 Theorem 3: clockwise listings, straight vertices, region-level statement; Corollary 5 as printed

NOTE / UNAUDITED beyond the build.  Formalization debt, not progress on the /goal outcomes.  Credit: M. Laczkovich, DCG 19 (1998) 411-425 (Theorem 3, Corollary 5, Theorem 4, the WLOG "vertices listed counterclockwise");
Beeson-Zhang (`SimpleLoop`).
* `ang P j`: the geometric interior angle at the listed vertex `j` of a simple loop of EITHER orientation (`intAngle` if `0 < shoe`, `intAngleCW` otherwise);
* `thm3_proper`: Theorem 3 for a `SimpleLoop (m+3)` with proper corners of either orientation and a regular tiling (`Wk65.thm3_ccw_complete` + `revLoop`);
* `PolyListing A theta`: `A` is the region of an injective simple listing with NO straight vertex having an interior angle `theta` (our reading of "an angle of A": an angle at a vertex of a proper listing of `A`;
  that all proper listings of `A` have the same angles is not proved here);
* **`thm3_printed`**: for every injective `SimpleLoop P` (straight vertices allowed, either orientation) with `RegTriples (loopRegion P)` nonempty (`s_1(A) > 0`) there are an angle `theta` of `A` and `TrapDec theta (pi - theta) (loopRegion P) n`;
* `simClass`, `sA`: the similarity class of an ordered angle triple and `s(A)` (the set of classes of dissections); **`cor5_printed`**, **`cor5_printed_bound`**: Corollary 5 as printed (`s(A)` infinite, resp. `s(A) > c0 n^6` with `n = nTrue P`).
-/

namespace Erdos634.Draft.Wk66

open scoped Classical Fin.NatCast
open Erdos634.Geometry Erdos634.RegionDissection
open Erdos634.Draft.LaczFormal4 Erdos634.Draft.LaczFormal4E Erdos634.Draft.Wk48
open Erdos634.Draft.LaczFormal.RG
open Erdos634.Draft.Wk25Shoe (shoe)
open Erdos634.Draft.Wk38 (TrapDec)
open Erdos634.Draft.Wk49 (intAngleCW intAngle_rev)
open Erdos634.Draft.Wk47I (shoe_ne_zero_of_simple)
open Erdos634.Draft.Wk53 (AllTriples RegTriples)

/-- geometric interior angle at the listed vertex `j`, either orientation -/
noncomputable def ang {n : ℕ} [NeZero n] (P : SimpleLoop n) (j : Fin n) : ℝ :=
  if 0 < shoe P.v then intAngle P.v j else intAngleCW P.v j

theorem thm3_proper {m N : ℕ} (P : SimpleLoop (m + 3))
    (hcorner : ∀ i : Fin (m + 3), oriP (P.v (i - 1)) (P.v i) (P.v (i + 1)) ≠ 0)
    (D : SimRD N) (hreg : D.region = loopRegion P)
    (idx : Fin N → Equiv.Perm (Fin 3)) (hidxA : ∀ i v, D.model.angleAt (idx i v) = (D.tile i).angleAt v)
    (hirr : ¬ Irregular D idx) :
    ∃ (θ : ℝ) (k : ℕ), (∃ j, ang P j = θ) ∧ TrapDec θ (Real.pi - θ) (loopRegion P) k := by
  rcases shoe_ne_zero_of_simple P hcorner with hpos | hneg
  · obtain ⟨θ, k, ⟨j, hj⟩, hk⟩ := thm3_ccw_complete P hpos hcorner D hreg idx hidxA hirr
    exact ⟨θ, k, ⟨j, by unfold ang; rw [if_pos hpos]; exact hj⟩, hk⟩
  · have hsr : 0 < shoe (revLoop P).v := by
      have e : shoe (revLoop P).v = - shoe P.v := Erdos634.Draft.Wk25Shoe.shoe_rev P.v
      rw [e]; linarith
    have hcr : ∀ i : Fin (m + 3), oriP ((revLoop P).v (i - 1)) ((revLoop P).v i) ((revLoop P).v (i + 1)) ≠ 0 := by
      intro i
      have e1 : -(i - 1) = -i + 1 := by abel
      have e2 : -(i + 1) = -i - 1 := by abel
      show oriP (P.v (-(i - 1))) (P.v (-i)) (P.v (-(i + 1))) ≠ 0
      rw [e1, e2, oriP_swap]
      exact neg_ne_zero.mpr (hcorner (-i))
    have hreg' : D.region = loopRegion (revLoop P) := by rw [loopRegion_rev]; exact hreg
    obtain ⟨θ, k, ⟨j, hj⟩, hk⟩ := thm3_ccw_complete (revLoop P) hsr hcr D hreg' idx hidxA hirr
    refine ⟨θ, k, ⟨-j, ?_⟩, by rwa [loopRegion_rev] at hk⟩
    unfold ang
    rw [if_neg (not_lt.mpr hneg.le), ← hj, intAngle_rev]

/-- `θ` is an interior angle, at a vertex, of some injective simple listing of `A` without straight vertices -/
def PolyListing (A : Set Plane) (θ : ℝ) : Prop :=
  ∃ (k : ℕ) (_ : NeZero k) (P : SimpleLoop k), Function.Injective P.v ∧ (∀ i, isTrue P i) ∧ loopRegion P = A ∧
    ∃ j, ang P j = θ

theorem thm3_printed {k : ℕ} [NeZero k] (P : SimpleLoop k) (hinj : Function.Injective P.v)
    (hs1 : (RegTriples (loopRegion P)).Nonempty) :
    ∃ (θ : ℝ) (n : ℕ), PolyListing (loopRegion P) θ ∧ TrapDec θ (Real.pi - θ) (loopRegion P) n := by
  obtain ⟨v, N, D, idx, hreg, hidxA, -, hirr⟩ := hs1
  obtain ⟨k', hk', P', hinj', hall, hreg', -⟩ := Erdos634.Draft.Wk57A.reduce_all' k P hinj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' P'.three_le
  obtain ⟨θ, n, ⟨j, hj⟩, hn⟩ := thm3_proper P' (fun i => hall i) D (by rw [hreg', hreg]) idx hidxA hirr
  exact ⟨θ, n, ⟨m + 3, hk', P', hinj', hall, hreg', j, hj⟩, by rwa [hreg'] at hn⟩

/-- the similarity class of an ordered angle triple: the multiset of its three angles -/
noncomputable def simClass (v : Fin 3 → ℝ) : Multiset ℝ := Multiset.map v Finset.univ.val

/-- `s(A)`: the set of similarity classes of triangles `Δ` such that `A` has a dissection into triangles similar to `Δ` -/
def sA (R : Set Plane) : Set (Multiset ℝ) := simClass '' AllTriples R

theorem cor5_printed {k : ℕ} [NeZero k] (P : SimpleLoop k) (hinj : Function.Injective P.v)
    (hinf : (sA (loopRegion P)).Infinite) :
    ∃ (θ : ℝ) (n : ℕ), PolyListing (loopRegion P) θ ∧ TrapDec θ (Real.pi - θ) (loopRegion P) n :=
  Erdos634.Draft.Wk53.cor5_polygon P hinj (thm3_printed P hinj) (Set.Infinite.of_image _ hinf)

theorem cor5_printed_bound {k : ℕ} [NeZero k] (P : SimpleLoop k) (hinj : Function.Injective P.v)
    (hbig : (144 * 121 ^ 4 + 2101 ^ 4) * (nTrue P) ^ 6 < (sA (loopRegion P)).ncard) :
    ∃ (θ : ℝ) (n : ℕ), PolyListing (loopRegion P) θ ∧ TrapDec θ (Real.pi - θ) (loopRegion P) n := by
  by_cases hfin : (AllTriples (loopRegion P)).Finite
  · exact Erdos634.Draft.Wk53.cor5_polygon_bound P hinj (thm3_printed P hinj)
      (lt_of_lt_of_le hbig (Set.ncard_image_le hfin))
  · exact Erdos634.Draft.Wk53.cor5_polygon P hinj (thm3_printed P hinj) hfin

end Erdos634.Draft.Wk66
