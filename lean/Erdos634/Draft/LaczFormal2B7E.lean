import Mathlib
import Erdos634.Draft.LaczFormal2B7D

/-!
# DCG 48 (2012), Lemma 3.8, part E: the full lemma for a `PolyTiling N 4` rectangle (regular / irregular / isosceles split)

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.8; Combinatorica 10 (1990), Thm 2), Beeson-Zhang.
`lem38_main`: with `(L, S)` the acute angles, `angle S < angle L`: `LegRat (sin L / sin S) (side3 / side0)`.
`lem38_poly`: the same for any two distinct non-right vertices `i, k` of the model, in terms of `sideOpp i / sideOpp k`; includes the isosceles case
(`lem38_isosceles_pgram`, i.e. [Laczkovich 1990, Thm 2]) and the dichotomy regular / irregular for the SAME `idx`.
-/

open scoped Classical BigOperators
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
  Erdos634.Draft.LaczFormal.RG Erdos634.Laczkovich.L2B7A

namespace Erdos634.Laczkovich.L2B7E

theorem perm_two : ∀ a b : Fin 3, a ≠ b → ∃ σ : Equiv.Perm (Fin 3), σ 0 = a ∧ σ 1 = b := by decide

theorem lem38_main {N : ℕ} (T : PolyTiling N 4) (hpg : T.P.v 0 + T.P.v 2 = T.P.v 1 + T.P.v 3)
    (h0 : T.P.angle 0 = Real.pi / 2) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidxA : ∀ i v, angleAt T.C.model (idx i v) = angleAt (T.C.tile i) v)
    (L S j : Fin 3) (hLS : L ≠ S) (hLj : L ≠ j) (hSj : S ≠ j) (hj : angleAt T.C.model j = Real.pi / 2)
    (hlt : angleAt T.C.model S < angleAt T.C.model L) :
    LegRat (Real.sin (angleAt T.C.model L) / Real.sin (angleAt T.C.model S)) (T.P.side 3 / T.P.side 0) := by
  by_cases hr : ∃ a b : Fin 3, a ≠ b ∧ ∀ X, cntR T.C idx X a = cntR T.C idx X b
  · obtain ⟨a, b, hab, hc⟩ := hr
    obtain ⟨σ, s0, s1⟩ := perm_two a b hab
    have hreg : RegularPQ (Erdos634.Draft.LaczFormal.RG.relabel T.C σ) :=
      regular_relabel T.C σ ⟨idx, hidxA, by simpa only [s0, s1] using hc⟩
    exact Erdos634.Laczkovich.L2B7D.lem38_reg T hpg h0 σ hreg L S j hLS hLj hSj hj hlt
  · push_neg at hr
    have hirr : IrregularIdx T.C idx :=
      ⟨hr 0 1 (by decide), hr 0 2 (by decide), hr 1 2 (by decide)⟩
    exact Erdos634.Laczkovich.L2B7C.lem38_irr T hpg h0 idx hidxA hirr L S j hLS hLj hSj hj hlt

theorem lem38_poly {N : ℕ} (T : PolyTiling N 4) (hpg : T.P.v 0 + T.P.v 2 = T.P.v 1 + T.P.v 3)
    (h0 : T.P.angle 0 = Real.pi / 2) (i k j : Fin 3) (hik : i ≠ k) (hij : i ≠ j) (hkj : k ≠ j)
    (hj : angleAt T.C.model j = Real.pi / 2) :
    LegRat (sideOpp T.C.model i / sideOpp T.C.model k) (T.P.side 3 / T.P.side 0) := by
  obtain ⟨idx, hidxA⟩ := Erdos634.Laczkovich.Combi4.exists_idx_region T.C
  rw [sideOpp_div_eq_sin]
  have hpair := angle_pair_sum T.C.model i k j hik hij hkj hj
  have hpi := angleAt_pos' T.C.model i
  have hpk := angleAt_pos' T.C.model k
  have hr : 0 < Real.sin (angleAt T.C.model i) / Real.sin (angleAt T.C.model k) :=
    div_pos (sin_pos' _ i) (sin_pos' _ k)
  rcases lt_trichotomy (angleAt T.C.model k) (angleAt T.C.model i) with hlt | heq | hgt
  · exact lem38_main T hpg h0 idx hidxA i k j hik hij hkj hj hlt
  · -- isosceles right triangle
    have h4 : angleAt T.C.model i = Real.pi / 4 := by linarith
    obtain ⟨σ, s0, s1, s2⟩ := Erdos634.Laczkovich.L2B7C.perm_of_three i j k hij hkj.symm hik
    have hreg : T.C.region = pgramSet (T.P.v 0) (T.P.v 1 - T.P.v 0) (T.P.v 3 - T.P.v 0) := by
      rw [T.region_eq]; exact poly4_carrier T.P hpg
    obtain ⟨hu, hw⟩ := l2b7_ne T
    obtain ⟨q, hq⟩ := Erdos634.Laczkovich.L2B6L.lem38_isosceles_pgram T.C _ _ _ hu hw (l2b7_perp T h0) hreg σ
      (by rw [s1]; exact hj) (by rw [s0]; exact h4)
    rw [l2b7_side3, l2b7_side0] at hq
    have hs0 : 0 < T.P.side 0 := by rw [← l2b7_side0]; exact norm_pos_iff.mpr hu
    have hs3 : 0 < T.P.side 3 := by rw [← l2b7_side3]; exact norm_pos_iff.mpr hw
    have hq0 : q ≠ 0 := by
      intro h; rw [h] at hq
      have := div_pos hs3 hs0
      push_cast at hq; linarith
    refine LegRat.of_rats 1 q hq0 ?_ hq
    rw [heq, div_self (sin_pos' _ i).ne']; simp
  · have := lem38_main T hpg h0 idx hidxA k i j hik.symm hkj hij hj hgt
    exact LegRat.of_inv hr (by rw [inv_div]; exact this)

end Erdos634.Laczkovich.L2B7E
