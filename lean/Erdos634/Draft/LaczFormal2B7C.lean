import Mathlib
import Erdos634.Draft.LaczFormal2B7B
import Erdos634.Draft.LaczFormal2B6L

/-!
# DCG 48 (2012), Lemma 3.8, part C: the irregular case

NOTE, UNAUDITED.  Credit: Miklos Laczkovich (DCG 48 (2012), Lemma 3.8), Beeson-Zhang.
`lem38_irr`: an irregular (w.r.t. an angle-preserving `idx`) tiling of a rectangle (`PolyTiling N 4`, `v0+v2=v1+v3`, right angle at `v0`)
by a non-isosceles right triangle (right angle of the model at `j`, larger acute angle at `L`): `sin(L)/sin(S)` is a rational multiple of
`side3/side0` or of its inverse.  Route: `l2b7_exists_ms` (vertex equation), `frac_cases` (the fractions (8)), `L2B6K.lem38_pgram`.
-/

open scoped Classical BigOperators
open Erdos634.Geometry Erdos634.RegionDissection Erdos634.Draft.LaczFormal.Thm21 Erdos634.TilePlacement
  Erdos634.Draft.LaczFormal.RG Erdos634.Laczkovich.L2B7A

namespace Erdos634.Laczkovich.L2B7C

theorem perm_of_three : ∀ L j S : Fin 3, L ≠ j → j ≠ S → L ≠ S → ∃ σ : Equiv.Perm (Fin 3), σ 0 = L ∧ σ 1 = j ∧ σ 2 = S := by
  decide

theorem lem38_irr {N : ℕ} (T : PolyTiling N 4) (hpg : T.P.v 0 + T.P.v 2 = T.P.v 1 + T.P.v 3)
    (h0 : T.P.angle 0 = Real.pi / 2) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidxA : ∀ i v, angleAt T.C.model (idx i v) = angleAt (T.C.tile i) v) (hirr : IrregularIdx T.C idx)
    (L S j : Fin 3) (hLS : L ≠ S) (hLj : L ≠ j) (hSj : S ≠ j) (hj : angleAt T.C.model j = Real.pi / 2)
    (hlt : angleAt T.C.model S < angleAt T.C.model L) :
    LegRat (Real.sin (angleAt T.C.model L) / Real.sin (angleAt T.C.model S)) (T.P.side 3 / T.P.side 0) := by
  have hrect := l2b7_angles T hpg h0
  obtain ⟨m, s, hm, hs, heq⟩ := l2b7_exists_ms T hrect idx hidxA hirr L S j hLS hLj hSj hj
  have hpair := angle_pair_sum T.C.model L S j hLS hLj hSj hj
  have hpS := angleAt_pos' T.C.model S
  have hpL := angleAt_pos' T.C.model L
  have hSeq : angleAt T.C.model S = Real.pi / 2 - angleAt T.C.model L := by linarith
  have hfr := frac_cases m s hm hs _ heq (by linarith) (by linarith)
  obtain ⟨σ, s0, s1, s2⟩ := perm_of_three L j S hLj hSj.symm hLS
  have hreg : T.C.region = pgramSet (T.P.v 0) (T.P.v 1 - T.P.v 0) (T.P.v 3 - T.P.v 0) := by
    rw [T.region_eq]; exact poly4_carrier T.P hpg
  obtain ⟨hu, hw⟩ := l2b7_ne T
  have hperp := l2b7_perp T h0
  obtain ⟨a, b, ha, hb, hab⟩ := Erdos634.Laczkovich.L2B6K.lem38_pgram T.C _ _ _ hu hw hperp hreg σ
    (by rw [s1]; exact hj) (by rw [s0]; exact hfr)
  rw [s0] at hab
  rw [l2b7_side3, l2b7_side0] at hab
  have hS : Real.sin (angleAt T.C.model S) = Real.cos (angleAt T.C.model L) := by
    rw [hSeq, Real.sin_pi_div_two_sub]
  have hsS := sin_pos' T.C.model S
  have hsL := sin_pos' T.C.model L
  rw [hS] at hsS ⊢
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rcases hab with hab | hab
  · refine ⟨(b : ℚ) / a, Or.inr ?_⟩
    push_cast
    rw [hab]
    field_simp
  · refine ⟨(a : ℚ) / b, Or.inl ?_⟩
    push_cast
    rw [hab]
    field_simp

end Erdos634.Laczkovich.L2B7C
