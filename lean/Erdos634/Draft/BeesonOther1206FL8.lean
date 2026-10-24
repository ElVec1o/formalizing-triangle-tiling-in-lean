import Mathlib
import Erdos634.Draft.BeesonFan10Wit8
import Erdos634.Draft.BeesonFan3L7

/-!
# Beeson TT-II (1206.2230) Lemma 8 and TT-V (1206.2228v2) Lemma 6: the c-edge pigeonhole, on a real `CongruentDissection`

NOTE, UNAUDITED.  Credit: Michael Beeson (1206.2230 Lemma 8; 1206.2228v2 Lemma 6; 1206.2229 Lemma 7/8), Beeson-Rosu, Laczkovich, Zhang, Herdt, Paliy.
Formalization debt, not progress on the /goal outcomes.

Statements tested first: both agree with the kernel-checked 143-tiling (`BeesonFan10.lemma8_applies_on_143`: every side of
the 143 tiling carries two c edges, and all target angles are < gamma = 120 degrees).  Not among the refuted family.
* TT-II L8 ("gamma > pi/2; no tile along side PQ has its c side on PQ => a tile has its gamma angle at P or Q") is exactly
  `BeesonFan3.l7_side` (no integer or other arithmetic hypothesis); `tt2_l8` restates it.
* TT-V L6 ("gamma > pi/2, every angle of ABC < gamma => every side has a c edge"): `tt5_l6_side_has_c`.  The printed hypotheses
  "integer sides" and "ABC not similar to T" are not needed (the proof is the pigeonhole of L8 plus `tile_angle_le_target`).
-/

open Erdos634.Geometry Erdos634.BeesonMap22a Erdos634.SideWall

namespace Erdos634.BeesonOther1206FL8

/-- TT-II Lemma 8, on a real dissection (= `BeesonFan3.l7_side`). -/
theorem tt2_l8 {N : ℕ} (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3) (hγ : Real.pi / 2 < mA D 2)
    (hnoc : ∀ i : Fin N, ∀ j : Fin 3, wallFun D.target k ((D.tile i).pts j) = 0 →
      wallFun D.target k ((D.tile i).pts (j + 1)) = 0 →
      dist ((D.tile i).pts j) ((D.tile i).pts (j + 1)) ≠ dist (D.model.pts 0) (D.model.pts 1)) :
    ∃ (i : Fin N) (j : Fin 3), wallFun D.target k ((D.tile i).pts j) = 0 ∧
      wallFun D.target k ((D.tile i).pts (j + 1)) = 0 ∧
      ((D.tile i).localAngle (D.target.pts k) = mA D 2 ∨ (D.tile i).localAngle (D.target.pts (k + 1)) = mA D 2) :=
  Erdos634.BeesonFan3.l7_side hN D k hγ hnoc

/-- TT-V Lemma 6: if the endpoints of side `k` have target angle `< gamma`, side `k` carries a c edge. -/
theorem tt5_l6_side_has_c {N : ℕ} (hN : 0 < N) (D : CongruentDissection N) (k : Fin 3) (hγ : Real.pi / 2 < mA D 2)
    (hA : D.target.localAngle (D.target.pts k) < mA D 2)
    (hC : D.target.localAngle (D.target.pts (k + 1)) < mA D 2) :
    ∃ (i : Fin N) (a : Fin 3), wallFun D.target k ((D.tile i).pts a) = 0 ∧
      wallFun D.target k ((D.tile i).pts (a + 1)) = 0 ∧
      dist ((D.tile i).pts a) ((D.tile i).pts (a + 1)) = dist (D.model.pts 0) (D.model.pts 1) := by
  by_contra hno
  push Not at hno
  obtain ⟨i, a, -, -, hang⟩ := tt2_l8 hN D k hγ (fun i a h1 h2 => hno i a h1 h2)
  rcases hang with h | h
  · have := Erdos634.BeesonL8E.tile_angle_le_target D.toDissection i (D.target.pts k)
    rw [h] at this; linarith
  · have := Erdos634.BeesonL8E.tile_angle_le_target D.toDissection i (D.target.pts (k + 1))
    rw [h] at this; linarith

/-- Non-vacuity: all hypotheses of `tt5_l6_side_has_c` hold on the real 143 tiling, every side. -/
theorem tt5_l6_on_143 : ∃ D : CongruentDissection 143, ∀ k : Fin 3,
    ∃ (i : Fin 143) (a : Fin 3), wallFun D.target k ((D.tile i).pts a) = 0 ∧
      wallFun D.target k ((D.tile i).pts (a + 1)) = 0 ∧
      dist ((D.tile i).pts a) ((D.tile i).pts (a + 1)) = dist (D.model.pts 0) (D.model.pts 1) := by
  obtain ⟨D, hγ, -, -, -, -, hiii⟩ := Erdos634.Draft.BeesonFan9.lemma31_hyps_witness
  exact ⟨D, fun k => tt5_l6_side_has_c (by norm_num) D k hγ (hiii k) (hiii (k + 1))⟩

end Erdos634.BeesonOther1206FL8

#print axioms Erdos634.BeesonOther1206FL8.tt2_l8
#print axioms Erdos634.BeesonOther1206FL8.tt5_l6_side_has_c
#print axioms Erdos634.BeesonOther1206FL8.tt5_l6_on_143
